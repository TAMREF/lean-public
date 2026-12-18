import ATSP.LaminarTransport
import ATSP.PrivateExterior

open Classical

namespace ATSP

variable {V : Type}

noncomputable section

/-- Collapse exactly the maximal missed descendants. All other real
vertices retain their identities. -/
def missedSetoid (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) :
    Setoid {v // v ∈ W} where
  r u v := u = v ∨ ∃ L ∈ children family W B, u.1 ∈ L ∧ v.1 ∈ L
  iseqv := by
    constructor
    · exact fun u => Or.inl rfl
    · intro u v h
      rcases h with rfl | ⟨L, hL, hu, hv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨L, hL, hv, hu⟩
    · intro u v w h h'
      rcases h with rfl | ⟨L, hL, hu, hv⟩
      · exact h'
      rcases h' with rfl | ⟨J, hJ, hv', hw⟩
      · exact Or.inr ⟨L, hL, hu, hv⟩
      have hEq : L = J := by
        by_contra hne
        exact Finset.disjoint_left.mp (child_disjoint hf hL hJ hne) hv hv'
      exact Or.inr ⟨L, hL, hu, hEq.symm ▸ hw⟩

abbrev MissedQuotient (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) :=
  Quotient (missedSetoid family W B hf)

def missedPort (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family)
    (v : {v // v ∈ W}) : MissedQuotient family W B hf := Quotient.mk _ v

theorem missedPort_eq {family : Finset (Finset V)} {W B : Finset V} {hf : Laminar family}
    {u v : {v // v ∈ W}} :
    missedPort family W B hf u = missedPort family W B hf v ↔
      u = v ∨ ∃ L ∈ children family W B, u.1 ∈ L ∧ v.1 ∈ L :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (missedSetoid family W B hf) u v h⟩

theorem missed_child_data {family : Finset (Finset V)} {W B L : Finset V}
    (hL : L ∈ children family W B) : L ∈ family ∧ L ⊂ W ∧ Disjoint B L := by
  obtain ⟨hm, -⟩ := Finset.mem_filter.mp hL
  obtain ⟨hd, hB⟩ := Finset.mem_filter.mp hm
  obtain ⟨hf, hs⟩ := Finset.mem_filter.mp hd
  exact ⟨hf, hs, hB⟩

theorem missedPort_backbone_singleton {family : Finset (Finset V)} {W B : Finset V} {hf : Laminar family}
    {u v : {v // v ∈ W}} (h : missedPort family W B hf u = missedPort family W B hf v)
    (hu : u.1 ∈ B) : u = v := by
  rcases missedPort_eq.mp h with rfl | ⟨L, hL, huL, -⟩
  · rfl
  · exact (Finset.disjoint_left.mp (missed_child_data hL).2.2 hu huL).elim

instance [Fintype V] (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) :
    Fintype (MissedQuotient family W B hf) := Fintype.ofFinite _

/-- Pull a real quotient shore back to the original vertices in its region. -/
def missedRealCut (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family)
    (S : Set (MissedQuotient family W B hf)) : Set V :=
  {v | ∃ hv : v ∈ W, missedPort family W B hf ⟨v, hv⟩ ∈ S}

theorem missedRealCut_mem {family : Finset (Finset V)} {W B : Finset V} {hf : Laminar family}
    {S : Set (MissedQuotient family W B hf)} {v : V} (hv : v ∈ W) :
    v ∈ missedRealCut family W B hf S ↔ missedPort family W B hf ⟨v, hv⟩ ∈ S :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩

theorem missedRealCut_nonempty {family : Finset (Finset V)} {W B : Finset V} {hf : Laminar family}
    {S : Set (MissedQuotient family W B hf)} (hS : S.Nonempty) :
    (missedRealCut family W B hf S).Nonempty := by
  obtain ⟨q, hq⟩ := hS
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  exact ⟨v.1, v.2, hq⟩


/-- These are the proper descendants that remain in the quotient.
A missed child stays as its singleton boundary cut. -/
def survivingDescendants (family : Finset (Finset V)) (W B : Finset V) : Finset (Finset V) :=
  (descendants family W).filter fun J => ¬ Disjoint B J ∨ J ∈ children family W B

def missedImage (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) (J : Finset V) :
    Set (MissedQuotient family W B hf) :=
  missedPort family W B hf '' {v : {v // v ∈ W} | v.1 ∈ J}

theorem survivingDescendant_saturated {family : Finset (Finset V)} {W B J : Finset V}
    (hf : Laminar family) (hJ : J ∈ survivingDescendants family W B)
    {u v : {v // v ∈ W}} (hu : u.1 ∈ J)
    (h : missedPort family W B hf u = missedPort family W B hf v) : v.1 ∈ J := by
  obtain ⟨hdesc, hm⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hfJ, -⟩ := Finset.mem_filter.mp hdesc
  rcases missedPort_eq.mp h with rfl | ⟨L, hL, huL, hvL⟩
  · exact hu
  have hl := missed_child_data hL
  rcases hm with hB | hchild
  · rcases hf.2 J hfJ L hl.1 with hd | hs | hs
    · exact (Finset.disjoint_left.mp hd hu huL).elim
    · exact (hB (hl.2.2.mono_right hs)).elim
    · exact hs hvL
  · by_cases he : J = L
    · exact he.symm ▸ hvL
    · exact (Finset.disjoint_left.mp (child_disjoint hf hchild hL he) hu huL).elim

/-- Every surviving laminar cut is unchanged on pulling its quotient image
back to the original graph. This includes a contracted child's cut. -/
theorem survivingDescendant_cut {family : Finset (Finset V)} {W B J : Finset V}
    (hf : Laminar family) (hJ : J ∈ survivingDescendants family W B) :
    missedRealCut family W B hf (missedImage family W B hf J) = (↑J : Set V) := by
  ext v
  constructor
  · rintro ⟨hv, u, hu, he⟩
    exact survivingDescendant_saturated hf hJ hu he
  · intro hv
    have hJW := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2.le
    exact ⟨hJW hv, ⟨v, hJW hv⟩, hv, rfl⟩

theorem missed_child_image_singleton {family : Finset (Finset V)} {W B L : Finset V}
    (hf : Laminar family) (hL : L ∈ children family W B) :
    ∃ q, missedImage family W B hf L = {q} := by
  obtain ⟨v, hv⟩ := hf.1 L (missed_child_data hL).1
  let u : {v // v ∈ W} := ⟨v, (missed_child_data hL).2.1.le hv⟩
  refine ⟨missedPort family W B hf u, ?_⟩
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact missedPort_eq.mpr (Or.inr ⟨L, hL, hw, hv⟩)
  · intro h
    have he : q = missedPort family W B hf u := h
    exact ⟨u, hv, he.symm⟩


namespace Network

variable {A : Type} (G : Network V A)

abbrev missedArcs (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) :=
  {a : A // ∃ ht : G.tail a ∈ W, ∃ hh : G.head a ∈ W,
    missedPort family W B hf ⟨G.tail a, ht⟩ ≠ missedPort family W B hf ⟨G.head a, hh⟩}

instance [Fintype A] (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) :
    Fintype (G.missedArcs family W B hf) := by
  unfold missedArcs
  exact Fintype.ofFinite _

def missedNetwork (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family) :
    Network (MissedQuotient family W B hf) (G.missedArcs family W B hf) where
  tail a := missedPort family W B hf ⟨G.tail a.1, Classical.choose a.2⟩
  head a := missedPort family W B hf ⟨G.head a.1, Classical.choose (Classical.choose_spec a.2)⟩

/-- Edges removed inside one contracted child cannot cross a real quotient
shore. The remaining internal labels count exactly the original edges
entering that shore from elsewhere in the region. -/
theorem missed_internal_incoming [Fintype A] {R : Type} [AddCommMonoid R]
    (family : Finset (Finset V)) (W B : Finset V) (hf : Laminar family)
    (x : A → R) (S : Set (MissedQuotient family W B hf)) :
    (G.missedNetwork family W B hf).incoming (fun a => x a.1) S =
      ∑ a, if G.enters (missedRealCut family W B hf S) a ∧ G.tail a ∈ W then x a else 0 := by
  let π := missedPort family W B hf
  let U := missedRealCut family W B hf S
  let keep (a : A) := ∃ ht : G.tail a ∈ W, ∃ hh : G.head a ∈ W,
    π ⟨G.tail a, ht⟩ ≠ π ⟨G.head a, hh⟩
  let support := Finset.univ.filter keep
  let K := G.missedNetwork family W B hf
  let term (a : A) := if G.enters U a ∧ G.tail a ∈ W then x a else 0
  have he (a : G.missedArcs family W B hf) :
      (if K.enters S a then x a.1 else 0) = term a.1 := by
    have htail : G.tail a.1 ∈ W := Classical.choose a.2
    have hhead : G.head a.1 ∈ W := Classical.choose (Classical.choose_spec a.2)
    have henter : K.enters S a ↔ G.enters U a.1 ∧ G.tail a.1 ∈ W := by
      change (π ⟨G.tail a.1, htail⟩ ∉ S ∧ π ⟨G.head a.1, hhead⟩ ∈ S) ↔
        (G.tail a.1 ∉ U ∧ G.head a.1 ∈ U) ∧ G.tail a.1 ∈ W
      rw [missedRealCut_mem htail, missedRealCut_mem hhead]
      simp [htail, π]
    exact ite_congr (propext henter) (fun _ => rfl) (fun _ => rfl)
  change (∑ a : G.missedArcs family W B hf, if K.enters S a then x a.1 else 0) = _
  simp_rw [he]
  have hsupport (a : A) : a ∈ support ↔ keep a := by simp [support]
  have hsum := Finset.sum_subtype (F := inferInstanceAs (Fintype (G.missedArcs family W B hf)))
    support hsupport term
  rw [← hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if keep a then term a else 0) = term a
  by_cases h : keep a
  · exact if_pos h
  · rw [if_neg h]
    by_contra hc
    have hp : G.enters U a ∧ G.tail a ∈ W := by
      by_contra hn
      exact hc (by simp [term, hn])
    obtain ⟨⟨ht, hh⟩, htail⟩ := hp
    obtain ⟨hhead, hhit⟩ := hh
    have hmiss : π ⟨G.tail a, htail⟩ ∉ S := fun htS => ht ⟨htail, htS⟩
    exact h ⟨htail, hhead, fun he => hmiss (he.symm ▸ hhit)⟩



private theorem sum_selected_marginals {J T Q R : Type} [Fintype J] [Fintype T] [DecidableEq T] [AddCommMonoid R]
    (π : T → Q) (port : J → T) (S : Set Q) (mass : J → R) (marginal : T → R)
    (hm : ∀ u, (∑ j, if port j = u then mass j else 0) = marginal u) :
    (∑ j, if π (port j) ∈ S then mass j else 0) =
      ∑ u, if π u ∈ S then marginal u else 0 := by
  simp_rw [← hm]
  have h (u : T) :
      (if π u ∈ S then ∑ j, if port j = u then mass j else 0 else 0) =
        ∑ j, if port j = u ∧ π u ∈ S then mass j else 0 := by
    by_cases hu : π u ∈ S <;> simp [hu]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (port j)]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

/-- Splitting the boundary according to a reverse coupling preserves every
real quotient cut. The entry marginals refer to the original labelled ports,
before any of them are identified by contraction. -/
theorem missed_paired_incoming_flow [Fintype A] {J P R : Type} [Fintype J] [AddCommMonoid R]
    (D : G.StronglyLaminar) (W B : Finset V)
    (entry exit : J → {v // v ∈ W}) (mark : J → P) (x : A → R) (mass : J → R)
    (hmass : ∀ u, (∑ j, if entry j = u then mass j else 0) =
      (∑ a, if G.enters (↑W : Set V) a ∧ G.head a = u.1 then x a else 0))
    (S : Set (MissedQuotient D.family W B D.laminar)) :
    ((G.missedNetwork D.family W B D.laminar).pairedExterior
      (missedPort D.family W B D.laminar ∘ entry)
      (missedPort D.family W B D.laminar ∘ exit) mark).incoming
        (pairedExteriorFlow (fun a => x a.1) mass) (Sum.inl '' S) =
      G.incoming x (missedRealCut D.family W B D.laminar S) := by
  let K := G.missedNetwork D.family W B D.laminar
  let π := missedPort D.family W B D.laminar
  let U := missedRealCut D.family W B D.laminar S
  have hboundary := sum_selected_marginals π entry S mass
    (fun u => (∑ a, if G.enters (↑W : Set V) a ∧ G.head a = u.1 then x a else 0)) hmass
  have horig :
      (∑ u : {v // v ∈ W}, if π u ∈ S then (∑ a, if G.enters (↑W : Set V) a ∧ G.head a = u.1 then x a else 0) else 0) =
        ∑ a, if G.enters U a ∧ G.tail a ∉ W then x a else 0 := by
    have h (u : {v // v ∈ W}) :
        (if π u ∈ S then (∑ a, if G.enters (↑W : Set V) a ∧ G.head a = u.1 then x a else 0) else 0) =
          ∑ a, if (G.enters (↑W : Set V) a ∧ G.head a = u.1) ∧ π u ∈ S then x a else 0 := by
      by_cases hu : π u ∈ S <;> simp [hu]
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.enters (↑W : Set V) a
    · let u : {v // v ∈ W} := ⟨G.head a, ha.2⟩
      rw [Finset.sum_eq_single u]
      · have ht : G.tail a ∉ U := fun h => ha.1 (Exists.fst h)
        have hn : G.tail a ∉ W := ha.1
        have hm : G.head a ∈ U ↔ π u ∈ S := missedRealCut_mem ha.2
        simp [u, ha.2, enters, ht, hn, hm]
      · intro v _ hv
        have he : G.head a ≠ v.1 := fun he => hv (Subtype.ext he.symm)
        simp [he]
      · simp
    · have hn : ¬ (G.enters U a ∧ G.tail a ∉ W) := fun h =>
        ha ⟨h.2, Exists.fst h.1.2⟩
      simp [ha, hn]
  have hsplit :
      ((K.pairedExterior (π ∘ entry) (π ∘ exit) mark).incoming
        (pairedExteriorFlow (fun a => x a.1) mass) (Sum.inl '' S)) =
        K.incoming (fun a => x a.1) S + ∑ j, if π (entry j) ∈ S then mass j else 0 := by
    unfold incoming
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [pairedExterior, pairedExteriorFlow, enters, Function.comp_apply]
  rw [hsplit, hboundary, horig, G.missed_internal_incoming]
  unfold incoming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change ((if G.enters U a ∧ G.tail a ∈ W then x a else 0) +
    (if G.enters U a ∧ G.tail a ∉ W then x a else 0)) =
      (if G.enters U a then x a else 0)
  by_cases h : G.enters U a <;> by_cases ht : G.tail a ∈ W <;> simp [h, ht]


theorem missed_paired_incoming [Fintype A] {J P : Type} [Fintype J]
    (D : G.StronglyLaminar) (W B : Finset V)
    (entry exit : J → {v // v ∈ W}) (mark : J → P) (mass : J → ℚ)
    (hmass : ∀ u, (∑ j, if entry j = u then mass j else 0) =
      D.entryMass G W ⟨u.1, u.2⟩)
    (S : Set (MissedQuotient D.family W B D.laminar)) :
    ((G.missedNetwork D.family W B D.laminar).pairedExterior
      (missedPort D.family W B D.laminar ∘ entry)
      (missedPort D.family W B D.laminar ∘ exit) mark).incoming
        (pairedExteriorFlow (fun a => D.x a.1) mass) (Sum.inl '' S) =
      G.incoming D.x (missedRealCut D.family W B D.laminar S) :=
  G.missed_paired_incoming_flow D W B entry exit mark D.x mass hmass S

/-- The exit marginals preserve the reverse cut as well. Together the
two cut identities give balance at the contracted real vertices. -/
theorem missed_paired_outgoing_flow [Fintype A] {J P R : Type} [Fintype J] [AddCommMonoid R]
    (D : G.StronglyLaminar) (W B : Finset V)
    (entry exit : J → {v // v ∈ W}) (mark : J → P) (x : A → R) (mass : J → R)
    (hmass : ∀ u, (∑ j, if exit j = u then mass j else 0) =
      (∑ a, if G.enters (↑W : Set V)ᶜ a ∧ G.tail a = u.1 then x a else 0))
    (S : Set (MissedQuotient D.family W B D.laminar)) :
    ((G.missedNetwork D.family W B D.laminar).pairedExterior
      (missedPort D.family W B D.laminar ∘ entry)
      (missedPort D.family W B D.laminar ∘ exit) mark).incoming
        (pairedExteriorFlow (fun a => x a.1) mass) (Sum.inl '' S)ᶜ =
      G.incoming x (missedRealCut D.family W B D.laminar S)ᶜ := by
  let K := G.missedNetwork D.family W B D.laminar
  let π := missedPort D.family W B D.laminar
  let U := missedRealCut D.family W B D.laminar S
  let U' := missedRealCut D.family W B D.laminar Sᶜ
  have hboundary := sum_selected_marginals π exit S mass
    (fun u => (∑ a, if G.enters (↑W : Set V)ᶜ a ∧ G.tail a = u.1 then x a else 0)) hmass
  have horig :
      (∑ u : {v // v ∈ W}, if π u ∈ S then (∑ a, if G.enters (↑W : Set V)ᶜ a ∧ G.tail a = u.1 then x a else 0) else 0) =
        ∑ a, if G.enters Uᶜ a ∧ G.head a ∉ W then x a else 0 := by
    have h (u : {v // v ∈ W}) :
        (if π u ∈ S then (∑ a, if G.enters (↑W : Set V)ᶜ a ∧ G.tail a = u.1 then x a else 0) else 0) =
          ∑ a, if (G.enters (↑W : Set V)ᶜ a ∧ G.tail a = u.1) ∧ π u ∈ S then x a else 0 := by
      by_cases hu : π u ∈ S <;> simp [hu]
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : G.enters (↑W : Set V)ᶜ a
    · have ht : G.tail a ∈ W := by simpa using ha.1
      let u : {v // v ∈ W} := ⟨G.tail a, ht⟩
      rw [Finset.sum_eq_single u]
      · have hh : G.head a ∉ U := fun h => ha.2 (Exists.fst h)
        have hn : G.head a ∉ W := ha.2
        have hm : G.tail a ∈ U ↔ π u ∈ S := missedRealCut_mem ht
        simp [u, ht, enters, hh, hn, hm]
      · intro v _ hv
        have he : G.tail a ≠ v.1 := fun he => hv (Subtype.ext he.symm)
        simp [he]
      · simp
    · have hn : ¬ (G.enters Uᶜ a ∧ G.head a ∉ W) := by
        intro h
        have ht : G.tail a ∈ U := by simpa using h.1.1
        apply ha
        exact ⟨by simpa using Exists.fst ht, h.2⟩
      simp [ha, hn]
  have hsplit :
      ((K.pairedExterior (π ∘ entry) (π ∘ exit) mark).incoming
        (pairedExteriorFlow (fun a => x a.1) mass) (Sum.inl '' S)ᶜ) =
        K.incoming (fun a => x a.1) Sᶜ + ∑ j, if π (exit j) ∈ S then mass j else 0 := by
    unfold incoming
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [pairedExterior, pairedExteriorFlow, enters, Function.comp_apply]
  have hterms (a : A) : (G.enters U' a ∧ G.tail a ∈ W) ↔ (G.enters Uᶜ a ∧ G.head a ∈ W) := by
    by_cases ht : G.tail a ∈ W
    · by_cases hh : G.head a ∈ W
      · have hT : G.tail a ∈ U ↔ π ⟨G.tail a, ht⟩ ∈ S := missedRealCut_mem ht
        have hH : G.head a ∈ U ↔ π ⟨G.head a, hh⟩ ∈ S := missedRealCut_mem hh
        have hT' : G.tail a ∈ U' ↔ π ⟨G.tail a, ht⟩ ∈ Sᶜ := missedRealCut_mem ht
        have hH' : G.head a ∈ U' ↔ π ⟨G.head a, hh⟩ ∈ Sᶜ := missedRealCut_mem hh
        simp [enters, ht, hh, hT, hH, hT', hH']
      · have hH' : G.head a ∉ U' := fun h => hh (Exists.fst h)
        simp [enters, hh, hH']
    · have hT : G.tail a ∉ U := fun h => ht (Exists.fst h)
      simp [enters, ht, hT]
  rw [hsplit, hboundary, horig, G.missed_internal_incoming]
  unfold incoming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change ((if G.enters U' a ∧ G.tail a ∈ W then x a else 0) +
    (if G.enters Uᶜ a ∧ G.head a ∉ W then x a else 0)) =
      (if G.enters Uᶜ a then x a else 0)
  simp only [hterms]
  by_cases h : G.enters Uᶜ a <;> by_cases hh : G.head a ∈ W <;> simp [h, hh]


theorem missed_paired_outgoing [Fintype A] {J P : Type} [Fintype J]
    (D : G.StronglyLaminar) (W B : Finset V)
    (entry exit : J → {v // v ∈ W}) (mark : J → P) (mass : J → ℚ)
    (hmass : ∀ u, (∑ j, if exit j = u then mass j else 0) =
      D.exitMass G W ⟨u.1, u.2⟩)
    (S : Set (MissedQuotient D.family W B D.laminar)) :
    ((G.missedNetwork D.family W B D.laminar).pairedExterior
      (missedPort D.family W B D.laminar ∘ entry)
      (missedPort D.family W B D.laminar ∘ exit) mark).incoming
        (pairedExteriorFlow (fun a => D.x a.1) mass) (Sum.inl '' S)ᶜ =
      G.incoming D.x (missedRealCut D.family W B D.laminar S)ᶜ :=
  G.missed_paired_outgoing_flow D W B entry exit mark D.x mass hmass S

/-- For equal real quotient ports use the singleton walk at an
uncontracted vertex or the prescribed path inside its missed child. -/
theorem missed_port_path [Fintype V] [Fintype A] (D : G.StronglyLaminar)
    (P : G.LaminarPaths D.family) (W B : Finset V) {u v : {v // v ∈ W}}
    (he : missedPort D.family W B D.laminar u = missedPort D.family W B D.laminar v) :
    ∃ Q : G.Walk u.1 v.1, Q.vertices ⊆ (↑W : Set V) ∧
      (u = v ∧ Q.arcs = [] ∨ ∃ (L : Finset V) (hL : L ∈ children D.family W B), Q.vertices ⊆ (↑L : Set V) ∧
        ∃ (hu : u.1 ∈ L) (hv : v.1 ∈ L),
          Q = P.path ⟨L, Or.inl (missed_child_data hL).1⟩ ⟨u.1, hu⟩ ⟨v.1, hv⟩) := by
  classical
  by_cases huv : u = v
  · subst v
    exact ⟨.nil u.1, Set.singleton_subset_iff.mpr u.2, Or.inl ⟨rfl, rfl⟩⟩
  · rcases missedPort_eq.mp he with h | ⟨L, hL, hu, hv⟩
    · exact (huv h).elim
    let region : {W : Finset V // W ∈ D.family ∨ W = Finset.univ} :=
      ⟨L, Or.inl (missed_child_data hL).1⟩
    let Q := P.path region ⟨u.1, hu⟩ ⟨v.1, hv⟩
    have hQ := P.inside region ⟨u.1, hu⟩ ⟨v.1, hv⟩
    exact ⟨Q, hQ.trans (missed_child_data hL).2.1.le, Or.inr ⟨L, hL, hQ, hu, hv, rfl⟩⟩

end Network
end
end ATSP

import ATSP.LaminarQuotient

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A J P : Type} [Fintype V] [Fintype A] [Fintype J] (G : Network V A)

noncomputable section

variable (D : G.StronglyLaminar) (W B : Finset V)
variable (entry exit : J → {v // v ∈ W}) (mass : J → ℚ)

local notation "K" => G.missedNetwork D.family W B D.laminar
local notation "π" => missedPort D.family W B D.laminar
local notation "X" => pairedExteriorFlow (fun a : G.missedArcs D.family W B D.laminar => D.x (Subtype.val a)) mass

private theorem singleton_degrees {Q E : Type} [Fintype E] (N : Network Q E)
    (hn : ∀ e, N.tail e ≠ N.head e) (x : E → ℚ) (v : Q) :
    N.incoming x {v} = N.indegree x v ∧ N.incoming x ({v} : Set Q)ᶜ = N.outdegree x v := by
  unfold incoming indegree outdegree
  constructor <;> apply Finset.sum_congr rfl <;> intro e _
  · by_cases h : N.head e = v
    · have ht : N.tail e ≠ v := fun he => hn e (he.trans h.symm)
      simp [enters, h, ht]
    · simp [enters, h]
  · by_cases h : N.tail e = v
    · have hh : N.head e ≠ v := fun he => hn e (h.trans he.symm)
      simp [enters, h, hh]
    · simp [enters, h]

omit [Fintype V] [Fintype J] in
theorem paired_quotient_loopless (mark : J → P) :
    ∀ e, ((K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark).tail e ≠
      ((K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark).head e := by
  rintro (a | ⟨j, b⟩) h
  · exact (Classical.choose_spec (Classical.choose_spec a.2)) (Sum.inl.inj h)
  · cases b <;> cases h

/-- All contracted vertices and private pairs balance under the inherited
fractional flow. The real balance uses both original port marginals. -/
theorem missed_paired_balance (mark : J → P)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    ((K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark).Balanced (X) := by
  intro v
  let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
  rcases v with v | p
  · have hs : Sum.inl '' ({v} : Set (MissedQuotient D.family W B D.laminar)) =
      ({Sum.inl v} : Set (MissedQuotient D.family W B D.laminar ⊕ P)) := by
      simp
    have hi := G.missed_paired_incoming D W B entry exit mark mass hin {v}
    have ho := G.missed_paired_outgoing D W B entry exit mark mass hout {v}
    rw [hs] at hi ho
    obtain ⟨hi', ho'⟩ := singleton_degrees N (G.paired_quotient_loopless D W B entry exit mark) (X) (.inl v)
    rw [hi'] at hi
    rw [ho'] at ho
    change N.indegree (X) (.inl v) = N.outdegree (X) (.inl v)
    rw [hi, ho]
    apply Rat.cast_injective (α := ℝ)
    rw [← G.rational_incoming, ← G.rational_incoming]
    exact G.cut_balance D.feasible.2.1 _
  · unfold indegree outdegree
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [pairedExterior, Fintype.sum_prod_type, pairedExteriorFlow]

/-- A quotient with at most one exterior satisfies the subtour LP.
At the top region the exterior type is empty. -/
theorem missed_ordinary_feasible [Fintype P] [Subsingleton P] (mark : J → P)
    (hproper : P → (↑W : Set V) ≠ Set.univ) (hn : ∀ j, 0 ≤ mass j)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    ((K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark).SubtourFeasible
      (fun e => ((X) e : ℝ)) := by
  let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
  let x : _ → ℝ := fun e => ((X) e : ℝ)
  have hbal := G.missed_paired_balance D W B entry exit mass mark hin hout
  have hb : N.Balanced x := by
    intro v
    have h := congrArg (Rat.castHom ℝ) (hbal v)
    unfold indegree outdegree at h ⊢
    rw [map_sum, map_sum] at h
    simp only [x]
    simpa only [Rat.coe_castHom, apply_ite, map_zero] using h
  have hnon (e : _) : 0 ≤ x e := by
    rcases e with a | ⟨j, b⟩
    · exact Rat.cast_nonneg.mpr (D.support a.1).le
    · exact Rat.cast_nonneg.mpr (hn j)
  refine ⟨hnon, hb, ?_⟩
  let Q := MissedQuotient D.family W B D.laminar
  have real (S : Set (Q ⊕ P)) (hS : S.Nonempty) (hSproper : S ≠ Set.univ)
      (hno : ∀ p, Sum.inr p ∉ S) : 1 ≤ N.incoming x S := by
    let U : Set Q := {v | Sum.inl v ∈ S}
    have he : Sum.inl '' U = S := by
      ext v
      rcases v with v | p
      · simp [U]
      · simp [hno p]
    obtain ⟨v, hv⟩ := hS
    have hu : U.Nonempty := by
      rcases v with v | p
      · exact ⟨v, hv⟩
      · exact (hno p hv).elim
    have hpull : missedRealCut D.family W B D.laminar U ≠ Set.univ := by
      intro h
      have hW : (↑W : Set V) = Set.univ :=
        Set.eq_univ_of_forall fun z => Exists.fst (h.symm ▸ Set.mem_univ z)
      apply hSproper
      apply Set.eq_univ_of_forall
      rintro (q | p)
      · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
        exact (missedRealCut_mem u.2).mp (h.symm ▸ Set.mem_univ u.1)
      · exact (hproper p hW).elim
    rw [← he]
    change 1 ≤ N.incoming (fun e => ((X) e : ℝ)) (Sum.inl '' U)
    rw [N.rational_incoming, G.missed_paired_incoming D W B entry exit _ mass hin, ← G.rational_incoming]
    exact D.feasible.2.2 _ (missedRealCut_nonempty hu) hpull
  intro S hS hSproper
  by_cases hs : ∃ p : P, Sum.inr p ∈ S
  · obtain ⟨p, hp⟩ := hs
    rw [N.cut_balance hb]
    apply real Sᶜ (Set.nonempty_compl.mpr hSproper) (Set.compl_ne_univ.mpr hS)
    intro p' he
    exact he (Subsingleton.elim p p' ▸ hp)
  · exact real S hS hSproper fun p hp => hs ⟨p, hp⟩

/-- Positive subtour cuts ensure a directed path between any two vertices
in the arc-labelled graph. -/
theorem subtour_walks {Q E : Type} [Fintype E] (N : Network Q E) {x : E → ℝ}
    (hx : N.SubtourFeasible x) (u v : Q) : Nonempty (N.Walk u v) := by
  let F : E → ℕ := fun _ => 1
  let S := {v | N.directedReach F u v}
  have hr : v ∈ S := by
    by_contra h
    have hne : (Sᶜ : Set Q).Nonempty := ⟨v, h⟩
    have hproper : (Sᶜ : Set Q) ≠ Set.univ := by
      intro he
      have hu : u ∈ Sᶜ := he.symm ▸ Set.mem_univ u
      exact hu .refl
    have ht := hx.2.2 Sᶜ hne hproper
    have hz : N.incoming x Sᶜ = 0 := by
      unfold incoming
      apply Finset.sum_eq_zero
      intro e _
      refine if_neg fun he => he.2 ?_
      have hu : N.tail e ∈ S := by simpa using he.1
      exact hu.tail ⟨e, Nat.zero_lt_one, rfl, rfl⟩
    linarith
  obtain ⟨P, -⟩ := Walk.exists_of_directedReach hr
  exact ⟨P⟩

omit [Fintype V] [Fintype J] in
/-- Paths contained in an original region project to paths contained in
the image of that region. An arc internal to a contracted child is
suppressed and every other arc keeps its original label. -/
theorem missed_image_paths (mark : J → P) (L : Finset V) (hLW : L ⊆ W)
    (hpaths : ∀ u v : V, u ∈ L → v ∈ L →
      ∃ P : G.Walk u v, P.vertices ⊆ (↑L : Set V)) :
    let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
    let S := Sum.inl '' missedImage D.family W B D.laminar L
    ∀ u v, u ∈ S → v ∈ S → ∃ R : N.Walk u v, R.vertices ⊆ S := by
  let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
  let S : Set (MissedQuotient D.family W B D.laminar ⊕ P) :=
    Sum.inl '' missedImage D.family W B D.laminar L
  change ∀ u v, u ∈ S → v ∈ S → ∃ R : N.Walk u v, R.vertices ⊆ S
  intro u v hu hv
  obtain ⟨q, ⟨u₀, hu₀, rfl⟩, rfl⟩ := hu
  obtain ⟨q, ⟨v₀, hv₀, rfl⟩, rfl⟩ := hv
  obtain ⟨P₀, hP₀⟩ := hpaths u₀.1 v₀.1 hu₀ hv₀
  let F (e : G.missedArcs D.family W B D.laminar ⊕ (J × Bool)) : ℕ :=
    if N.tail e ∈ S ∧ N.head e ∈ S then 1 else 0
  let f (v : V) : MissedQuotient D.family W B D.laminar ⊕ P :=
    if h : v ∈ W then .inl ((π) ⟨v, h⟩) else .inl ((π) u₀)
  have hf (v : V) (hv : v ∈ L) : f v ∈ S := by
    simp only [f, dif_pos (hLW hv)]
    exact ⟨_, ⟨⟨v, hLW hv⟩, hv, rfl⟩, rfl⟩
  have hr : N.directedReach F (f u₀.1) (f v₀.1) := by
    apply P₀.map_reach f
    intro e he
    have hends := P₀.endpoints_mem he
    have ht := hP₀ hends.1
    have hh := hP₀ hends.2
    by_cases hp : (π) ⟨G.tail e, hLW ht⟩ = (π) ⟨G.head e, hLW hh⟩
    · have he' : f (G.tail e) = f (G.head e) := by
        simp [f, dif_pos (hLW ht), dif_pos (hLW hh), hp]
      rw [he']
      exact .refl
    · let a : G.missedArcs D.family W B D.laminar := ⟨e, hLW ht, hLW hh, hp⟩
      have hat : N.tail (.inl a) = f (G.tail e) := by simp [N, f, a, missedNetwork, pairedExterior, hLW ht]
      have hah : N.head (.inl a) = f (G.head e) := by simp [N, f, a, missedNetwork, pairedExterior, hLW hh]
      exact .single ⟨.inl a, by simp [F, hat, hah, hf _ ht, hf _ hh], hat, hah⟩
  have hr' : N.directedReach F (.inl ((π) u₀)) (.inl ((π) v₀)) := by
    simpa only [f, dif_pos u₀.2, dif_pos v₀.2] using hr
  obtain ⟨R, hR⟩ := Walk.exists_of_directedReach hr'
  refine ⟨R, R.vertices_subset ?_ ?_⟩
  · exact ⟨_, ⟨v₀, hv₀, rfl⟩, rfl⟩
  · intro e he
    have hp : 0 < F e := hR e he
    by_contra hn
    simp [F, hn] at hp


/-- The family used for the ordinary witness includes the real copy of W
as a tight structural set. The other sets are the surviving proper
descendants, each with its original boundary flow. -/
theorem missed_ordinary_laminar [Fintype P] [DecidableEq P] [Subsingleton P] (mark : J → P)
    (hproper : P → (↑W : Set V) ≠ Set.univ)
    (hregion : W = Finset.univ ∨ Nonempty P) (hpos : ∀ j, 0 < mass j)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
    let image (L : Finset V) : Finset (MissedQuotient D.family W B D.laminar ⊕ P) :=
      Finset.univ.filter (· ∈ Sum.inl '' missedImage D.family W B D.laminar L)
    ∃ I : N.StronglyLaminar,
      I.family = (if W ∈ D.family then insert W (survivingDescendants D.family W B) else survivingDescendants D.family W B).image image ∧ I.x = (X) := by
  let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
  let image (L : Finset V) : Finset (MissedQuotient D.family W B D.laminar ⊕ P) :=
    Finset.univ.filter (· ∈ Sum.inl '' missedImage D.family W B D.laminar L)
  let kept := if W ∈ D.family then insert W (survivingDescendants D.family W B)
    else survivingDescendants D.family W B
  have hcases {L : Finset V} (hL : L ∈ kept) :
      (L = W ∧ W ∈ D.family) ∨ L ∈ survivingDescendants D.family W B := by
    by_cases hW : W ∈ D.family
    · rcases Finset.mem_insert.mp (show L ∈ insert W (survivingDescendants D.family W B) from
        by simpa only [kept, if_pos hW] using hL) with he | hs
      · exact Or.inl ⟨he, hW⟩
      · exact Or.inr hs
    · exact Or.inr (by simpa only [kept, if_neg hW] using hL)
  have hdata (L : Finset V) (hL : L ∈ kept) : L ∈ D.family ∧ L ⊆ W := by
    rcases hcases hL with ⟨rfl, hW⟩ | hL
    · exact ⟨hW, le_rfl⟩
    · have hL' := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
      exact ⟨hL'.1, hL'.2.le⟩
  have hpull (L : Finset V) (hL : L ∈ kept) :
      missedRealCut D.family W B D.laminar (missedImage D.family W B D.laminar L) = (↑L : Set V) := by
    rcases hcases hL with ⟨rfl, _⟩ | hL
    · ext v
      exact ⟨Exists.fst, fun hv => ⟨hv, ⟨v, hv⟩, hv, rfl⟩⟩
    · exact survivingDescendant_cut D.laminar hL
  have himage (L : Finset V) (v : MissedQuotient D.family W B D.laminar ⊕ P) :
      v ∈ image L ↔ v ∈ Sum.inl '' missedImage D.family W B D.laminar L := by
    simp [image]
  have hnonempty (L : Finset V) (hL : L ∈ kept) : (image L).Nonempty := by
    obtain ⟨u, hu⟩ := D.laminar.1 L (hdata L hL).1
    let v : {v // v ∈ W} := ⟨u, (hdata L hL).2 hu⟩
    exact ⟨.inl ((π) v), (himage L _).2 ⟨_, ⟨v, hu, rfl⟩, rfl⟩⟩
  have himageProper (L : Finset V) (hL : L ∈ kept) :
      (↑(image L) : Set (MissedQuotient D.family W B D.laminar ⊕ P)) ≠ Set.univ := by
    intro h
    rcases hregion with hW | hp

    · apply D.proper L (hdata L hL).1
      rw [← hpull L hL]
      apply Set.eq_univ_of_forall
      intro v
      have hv : v ∈ W := hW.symm ▸ Finset.mem_univ v
      have he : (Sum.inl ((π) ⟨v, hv⟩) : MissedQuotient D.family W B D.laminar ⊕ P) ∈ (↑(image L) : Set _) := by
        rw [h]; trivial
      obtain ⟨q, hq, he⟩ := (himage L _).mp he
      exact ⟨hv, Sum.inl.inj he ▸ hq⟩
    · obtain ⟨p⟩ := hp
      have he : (Sum.inr p : MissedQuotient D.family W B D.laminar ⊕ P) ∈ (↑(image L) : Set _) := by
        rw [h]; trivial
      obtain ⟨q, _, he⟩ := (himage L _).mp he
      cases he
  have hmono {L M : Finset V} (h : L ⊆ M) : image L ⊆ image M := by
    intro q hq
    obtain ⟨r, ⟨v, hv, hvr⟩, hrq⟩ := (himage L q).mp hq
    exact (himage M q).mpr ⟨r, ⟨v, h hv, hvr⟩, hrq⟩
  have hdis {L M : Finset V} (hM : M ∈ kept) (hd : Disjoint L M) :
      Disjoint (image L) (image M) := by
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (himage L q).mp hqL
    obtain ⟨r, hr, he⟩ := (himage M _).mp hqM
    have hm : u.1 ∈ missedRealCut D.family W B D.laminar
        (missedImage D.family W B D.laminar M) :=
      ⟨u.2, Sum.inl.inj he ▸ hr⟩
    rw [hpull M hM] at hm
    exact Finset.disjoint_left.mp hd hu hm
  have hf : N.SubtourFeasible (fun e => ((X) e : ℝ)) :=
    G.missed_ordinary_feasible D W B entry exit mass mark hproper (fun j => (hpos j).le) hin hout
  let I : N.StronglyLaminar := {
    family := kept.image image
    laminar := by
      constructor
      · intro J hJ
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hJ
        exact hnonempty L hL
      · intro J hJ J' hJ'
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hJ
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hJ'
        rcases D.laminar.2 L (hdata L hL).1 M (hdata M hM).1 with hd | hl | hm
        · exact Or.inl (hdis hM hd)
        · exact Or.inr (Or.inl (hmono hl))
        · exact Or.inr (Or.inr (hmono hm))
    proper := by
      intro J hJ
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hJ
      exact himageProper L hL
    weight := fun _ => 1
    positive := fun _ _ => zero_lt_one
    x := (X)
    support := by
      rintro (a | ⟨j, b⟩)
      · exact D.support a.1
      · exact hpos j
    feasible := hf
    tight := by
      intro J hJ
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hJ
      have he : (↑(image L) : Set (MissedQuotient D.family W B D.laminar ⊕ P)) =
          Sum.inl '' missedImage D.family W B D.laminar L := Set.ext (himage L)
      rw [he, G.missed_paired_incoming D W B entry exit _ mass hin, hpull L hL]
      exact D.tight L (hdata L hL).1
    connected := subtour_walks N hf
    internalConnected := by
      intro J hJ u v hu hv
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hJ
      have hd := hdata L hL
      obtain ⟨R, hR⟩ := G.missed_image_paths D W B entry exit mark L hd.2
        (D.internalConnected L hd.1) u v ((himage L u).mp hu) ((himage L v).mp hv)
      exact ⟨R, fun w hw => (himage L w).mpr (hR hw)⟩
  }
  exact ⟨I, rfl, rfl⟩


/-- A missed child becomes a quotient vertex with unit indegree and
outdegree. Its original tight cut is exactly the singleton cut. -/
theorem missed_paired_child_degree (mark : J → P)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩)
    (L : Finset V) (hL : L ∈ children D.family W B)
    (q : MissedQuotient D.family W B D.laminar)
    (hq : missedImage D.family W B D.laminar L = {q}) :
    let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
    N.indegree (X) (.inl q) = 1 ∧ N.outdegree (X) (.inl q) = 1 := by
  let N := (K).pairedExterior ((π) ∘ entry) ((π) ∘ exit) mark
  have hd := missed_child_data hL
  have hsurv : L ∈ survivingDescendants D.family W B :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd.1, hd.2.1⟩, Or.inr hL⟩
  have hcut := survivingDescendant_cut D.laminar hsurv
  have hi := G.missed_paired_incoming D W B entry exit mark mass hin (missedImage D.family W B D.laminar L)
  have hbal := G.missed_paired_balance D W B entry exit mass mark hin hout (.inl q)
  rw [hcut, D.tight L hd.1, hq, Set.image_singleton] at hi
  rw [(singleton_degrees N (G.paired_quotient_loopless D W B entry exit mark) (X) (.inl q)).1] at hi
  exact ⟨hi, hbal.symm.trans hi⟩


end
end ATSP.Network

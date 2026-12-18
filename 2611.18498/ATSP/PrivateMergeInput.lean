import ATSP.QuotientWitness
import ATSP.VirtualBackbone

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] (G : Network V A)

noncomputable section

local instance {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

variable (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone)
variable (entry exit : J → {v // v ∈ W}) (mass : J → ℚ)

local notation "Q" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "K" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (K) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "X" => pairedExteriorFlow (fun a : G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar =>
  D.x (Subtype.val a)) mass

def privateBackboneVertices : Set ((Q) ⊕ J) :=
  (Sum.inl '' {q | ∃ u : {v // v ∈ W}, u.1 ∈ B.vertices ∧ (π) u = q}) ∪ Set.range Sum.inr

def contractedChildVertices : Set ((Q) ⊕ J) :=
  Sum.inl '' {q | ∃ L ∈ children D.family W (B.vertexFinset G),
    missedImage D.family W (B.vertexFinset G) D.laminar L = {q}}

local notation "B₀" => privateBackboneVertices G (J := J) D W B
local notation "Z" => contractedChildVertices G (J := J) D W B

omit [Fintype J] in
theorem privateBackbone_root (r : {v // v ∈ W}) (hr : r.1 ∈ B.vertices) :
    Sum.inl ((π) r) ∈ (B₀) := Or.inl ⟨_, ⟨r, hr, rfl⟩, rfl⟩

/-- Build the cover input from the region quotient and its witness.
The top region has an empty exterior type. -/
theorem region_merge_input
    (witness : LaminarWitnessExistence)
    (hW : W ∈ D.family ∨ W = Finset.univ) (hsize : 2 ≤ W.card)
    (hexterior : J → (↑W : Set V) ≠ Set.univ)
    (r : {v // v ∈ W}) (hr : r.1 ∈ B.vertices)
    (hpos : ∀ j, 0 < mass j)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩)
    (objective : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool) → ℝ)
    (hobj : ∀ a, (N).tail a ∉ (B₀) → (N).head a ∉ (B₀) → 0 ≤ objective a) :
    let root := Sum.inl ((π) r)
    let B' := (N).virtualBackbone (B₀) root (G.privateBackbone_root D W B r hr)
    ∃ data : ((N).withVirtualBackbone (B₀) root).MergeCoverInput B',
      data.x = Sum.elim (X) (fun _ => 0) ∧
      data.objective = Sum.elim objective (fun _ => 0) ∧ data.designated = (Z) ∧
      ∃ rank, data.rank = pairedExteriorRank rank ∧ G.RespectsSurvivingCuts D W B rank := by
  let root : (Q) ⊕ J := Sum.inl ((π) r)
  have hroot : root ∈ (B₀) := G.privateBackbone_root D W B r hr
  have hbalanced := G.missed_paired_balance D W (B.vertexFinset G) entry exit mass (id : J → J) hin hout
  have hw : ∃ (rank : (Q) → ℕ) (f : _ → ℚ),
      (N).Witness (pairedExteriorRank rank) (B₀)
        (fun a => ((X) a : ℝ)) (fun a => (f a : ℝ)) ∧ G.RespectsSurvivingCuts D W B rank := by
    rcases hW with hW | htop
    · exact G.missed_private_witness D W B entry exit mass witness hW hsize
        ⟨r.1, r.2, hr⟩ hpos hin hout
    · have hfull : (↑W : Set V) = Set.univ := by simp [htop]
      letI : IsEmpty J := ⟨fun j => hexterior j hfull⟩
      let outside : ∀ v, v ∉ W → J := fun v hv => (hv (htop.symm ▸ Finset.mem_univ v)).elim
      obtain ⟨I, C, f, -, hC, hf, hcuts⟩ := G.missed_ordinary_witness D W B entry exit mass
        (id : J → J) outside witness hexterior (Or.inl htop) ⟨r.1, r.2, hr⟩ hpos hin hout
      have hB : C.vertices ⊆ (B₀) := by
        rw [hC]
        rintro _ ⟨v, hv, rfl⟩
        have hvW : v ∈ W := htop.symm ▸ Finset.mem_univ v
        simpa only [ordinaryQuotientVertex, dif_pos hvW] using
          G.privateBackbone_root (J := J) D W B ⟨v, hvW⟩ hv
      let rank (q : (Q)) := laminarRanks I.family (.inl q)
      refine ⟨rank, f, ⟨hf.nonneg, hf.le_flow, ?_, ?_,
        fun v hv => hf.divergence_nonneg v (fun h => hv (hB h))⟩, hcuts⟩
      · rintro (a | ⟨j, _⟩) h
        · exact hf.forward _ (Nat.lt_of_succ_lt_succ h)
        · exact isEmptyElim j
      · rintro (a | ⟨j, _⟩) h
        · exact hf.backward _ (Nat.lt_of_succ_lt_succ h)
        · exact isEmptyElim j
  obtain ⟨rank, f, hf, hcuts⟩ := hw
  have hcut (S : Set ((Q) ⊕ J)) (hS : S.Nonempty) (hSB : S ⊆ (B₀)ᶜ) :
      1 ≤ (N).incoming (fun a => ((X) a : ℝ)) S := by
    let U := {v : (Q) | Sum.inl v ∈ S}
    have he : Sum.inl '' U = S := by
      ext v
      rcases v with v | v
      · simp [U]
      · have hn : (Sum.inr v : (Q) ⊕ J) ∉ S := fun h => hSB h (Or.inr ⟨v, rfl⟩)
        simp [hn]
    have hne : U.Nonempty := by
      obtain ⟨v, hv⟩ := hS
      rcases v with v | v
      · exact ⟨v, hv⟩
      · exact (hSB hv (Or.inr ⟨v, rfl⟩)).elim
    rw [← he, (N).rational_incoming,
      G.missed_paired_incoming D W (B.vertexFinset G) entry exit (id : J → J) mass hin,
      ← G.rational_incoming]
    have hpull : missedRealCut D.family W (B.vertexFinset G) D.laminar U ≠ Set.univ := by
      intro h
      have hmem : r.1 ∈ missedRealCut D.family W (B.vertexFinset G) D.laminar U :=
        h.symm ▸ Set.mem_univ _
      exact hSB ((missedRealCut_mem r.2).mp hmem) hroot
    exact D.feasible.2.2 _ (missedRealCut_nonempty hne) hpull
  have hdesignated : (Z) ⊆ (B₀)ᶜ := by
    rintro z ⟨q, ⟨L, hL, hq⟩, rfl⟩ hB
    rcases hB with ⟨p, ⟨v, hv, hp⟩, he⟩ | ⟨j, hj⟩
    · have hsurv : L ∈ survivingDescendants D.family W (B.vertexFinset G) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(missed_child_data hL).1, (missed_child_data hL).2.1⟩, Or.inr hL⟩
      have hm : v.1 ∈ missedRealCut D.family W (B.vertexFinset G) D.laminar
          (missedImage D.family W (B.vertexFinset G) D.laminar L) := by
        refine ⟨v.2, ?_⟩
        rw [hq, hp, Sum.inl.inj he]
        rfl
      rw [survivingDescendant_cut D.laminar hsurv] at hm
      exact Finset.disjoint_left.mp (missed_child_data hL).2.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hm
    · cases hj
  have hunit (v : (Q) ⊕ J) (hv : v ∈ (Z)) :
      (N).indegree (X) v = 1 ∧ (N).outdegree (X) v = 1 := by
    obtain ⟨q, ⟨L, hL, hq⟩, rfl⟩ := hv
    exact G.missed_paired_child_degree D W (B.vertexFinset G) entry exit mass
      (id : J → J) hin hout L hL q hq
  let data := (N).virtual_merge_input (B₀) root hroot (X) f objective (pairedExteriorRank rank)
    (Z) hbalanced hf hcut hdesignated hunit hobj
  exact ⟨data, rfl, rfl, rfl, rank, rfl, hcuts⟩

/-- The cut part of the adjusted objective includes the surviving proper
descendants and each missed child's boundary. Its fractional value is
exactly twice the surviving weights. -/
theorem private_quotient_cut_cost
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    let keep := survivingDescendants D.family W (B.vertexFinset G)
    let shore (L : Finset V) : Set ((Q) ⊕ J) :=
      Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L
    let c (e : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool)) :=
      ∑ L ∈ keep, if (N).enters (shore L) e ∨ (N).enters (shore L)ᶜ e then D.weight L else 0
    cost c (fun a => ((X) a : ℝ)) = ∑ L ∈ keep, 2 * D.weight L := by
  let keep := survivingDescendants D.family W (B.vertexFinset G)
  let shore (L : Finset V) : Set ((Q) ⊕ J) :=
    Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L
  let Y := (N)
  let x : _ → ℝ := fun a => ((X) a : ℝ)
  have hcuts (L : Finset V) (hL : L ∈ keep) :
      Y.incoming x (shore L) = 1 ∧ Y.incoming x (shore L)ᶜ = 1 := by
    have hLf := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
    have hpull := survivingDescendant_cut D.laminar hL
    have he : (↑(G.incoming D.x (↑L : Set V)) : ℝ) = 1 := by rw [D.tight L hLf, Rat.cast_one]
    have ho : (↑(G.incoming D.x (↑L : Set V)ᶜ) : ℝ) = 1 := by
      rw [← G.rational_incoming, ← G.cut_balance D.feasible.2.1, G.rational_incoming]
      exact he
    have hI := G.missed_paired_incoming D W (B.vertexFinset G) entry exit (id : J → J) mass hin
      (missedImage D.family W (B.vertexFinset G) D.laminar L)
    have hO := G.missed_paired_outgoing D W (B.vertexFinset G) entry exit (id : J → J) mass hout
      (missedImage D.family W (B.vertexFinset G) D.laminar L)
    rw [hpull] at hI hO
    change (Y.incoming (fun a => ((X) a : ℝ)) (shore L) = 1) ∧
      (Y.incoming (fun a => ((X) a : ℝ)) (shore L)ᶜ = 1)
    rw [Y.rational_incoming, Y.rational_incoming, hI, hO]
    exact ⟨he, ho⟩
  change cost (fun e => ∑ L ∈ keep, if Y.enters (shore L) e ∨ Y.enters (shore L)ᶜ e then D.weight L else 0)
    x = _
  unfold cost
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L hL
  have hsum :
      (∑ e, (if Y.enters (shore L) e ∨ Y.enters (shore L)ᶜ e then D.weight L else 0) * x e) =
        D.weight L * (Y.incoming x (shore L) + Y.incoming x (shore L)ᶜ) := by
    unfold incoming
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : Y.enters (shore L) e <;> by_cases h2 : Y.enters (shore L)ᶜ e
    · exact (h1.1 (by simpa using h2.1)).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsum, (hcuts L hL).1, (hcuts L hL).2]
  ring


def privateHeadPrice (φ : V → ℝ) : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool) → ℝ
  | .inl a => φ (G.head a.1)
  | .inr (_, false) => 0
  | .inr (j, true) => φ (entry j).1

def privateTailPrice (φ : V → ℝ) : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool) → ℝ
  | .inl a => φ (G.tail a.1)
  | .inr (j, false) => φ (exit j).1
  | .inr (_, true) => 0

omit [Fintype V] in
private theorem weighted_boundary_marginal {T E J : Type} [Fintype E] [Fintype J] [DecidableEq T]
    (port : J → T) (representative : T → V) (endpoint : E → V) (p : E → Prop)
    (mass : J → ℚ) (x : E → ℚ) (φ : V → ℝ)
    (h : ∀ u, (∑ j, if port j = u then mass j else 0) =
      ∑ a, if p a ∧ endpoint a = representative u then x a else 0) (u : T) :
    (∑ j, if port j = u then (mass j : ℝ) * φ (representative (port j)) else 0) =
      ∑ a, if p a ∧ endpoint a = representative u then (x a : ℝ) * φ (endpoint a) else 0 := by
  have he := congrArg (Rat.castHom ℝ) (h u)
  rw [map_sum, map_sum] at he
  simp only [apply_ite, Rat.coe_castHom, map_zero] at he
  have hmul := congrArg (fun z => z * φ (representative u)) he
  simp only [Finset.sum_mul] at hmul
  calc
    _ = ∑ j, (if port j = u then (mass j : ℝ) else 0) * φ (representative u) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : port j = u <;> simp [hj]
    _ = ∑ a, (if p a ∧ endpoint a = representative u then (x a : ℝ) else 0) * φ (representative u) :=
      hmul
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : p a ∧ endpoint a = representative u <;> simp [ha]

omit [Fintype V] in
private theorem sum_weighted_ports {E : Type} [Fintype E] (L : Finset V)
    (x : E → ℚ) (p : E → Prop) (endpoint : E → V)
    (h : ∀ a, p a → endpoint a ∈ L) (φ : V → ℝ) :
    (∑ a, if p a then (x a : ℝ) * φ (endpoint a) else 0) =
      ∑ u : {v // v ∈ L}, (↑(∑ a, if p a ∧ endpoint a = u.1 then x a else 0) : ℝ) * φ u.1 := by
  have he (u : {v // v ∈ L}) :
      (↑(∑ a, if p a ∧ endpoint a = u.1 then x a else 0) : ℝ) * φ u.1 =
        ∑ a, if p a ∧ endpoint a = u.1 then (x a : ℝ) * φ u.1 else 0 := by
    change (Rat.castHom ℝ) (∑ a, if p a ∧ endpoint a = u.1 then x a else 0) * φ u.1 = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : p a
  · rw [if_pos hp, Finset.sum_eq_single ⟨endpoint a, h a hp⟩]
    · simp [hp]
    · intro v _ hv
      have hn : endpoint a ≠ v.1 := fun h' => hv (Subtype.ext h'.symm)
      simp [hp, hn]
    · simp
  · simp [hp]

/-- The adjusted endpoint terms use the individual original ports of
the cut, so they have precisely the two transportation endpoint sums. -/
theorem private_quotient_endpoint_cost
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩)
    (L : Finset V) (hL : L ∈ survivingDescendants D.family W (B.vertexFinset G))
    (φ ψ : V → ℝ) :
    let S := Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L
    (N).incoming (fun e => ((X) e : ℝ) * G.privateHeadPrice D W B entry φ e) S +
      (N).incoming (fun e => ((X) e : ℝ) * G.privateTailPrice D W B exit ψ e) Sᶜ =
      endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
        (fun u => φ u.1) (fun v => ψ v.1) := by
  let S := missedImage D.family W (B.vertexFinset G) D.laminar L
  let Y := (N)
  let shoreL : Set ((Q) ⊕ J) := Sum.inl '' S
  let h (e : _) := ((X) e : ℝ) * G.privateHeadPrice D W B entry φ e
  let t (e : _) := ((X) e : ℝ) * G.privateTailPrice D W B exit ψ e
  have hpull := survivingDescendant_cut D.laminar hL
  have hin' := fun u => weighted_boundary_marginal (V := V) entry Subtype.val G.head
    (G.enters (↑W : Set V)) mass D.x φ (fun v => hin v) u
  have hout' := fun u => weighted_boundary_marginal (V := V) exit Subtype.val G.tail
    (G.enters (↑W : Set V)ᶜ) mass D.x ψ (fun v => hout v) u
  have hHi : Y.incoming h shoreL = G.incoming (fun a => (D.x a : ℝ) * φ (G.head a)) (↑L : Set V) := by
    have hh := G.missed_paired_incoming_flow D W (B.vertexFinset G) entry exit (id : J → J)
      (fun a => (D.x a : ℝ) * φ (G.head a)) (fun j => (mass j : ℝ) * φ (entry j).1) hin' S
    rw [hpull] at hh
    refine Eq.trans ?_ hh
    unfold incoming
    apply Finset.sum_congr rfl
    intro e _
    rcases e with a | ⟨j, b⟩
    · rfl
    · cases b
      · simp [Y, shoreL, pairedExterior, enters]
      · rfl
  have hTo : Y.incoming t shoreLᶜ = G.incoming (fun a => (D.x a : ℝ) * ψ (G.tail a)) (↑L : Set V)ᶜ := by
    have hh := G.missed_paired_outgoing_flow D W (B.vertexFinset G) entry exit (id : J → J)
      (fun a => (D.x a : ℝ) * ψ (G.tail a)) (fun j => (mass j : ℝ) * ψ (exit j).1) hout' S
    rw [hpull] at hh
    refine Eq.trans ?_ hh
    unfold incoming
    apply Finset.sum_congr rfl
    intro e _
    rcases e with a | ⟨j, b⟩
    · rfl
    · cases b
      · rfl
      · simp [Y, shoreL, pairedExterior, enters]
  change Y.incoming h shoreL + Y.incoming t shoreLᶜ = _
  rw [hHi, hTo]
  unfold incoming endpointValue StronglyLaminar.entryMass StronglyLaminar.exitMass
  rw [sum_weighted_ports L D.x (G.enters (↑L : Set V)) G.head (fun a ha => ha.2) φ,
    sum_weighted_ports L D.x (G.enters (↑L : Set V)ᶜ) G.tail (fun a ha => by simpa using ha.1) ψ]
  rfl


def privateAdjustedObjective (lam : ℝ) (τ d : Finset V → ℝ)
    (a b : Finset V → V → ℝ) (exterior : J → ℝ)
    (e : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool)) : ℝ :=
  let Y := (N)
  let shore (L : Finset V) : Set ((Q) ⊕ J) :=
    Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L
  (∑ L ∈ survivingDescendants D.family W (B.vertexFinset G),
    if Y.enters (shore L) e ∨ Y.enters (shore L)ᶜ e then D.weight L else 0) +
  (∑ L ∈ children D.family W (B.vertexFinset G),
    ((if Y.enters (shore L) e then G.privateHeadPrice D W B entry (fun u => τ L * d L / 2 - lam * a L u) e else 0) +
    (if Y.enters (shore L)ᶜ e then G.privateTailPrice D W B exit (fun u => τ L * d L / 2 - lam * b L u) e else 0))) +
  (match e with | .inr (j, false) => exterior j | _ => 0)

omit [Fintype J] in
/-- An internal arc has nonnegative adjusted cost. The bounded dual
variables make each child endpoint contribution nonnegative separately. -/
theorem privateAdjustedObjective_local_nonneg (lam : ℝ) (τ d : Finset V → ℝ)
    (a b : Finset V → V → ℝ) (exterior : J → ℝ)
    (hlam : 0 ≤ lam)
    (hτ : ∀ L ∈ children D.family W (B.vertexFinset G), lam ≤ τ L)
    (hd : ∀ L ∈ children D.family W (B.vertexFinset G), 0 ≤ d L)
    (ha : ∀ L ∈ children D.family W (B.vertexFinset G), ∀ u, a L u ≤ d L / 2)
    (hb : ∀ L ∈ children D.family W (B.vertexFinset G), ∀ u, b L u ≤ d L / 2)
    (e : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool))
    (ht : (N).tail e ∉ (B₀)) (hh : (N).head e ∉ (B₀)) :
    0 ≤ G.privateAdjustedObjective D W B entry exit lam τ d a b exterior e := by
  rcases e with e | ⟨j, b'⟩
  · unfold privateAdjustedObjective
    simp only [add_zero]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro L hL
      split
      · exact (D.positive L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).le
      · exact le_rfl
    · apply Finset.sum_nonneg
      intro L hL
      have h₁ (u : V) : 0 ≤ τ L * d L / 2 - lam * a L u := by
        have h := mul_le_mul_of_nonneg_left (ha L hL u) hlam
        have h' := mul_le_mul_of_nonneg_right (hτ L hL) (show 0 ≤ d L / 2 from div_nonneg (hd L hL) (by norm_num))
        linarith
      have h₂ (u : V) : 0 ≤ τ L * d L / 2 - lam * b L u := by
        have h := mul_le_mul_of_nonneg_left (hb L hL u) hlam
        have h' := mul_le_mul_of_nonneg_right (hτ L hL) (show 0 ≤ d L / 2 from div_nonneg (hd L hL) (by norm_num))
        linarith
      exact add_nonneg (by split <;> first | exact h₁ _ | exact le_rfl)
        (by split <;> first | exact h₂ _ | exact le_rfl)
  · cases b'
    · exact (hh (Or.inr ⟨j, rfl⟩)).elim
    · exact (ht (Or.inr ⟨j, rfl⟩)).elim

/-- The fractional comparison for the adjusted objective. The only
endpoint data are the actual transportation prices and their objective
values. The exterior residual is charged once per paired return. -/
theorem private_adjusted_fractional_cost
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩)
    (lam : ℝ) (τ d forward : Finset V → ℝ) (a b : Finset V → V → ℝ)
    (exterior : J → ℝ)
    (hdual : ∀ L ∈ children D.family W (B.vertexFinset G),
      endpointValue (fun u => (D.entryMass G L u : ℝ)) (fun v => (D.exitMass G L v : ℝ))
        (fun u => a L u.1) (fun v => b L v.1) = forward L) :
    cost (G.privateAdjustedObjective D W B entry exit lam τ d a b exterior) (fun e => ((X) e : ℝ)) =
      (∑ L ∈ survivingDescendants D.family W (B.vertexFinset G), 2 * D.weight L) +
      (∑ L ∈ children D.family W (B.vertexFinset G), (τ L * d L - lam * forward L)) +
      ∑ j, (mass j : ℝ) * exterior j := by
  let Y := (N)
  let x : _ → ℝ := fun e => ((X) e : ℝ)
  let shore (L : Finset V) : Set ((Q) ⊕ J) :=
    Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L
  let first (e : _) := ∑ L ∈ survivingDescendants D.family W (B.vertexFinset G),
    if Y.enters (shore L) e ∨ Y.enters (shore L)ᶜ e then D.weight L else 0
  let adj (L : Finset V) (e : _) :=
    (if Y.enters (shore L) e then G.privateHeadPrice D W B entry (fun u => τ L * d L / 2 - lam * a L u) e else 0) +
    (if Y.enters (shore L)ᶜ e then G.privateTailPrice D W B exit (fun u => τ L * d L / 2 - lam * b L u) e else 0)
  let extPart (e : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool)) :=
    match e with | .inr (j, false) => exterior j | _ => 0
  have hfirst := G.private_quotient_cut_cost D W B entry exit mass hin hout
  change cost first x = _ at hfirst
  have hadj (L : Finset V) (hL : L ∈ children D.family W (B.vertexFinset G)) :
      cost (adj L) x = τ L * d L - lam * forward L := by
    have hsurv : L ∈ survivingDescendants D.family W (B.vertexFinset G) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(missed_child_data hL).1,
        (missed_child_data hL).2.1⟩, Or.inr hL⟩
    let φ (u : V) := τ L * d L / 2 - lam * a L u
    let ψ (u : V) := τ L * d L / 2 - lam * b L u
    have hport := G.private_quotient_endpoint_cost D W B entry exit mass hin hout L hsurv φ ψ
    have he : cost (adj L) x =
        Y.incoming (fun e => x e * G.privateHeadPrice D W B entry φ e) (shore L) +
        Y.incoming (fun e => x e * G.privateTailPrice D W B exit ψ e) (shore L)ᶜ := by
      unfold cost incoming
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hi : Y.enters (shore L) e <;> by_cases ho : Y.enters (shore L)ᶜ e <;>
        simp [adj, hi, ho, φ, ψ, add_mul, mul_comm]
    rw [he, hport]
    let p := fun u => (D.entryMass G L u : ℝ)
    let r := fun u => (D.exitMass G L u : ℝ)
    have hp : ∑ u, p u = 1 := by
      have h := congrArg (Rat.castHom ℝ) (D.entryMass_total G L (missed_child_data hL).1)
      rw [map_sum, map_one] at h
      exact h
    have hr : ∑ u, r u = 1 := by
      have h := congrArg (Rat.castHom ℝ) (D.exitMass_total G L (missed_child_data hL).1)
      rw [map_sum, map_one] at h
      exact h
    change endpointValue p r (fun u => φ u.1) (fun u => ψ u.1) = _
    have hd' := hdual L hL
    change endpointValue p r (fun u => a L u.1) (fun u => b L u.1) = _ at hd'
    unfold endpointValue at hd' ⊢
    simp only [φ, ψ, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ lam, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hp, one_mul, ← Finset.sum_mul, hr, one_mul, ← hd']
    ring
  have hExt : cost extPart x = ∑ j, (mass j : ℝ) * exterior j := by
    unfold cost
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [extPart, x, pairedExteriorFlow, mul_comm]
  change cost (fun e => first e + (∑ L ∈ children D.family W (B.vertexFinset G), adj L e) + extPart e) x = _
  unfold cost
  simp only [add_mul, Finset.sum_add_distrib]
  rw [show (∑ e, first e * x e) = _ from hfirst, show (∑ e, extPart e * x e) = _ from hExt]
  congr 1
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun L hL => hadj L hL


end
end ATSP.Network

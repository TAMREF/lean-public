import ATSP.QuotientBackbone

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A]

/-- Number the sets by decreasing size, with a fixed injective tie break.
Only comparisons of the numbers are used by the witness. -/
def laminarSetNumber (L : Finset V) : ℕ :=
  (Fintype.card V - L.card) * Fintype.card (Finset V) + (Fintype.equivFin (Finset V) L).val

theorem laminarSetNumber_lt {L J : Finset V} (h : J.card < L.card) :
    laminarSetNumber L < laminarSetNumber J := by
  let n := Fintype.card V
  let m := Fintype.card (Finset V)
  let code := Fintype.equivFin (Finset V)
  have hL : L.card ≤ n := Finset.card_le_univ L
  have hJ : J.card ≤ n := Finset.card_le_univ J
  have hmul := Nat.mul_le_mul_right m (show n - L.card + 1 ≤ n - J.card by omega)
  have hlt : (n - L.card) * m + (code L).val < (n - L.card + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (code L).isLt _
  exact (hlt.trans_le hmul).trans_le (Nat.le_add_right ..)

def laminarRanks [DecidableEq V] (family : Finset (Finset V)) (v : V) : ℕ :=
  ((insert Finset.univ (family.filter (fun L => 2 ≤ L.card))).filter (v ∈ ·)).sup laminarSetNumber


theorem laminarSetNumber_injective : Function.Injective (laminarSetNumber (V := V)) := by
  intro L J h
  rcases lt_trichotomy L.card J.card with hl | he | hj
  · exact ((laminarSetNumber_lt hl).ne h.symm).elim
  · apply (Fintype.equivFin (Finset V)).injective
    apply Fin.ext
    unfold laminarSetNumber at h
    rw [he] at h
    exact Nat.add_left_cancel h
  · exact ((laminarSetNumber_lt hj).ne h).elim

/-- Vertices of the same rank have the same membership in every
nonsingleton laminar set. The maximum-number set is the smallest
containing one. -/
theorem laminarRanks_equal_membership [DecidableEq V] {family : Finset (Finset V)}
    (hfamily : Laminar family) {u v : V}
    (hrank : laminarRanks family u = laminarRanks family v)
    (L : Finset V) (hL : L ∈ family) (hlarge : 2 ≤ L.card) :
    u ∈ L ↔ v ∈ L := by
  let regions := insert Finset.univ (family.filter (fun L => 2 ≤ L.card))
  have comparable (X Y : Finset V) (hX : X ∈ regions) (hY : Y ∈ regions)
      (z : V) (hzX : z ∈ X) (hzY : z ∈ Y) : X ⊆ Y ∨ Y ⊆ X := by
    rcases Finset.mem_insert.mp hX with he | hX
    · exact Or.inr (he ▸ Finset.subset_univ _)
    rcases Finset.mem_insert.mp hY with he | hY
    · exact Or.inl (he ▸ Finset.subset_univ _)
    rcases hfamily.2 X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1 with hd | h | h
    · exact (Finset.disjoint_left.mp hd hzX hzY).elim
    · exact Or.inl h
    · exact Or.inr h
  have smallest (z : V) : ∃ X ∈ regions, z ∈ X ∧
      laminarRanks family z = laminarSetNumber X ∧
      ∀ Y ∈ regions, z ∈ Y → X ⊆ Y := by
    let s := regions.filter (z ∈ ·)
    have hu : Finset.univ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., Finset.mem_univ _⟩
    obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image s laminarSetNumber ⟨_, hu⟩
    obtain ⟨hXR, hzX⟩ := Finset.mem_filter.mp hX
    refine ⟨X, hXR, hzX, le_antisymm (Finset.sup_le hmax) (Finset.le_sup hX), ?_⟩
    intro Y hYR hzY
    rcases comparable X Y hXR hYR z hzX hzY with h | h
    · exact h
    · by_contra hn
      have hstrict : Y ⊂ X := lt_of_le_of_ne h (fun he => hn (he ▸ le_rfl))
      exact (laminarSetNumber_lt (Finset.card_lt_card hstrict)).not_ge
        (hmax Y (Finset.mem_filter.mpr ⟨hYR, hzY⟩))
  obtain ⟨X, _, hu, hX, hXu⟩ := smallest u
  obtain ⟨Y, _, hv, hY, hYv⟩ := smallest v
  have hXY := laminarSetNumber_injective (hX.symm.trans (hrank.trans hY))
  subst Y
  have hLR : L ∈ regions := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hL, hlarge⟩)
  exact ⟨fun h => hXu L hLR h hv, fun h => hYv L hLR h hu⟩

/-- The imported witness theorem for a strongly laminar instance. The
choice of tie break agrees with the manuscript's size order. -/
def LaminarWitnessExistence : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] (G : Network V A) (D : G.StronglyLaminar)
    (B : G.Backbone), (∀ L ∈ D.family, 2 ≤ L.card → ((↑L : Set V) ∩ B.vertices).Nonempty) →
    ∃ f : A → ℚ, G.Witness (laminarRanks D.family) B.vertices
      (fun a => (D.x a : ℝ)) (fun a => (f a : ℝ))

variable {J : Type} [Fintype J] (G : Network V A)
variable (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone)
variable (entry exit : J → {v // v ∈ W}) (mass : J → ℚ)

local notation "Q" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "K" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (K) ((π) ∘ entry) ((π) ∘ exit) (fun _ : J => Unit.unit)
local notation "M" => pairedExterior (K) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "X" => pairedExteriorFlow (fun a : G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar =>
  D.x (Subtype.val a)) mass

/-- A same-rank local arc cannot cross an uncontracted surviving cut. -/
def RespectsSurvivingCuts (rank : (Q) → ℕ) : Prop :=
  ∀ L ∈ survivingDescendants D.family W (B.vertexFinset G), ¬ Disjoint (B.vertexFinset G) L →
    ∀ u v, (¬ ∃ w : {x // x ∈ W}, w.1 ∈ B.vertices ∧ (π) w = u) →
      (¬ ∃ w : {x // x ∈ W}, w.1 ∈ B.vertices ∧ (π) w = v) →
      rank u = rank v →
      (u ∈ missedImage D.family W (B.vertexFinset G) D.laminar L ↔
        v ∈ missedImage D.family W (B.vertexFinset G) D.laminar L)

/-- Apply the laminar witness theorem on the quotient with either one
exterior vertex or no exterior vertex. The rank retains the membership
tests for nonsingleton surviving shores. -/
theorem missed_ordinary_witness {P : Type} [Fintype P] [DecidableEq P] [Subsingleton P]
    (mark : J → P) (outside : ∀ v, v ∉ W → P) (blackbox : LaminarWitnessExistence)
    (hproper : P → (↑W : Set V) ≠ Set.univ)
    (hregion : W = Finset.univ ∨ Nonempty P)
    (hmeet : ((↑W : Set V) ∩ B.vertices).Nonempty)
    (hpos : ∀ j, 0 < mass j)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    let net := pairedExterior (K) ((π) ∘ entry) ((π) ∘ exit) mark
    let image (L : Finset V) : Finset ((Q) ⊕ P) :=
      Finset.univ.filter (· ∈ Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L)
    let keep := survivingDescendants D.family W (B.vertexFinset G)
    ∃ (I : net.StronglyLaminar) (C : net.Backbone) (f : _ → ℚ),
      I.family = (if W ∈ D.family then insert W keep else keep).image image ∧
      C.vertices = (G.ordinaryQuotientVertex D W B outside) '' B.vertices ∧
      net.Witness (laminarRanks I.family) C.vertices
        (fun a => ((X) a : ℝ)) (fun a => (f a : ℝ)) ∧
      G.RespectsSurvivingCuts D W B (fun u => laminarRanks I.family (Sum.inl u)) := by
  obtain ⟨I, hI, hX⟩ := G.missed_ordinary_laminar D W (B.vertexFinset G) entry exit mass
    mark hproper hregion hpos hin hout
  obtain ⟨C, hC⟩ := G.ordinary_quotient_backbone D W B entry exit mass mark outside hin hout
  let image (L : Finset V) : Finset ((Q) ⊕ P) :=
    Finset.univ.filter (· ∈ Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L)
  have hmeetOf (L : Finset V) (v : V) (hv : v ∈ L) (hvW : v ∈ W) (hvB : v ∈ B.vertices) :
      ((↑(image L) : Set ((Q) ⊕ P)) ∩ C.vertices).Nonempty := by
    let q : (Q) ⊕ P := .inl ((π) ⟨v, hvW⟩)
    have hq : q ∈ image L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ⟨⟨v, hvW⟩, hv, rfl⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [hC]
    exact ⟨v, hvB, by simp [q, ordinaryQuotientVertex, hvW]⟩
  have hBw : ∀ L ∈ I.family, 2 ≤ L.card → ((↑L : Set ((Q) ⊕ P)) ∩ C.vertices).Nonempty := by
    intro L hL hcard
    rw [hI] at hL
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hL
    have hs' : S = W ∨ S ∈ survivingDescendants D.family W (B.vertexFinset G) := by
      by_cases hW : W ∈ D.family
      · exact Finset.mem_insert.mp (by simpa only [if_pos hW] using hS)
      · exact Or.inr (by simpa only [if_neg hW] using hS)
    rcases hs' with he | hs
    · subst S
      obtain ⟨v, hvW, hvB⟩ := hmeet
      exact hmeetOf W v hvW hvW hvB
    · obtain ⟨hdesc, hcond⟩ := Finset.mem_filter.mp hs
      have hSW := (Finset.mem_filter.mp hdesc).2.le
      rcases hcond with hnot | hchild
      · obtain ⟨v, hvB, hvS⟩ : ∃ v ∈ B.vertexFinset G, v ∈ S := by
          by_contra! h
          exact hnot (Finset.disjoint_left.mpr h)
        exact hmeetOf S v hvS (hSW hvS) (Finset.mem_filter.mp hvB).2
      · obtain ⟨q, hq⟩ := missed_child_image_singleton D.laminar hchild
        have he : image S = {Sum.inl q} := by
          ext u
          simp [image, hq, eq_comm]
        change 2 ≤ (image S).card at hcard
        rw [he, Finset.card_singleton] at hcard
        omega
  obtain ⟨f, hf⟩ := blackbox _ I C hBw
  rw [hX] at hf
  refine ⟨I, C, f, hI, hC, hf, ?_⟩
  intro L hL hhit u v hu hv hr
  by_cases hlarge : 2 ≤ (image L).card
  · have hmember : image L ∈ I.family := by
      rw [hI]
      refine Finset.mem_image.mpr ⟨L, ?_, rfl⟩
      by_cases hW : W ∈ D.family
      · simp only [if_pos hW]
        exact Finset.mem_insert_of_mem hL
      · simpa only [if_neg hW] using hL
    have he := laminarRanks_equal_membership I.laminar hr (image L) hmember hlarge
    simpa [image] using he
  · obtain ⟨b, hbB, hbL⟩ : ∃ b ∈ B.vertexFinset G, b ∈ L := by
      by_contra! h
      exact hhit (Finset.disjoint_left.mpr h)
    let b' : {x // x ∈ W} := ⟨b, (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.le hbL⟩
    have hbin : (Sum.inl ((π) b') : (Q) ⊕ P) ∈ image L :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ⟨b', hbL, rfl⟩, rfl⟩
    have hsmall := Finset.card_le_one.mp (show (image L).card ≤ 1 by omega)
    have houtside (q : (Q)) (hq : ¬ ∃ w : {x // x ∈ W}, w.1 ∈ B.vertices ∧ (π) w = q) :
        q ∉ missedImage D.family W (B.vertexFinset G) D.laminar L := by
      intro hq'
      have hin : (Sum.inl q : (Q) ⊕ P) ∈ image L :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq', rfl⟩
      exact hq ⟨b', (Finset.mem_filter.mp hbB).2, Sum.inl.inj (hsmall _ hbin _ hin)⟩
    exact iff_of_false (houtside u hu) (houtside v hv)

/-- Obtain the private witness by applying the imported theorem on the
ordinary one-exterior quotient. The old and new ranks agree in their
ordering on all real vertices, and the exterior ranks below them. -/
theorem missed_private_witness (blackbox : LaminarWitnessExistence)
    (hW : W ∈ D.family) (hsize : 2 ≤ W.card) (hmeet : ((↑W : Set V) ∩ B.vertices).Nonempty)
    (hpos : ∀ j, 0 < mass j)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    let realBack := {q : (Q) | ∃ u : {v // v ∈ W}, u.1 ∈ B.vertices ∧ (π) u = q}
    ∃ (rank : (Q) → ℕ) (f : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool) → ℚ),
      (M).Witness (pairedExteriorRank rank) ((Sum.inl '' realBack) ∪ Set.range Sum.inr)
        (fun a => ((X) a : ℝ)) (fun a => (f a : ℝ)) ∧ G.RespectsSurvivingCuts D W B rank := by
  classical
  let realBack := {q : (Q) | ∃ u : {v // v ∈ W}, u.1 ∈ B.vertices ∧ (π) u = q}
  obtain ⟨I, C, f, hI, hC, hf, hcuts⟩ := G.missed_ordinary_witness D W B entry exit mass
    (fun _ : J => ()) (fun _ _ => ()) blackbox (fun _ => D.proper W hW) (Or.inr ⟨()⟩) hmeet hpos hin hout
  let image (L : Finset V) : Finset ((Q) ⊕ Unit) :=
    Finset.univ.filter (· ∈ Sum.inl '' missedImage D.family W (B.vertexFinset G) D.laminar L)
  have hI' : I.family = (insert W (survivingDescendants D.family W (B.vertexFinset G))).image image := by
    simpa only [if_pos hW] using hI
  let rank (q : (Q)) := laminarRanks I.family (Sum.inl q)
  have hWimage : image W ∈ I.family := by rw [hI']; exact Finset.mem_image.mpr ⟨W, Finset.mem_insert_self .., rfl⟩
  have hWproper : image W ≠ Finset.univ := by
    intro h
    have hmem : (Sum.inr () : (Q) ⊕ Unit) ∈ image W := h.symm ▸ Finset.mem_univ _
    obtain ⟨q, -, hq⟩ := (Finset.mem_filter.mp hmem).2
    cases hq
  have hWlarge : 2 ≤ (image W).card := by
    obtain ⟨v, hvW, hvB⟩ := hmeet
    have hne : ∃ w ∈ W, w ≠ v := by
      by_contra! h
      have hsub : W ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (h w hw)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    obtain ⟨w, hwW, hw⟩ := hne
    let qv : (Q) ⊕ Unit := .inl ((π) ⟨v, hvW⟩)
    let qw : (Q) ⊕ Unit := .inl ((π) ⟨w, hwW⟩)
    have hq : qv ≠ qw := fun he =>
      hw (congrArg Subtype.val (missedPort_backbone_singleton (Sum.inl.inj he)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩))).symm
    have hsub : {qv, qw} ⊆ image W := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ⟨⟨v, hvW⟩, hvW, rfl⟩, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ⟨⟨w, hwW⟩, hwW, rfl⟩, rfl⟩
    have hle := Finset.card_le_card hsub
    simpa [Finset.card_insert_of_notMem, hq] using hle
  have hExtRank : laminarRanks I.family (Sum.inr ()) = laminarSetNumber (Finset.univ : Finset ((Q) ⊕ Unit)) := by
    unfold laminarRanks
    have he : ((insert Finset.univ (I.family.filter (fun L => 2 ≤ L.card))).filter
        ((Sum.inr () : (Q) ⊕ Unit) ∈ ·)) = {Finset.univ} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨hL, -⟩, hExt⟩
        · rfl
        · rw [hI'] at hL
          obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨q, -, he⟩ := (Finset.mem_filter.mp hExt).2
          cases he
      · rintro rfl
        exact ⟨Or.inl rfl, Finset.mem_univ _⟩
    rw [he, Finset.sup_singleton]
  have hrank (q : (Q)) : laminarRanks I.family (Sum.inr ()) < rank q := by
    have hL : (image W).card < (Finset.univ : Finset ((Q) ⊕ Unit)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hWproper⟩)
    have hq : Sum.inl q ∈ image W := by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, ⟨v, v.2, rfl⟩, rfl⟩
    rw [hExtRank]
    exact (laminarSetNumber_lt hL).trans_le (Finset.le_sup (f := laminarSetNumber)
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hWimage, hWlarge⟩), hq⟩))
  let realOrdinary := (Sum.inl '' realBack) ∪ (Set.range Sum.inr : Set ((Q) ⊕ Unit))
  have hCsub : C.vertices ⊆ realOrdinary := by
    rw [hC]
    rintro u ⟨v, hv, rfl⟩
    by_cases h : v ∈ W
    · exact Or.inl ⟨_, ⟨⟨v, h⟩, hv, rfl⟩, by simp [ordinaryQuotientVertex, h]⟩
    · exact Or.inr ⟨(), by simp [ordinaryQuotientVertex, h]⟩
  have hw : (N).Witness (pairedExteriorRank rank) realOrdinary (fun a => ((X) a : ℝ)) (fun a => (f a : ℝ)) := by
    refine ⟨hf.nonneg, hf.le_flow, ?_, ?_, fun v hv => hf.divergence_nonneg v (fun h => hv (hCsub h))⟩
    · rintro (a | ⟨j, b⟩) h
      · apply hf.forward
        change rank ((K).tail a) + 1 < rank ((K).head a) + 1 at h
        exact Nat.lt_of_succ_lt_succ h
      · cases b
        · change rank ((π) (exit j)) + 1 < 0 at h
          omega
        · exact hf.forward _ (hrank ((π) (entry j)))
    · rintro (a | ⟨j, b⟩) h
      · apply hf.backward
        change rank ((K).head a) + 1 < rank ((K).tail a) + 1 at h
        exact Nat.lt_of_succ_lt_succ h
      · cases b
        · exact hf.backward _ (hrank ((π) (exit j)))
        · change rank ((π) (entry j)) + 1 < 0 at h
          omega
  exact ⟨rank, f, (K).paired_exterior_witness ((π) ∘ entry) ((π) ∘ exit)
    (fun a => ((X) a : ℝ)) (fun a => (f a : ℝ)) rank realBack hw, hcuts⟩

end
end ATSP.Network

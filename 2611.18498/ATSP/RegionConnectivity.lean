import ATSP.RegionCircuits

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] (G : Network V A)

local instance {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
variable (W : Finset V) (B : G.Backbone)
variable (entry exit : J → {v // v ∈ W})
variable (hW : W ∈ D.family ∨ W = Finset.univ)
variable (r : {v // v ∈ W}) (hr : r.1 ∈ B.vertices)

local notation "kids" => children D.family W (B.vertexFinset G)
local notation "Qv" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "Kq" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (Kq) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "Pa" => (G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar ⊕ (J × Bool))
local notation "B₀" => privateBackboneVertices G (J := J) D W B
local notation "E" => (G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar ⊕ (J × Bool)) ⊕
  (Subtype (· ∈ privateBackboneVertices G (J := J) D W B) × Bool)
local notation "Row" => RestoredRegionCircuit G D P W B entry exit hW

local notation "Y" => withVirtualBackbone
  (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J))
  (privateBackboneVertices G (J := J) D W B)
  (Sum.inl (missedPort D.family W (Backbone.vertexFinset G B) D.laminar r))

local notation "virt" => virtualBackbone
  (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J))
  (privateBackboneVertices G (J := J) D W B)
  (Sum.inl (missedPort D.family W (Backbone.vertexFinset G B) D.laminar r))
  (privateBackbone_root G D W B r hr)

/-- Collapse the virtual backbone to the single fiber represented by the
actual inherited backbone. -/
def collapseVirtualBackbone (q : Qv ⊕ J) : Option Qv ⊕ V :=
  if q ∈ (B₀) then .inl none else
    match q with
    | .inl q => .inl (some q)
    | .inr _ => .inl none

/-- The real vertex map. Vertices outside the region and off the inherited
backbone keep their own separate labels. -/
def restoredPort (v : V) : Option Qv ⊕ V :=
  if v ∈ B.vertices then .inl none
  else if hv : v ∈ W then .inl (some ((π) ⟨v, hv⟩))
  else .inr v

omit [Fintype J] in
theorem restoredPort_inside (v : {v // v ∈ W}) :
    G.restoredPort D W B v.1 = G.collapseVirtualBackbone D W B (Sum.inl ((π) v) : Qv ⊕ J) := by
  have he : (Sum.inl ((π) v) : Qv ⊕ J) ∈ (B₀) ↔ v.1 ∈ B.vertices := by
    constructor
    · rintro (⟨q, ⟨u, hu, he⟩, hv⟩ | ⟨j, he⟩)
      · have h := missedPort_backbone_singleton (he.trans (Sum.inl.inj hv))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        exact h ▸ hu
      · cases he
    · exact G.privateBackbone_root D W B v
  by_cases hv : v.1 ∈ B.vertices <;>
    simp [restoredPort, collapseVirtualBackbone, hv, he]

omit [Fintype J] in
theorem restoredPort_fiber (u v : V) (h : G.restoredPort D W B u = G.restoredPort D W B v) :
    u = v ∨ (u ∈ B.vertices ∧ v ∈ B.vertices) ∨ ∃ L ∈ (kids), u ∈ L ∧ v ∈ L := by
  by_cases hu : u ∈ B.vertices <;> by_cases hv : v ∈ B.vertices
  · exact Or.inr (Or.inl ⟨hu, hv⟩)
  · by_cases hWv : v ∈ W <;> simp [restoredPort, hu, hv, hWv] at h
  · by_cases hWu : u ∈ W <;> simp [restoredPort, hu, hv, hWu] at h
  · by_cases hWu : u ∈ W <;> by_cases hWv : v ∈ W
    · have he : (π) ⟨u, hWu⟩ = (π) ⟨v, hWv⟩ := by
        simpa [restoredPort, hu, hv, hWu, hWv] using h
      rcases missedPort_eq.mp he with he | he
      · exact Or.inl (congrArg Subtype.val he)
      · exact Or.inr (Or.inr he)
    · simp [restoredPort, hu, hv, hWu, hWv] at h
    · simp [restoredPort, hu, hv, hWu, hWv] at h
    · exact Or.inl (by simpa [restoredPort, hu, hv, hWu, hWv] using h)

def collapsedRegionNetwork : Network (Option Qv ⊕ V) (E) where
  tail := G.collapseVirtualBackbone D W B ∘ (Y).tail
  head := G.collapseVirtualBackbone D W B ∘ (Y).head

variable {T : G.ChildTransports D P W B} {θ : ℝ} {obj : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool) → ℝ}
variable {rank : MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar → ℕ} {α comparison : ℝ}
variable (M : G.MergedRegionCircuits D P W B entry exit hW r hr T θ obj rank α comparison)

variable {G D P W B entry exit hW r hr} in
def MergedRegionCircuits.retainedCounts : A → ℕ :=
  ((M.localRows ++ M.terminalRows).map (fun C => C.2.circuit.counts)).sum

variable {G D P W B entry exit hW r hr} in
def MergedRegionCircuits.quotientCounts : (E) → ℕ :=
  (virt).arcs + Sum.elim ((M.localRows.map (fun C => C.1.counts)).sum +
    (M.terminalRows.map (fun C => C.1.counts)).sum) (fun _ => 0)

private theorem sum_eval {I F : Type} (l : List I) (f : I → F → ℕ) (e : F) :
    (l.map f).sum e = (l.map (fun i => f i e)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

variable {G D P W B entry exit hW r hr} in
theorem MergedRegionCircuits.retained_label_occurs (e : Pa) (he : 0 < M.quotientCounts (.inl e)) :
    ∃ C ∈ M.localRows ++ M.terminalRows, e ∈ C.1.2.arcs := by
  have hpos : 0 < ((M.localRows ++ M.terminalRows).map (fun C => C.1.counts)).sum e := by
    rw [List.map_append, List.sum_append]
    change 0 < 0 + (((M.localRows.map (fun C => C.1.counts)).sum +
      (M.terminalRows.map (fun C => C.1.counts)).sum) e) at he
    simpa only [zero_add] using he
  by_contra! h
  rw [sum_eval] at hpos
  have hz : (((M.localRows ++ M.terminalRows).map (fun C => C.1.counts e)).sum) = 0 := by
    apply List.sum_eq_zero_iff.mpr
    intro a ha
    obtain ⟨C, hc, rfl⟩ := List.mem_map.mp ha
    exact Nat.eq_zero_of_not_pos (fun hn => h C hc ((C.1.2.counts_pos _).mp hn))
  omega

variable {G D P W B entry exit hW r hr} in
theorem MergedRegionCircuits.retained_counts_ge {C : Row} (hC : C ∈ M.localRows ++ M.terminalRows) (a : A) :
    C.2.circuit.counts a ≤ (B.arcs + M.retainedCounts) a := by
  have hmem := List.mem_map_of_mem (f := fun C : Row => C.2.circuit) hC
  have h := circuit_count_le hmem a
  change C.2.circuit.counts a ≤ B.arcs a + M.retainedCounts a
  unfold MergedRegionCircuits.retainedCounts
  rw [List.map_map] at h
  exact h.trans (Nat.le_add_left ..)

omit [Fintype J] in
theorem child_outside_virtual (L : ↥(kids)) (q : Qv)
    (hq : missedImage D.family W (B.vertexFinset G) D.laminar L.1 = {q}) :
    (Sum.inl q : Qv ⊕ J) ∉ (B₀) := by
  rintro (⟨p, ⟨v, hvB, hv⟩, h⟩ | ⟨j, h⟩)
  · have hm : (Sum.inl ((π) v) : Qv ⊕ J) ∈ G.survivingShore D W B L.1 :=
      ⟨q, hq.symm ▸ Set.mem_singleton q, congrArg Sum.inl (hv.trans (Sum.inl.inj h)).symm⟩
    have hvL := (G.survivingShore_mem (J := J) D W B (G.child_survives D W B L.2) v).mp hm
    exact Finset.disjoint_left.mp (missed_child_data L.2).2.2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩) hvL
  · cases h

variable {G D P W B entry exit hW r hr} in
/-- Quotient connectivity supplies an actual charged passage through
every missed child, in one of the retained circuits. -/
theorem MergedRegionCircuits.child_has_passage (L : ↥(kids)) :
    ∃ C ∈ M.localRows ++ M.terminalRows, ∃ p ∈ C.1.passages,
      G.quotientChild D W B ((N).head p.1) = some L := by
  obtain ⟨q, hq⟩ := missed_child_image_singleton D.laminar L.2
  have hnot := G.child_outside_virtual (J := J) D W B L q hq
  rcases (M.connected (.inl q)).cases_tail with hr' | ⟨u, -, e, he, hend⟩
  · exact (hnot (hr'.symm ▸ G.privateBackbone_root D W B r hr)).elim
  · have hreal : ∃ a, e = Sum.inl a := by
      rcases e with a | ⟨v, b⟩
      · exact ⟨a, rfl⟩
      · have ht : (Y).tail (.inr (v, b)) ∈ (B₀) := by
          cases b <;> first | exact v.2 | exact G.privateBackbone_root D W B r hr
        have hh : (Y).head (.inr (v, b)) ∈ (B₀) := by
          cases b <;> first | exact v.2 | exact G.privateBackbone_root D W B r hr
        rcases hend with h | h
        · exact (hnot (h.2 ▸ hh)).elim
        · exact (hnot (h.2 ▸ ht)).elim
    obtain ⟨a, rfl⟩ := hreal
    obtain ⟨C, hC, ha⟩ := M.retained_label_occurs a he
    have hv : Sum.inl q ∈ C.1.2.vertices := by
      rcases hend with h | h
      · exact h.2 ▸ (C.1.2.endpoints_mem ha).2
      · exact h.2 ▸ (C.1.2.endpoints_mem ha).1
    have hne : C.1.2.arcs ≠ [] := fun hh => by rw [hh] at ha; cases ha
    obtain ⟨p, hp, he'⟩ := C.1.passage_exists hne hv
    exact ⟨C, hC, p, hp, he' ▸ G.quotientChild_of_image D W B L q hq⟩

/-- Every positively used quotient label has a connection between its
two fibers in the actual retained multiset and the inherited backbone. -/
theorem restored_label_connection (e : E) (he : 0 < M.quotientCounts e) :
    ∃ u v, G.restoredPort D W B u = (G.collapsedRegionNetwork D W B entry exit r).tail e ∧
      G.restoredPort D W B v = (G.collapsedRegionNetwork D W B entry exit r).head e ∧
      G.weakReach (B.arcs + M.retainedCounts) u v := by
  let F := B.arcs + M.retainedCounts
  let collapse := G.collapseVirtualBackbone (J := J) D W B
  have hroot : G.restoredPort D W B B.root = .inl none := by
    simp [restoredPort, show B.root ∈ B.vertices from Or.inl rfl]
  have hvirtual (q : Qv ⊕ J) (hq : q ∈ (B₀)) : collapse q = .inl none := if_pos hq
  rcases e with e | ⟨v, b⟩
  · obtain ⟨C, hC, ha⟩ := M.retained_label_occurs e he
    have hcnt := M.retained_counts_ge hC
    have hE := C.2.edge e ha
    rcases e with a | ⟨j, b⟩
    · let u := G.quotientSource D W B a
      let v := G.quotientTarget D W B a
      refine ⟨u.1, v.1, G.restoredPort_inside D W B u, G.restoredPort_inside D W B v, ?_⟩
      exact G.circuit_reach hcnt (hE (G.regionEdge D P W B entry exit hW (.inl a)).start_mem)
        (hE (G.regionEdge D P W B entry exit hW (.inl a)).end_mem)
    · obtain ⟨z, hz, hzB⟩ := M.privateAttachment C hC j b ha
      have hz' : G.restoredPort D W B z = .inl none := by simp [restoredPort, hzB]
      cases b
      · refine ⟨(exit j).1, z, G.restoredPort_inside D W B (exit j), hz'.trans (hvirtual (.inr j) (Or.inr ⟨j, rfl⟩)).symm, ?_⟩
        exact G.circuit_reach hcnt (hE (G.regionEdge D P W B entry exit hW (.inr (j, false))).start_mem) hz
      · refine ⟨z, (entry j).1, hz'.trans (hvirtual (.inr j) (Or.inr ⟨j, rfl⟩)).symm,
          G.restoredPort_inside D W B (entry j), ?_⟩
        exact G.circuit_reach hcnt hz (hE (G.regionEdge D P W B entry exit hW (.inr (j, true))).end_mem)
  · have hr₀ := G.privateBackbone_root (J := J) D W B r hr
    cases b
    · exact ⟨B.root, B.root, hroot.trans (hvirtual _ hr₀).symm, hroot.trans (hvirtual _ v.2).symm, .refl⟩
    · exact ⟨B.root, B.root, hroot.trans (hvirtual _ v.2).symm, hroot.trans (hvirtual _ hr₀).symm, .refl⟩

theorem restored_quotient_spans (v : V) (hv : v ∈ W) :
    (G.collapsedRegionNetwork D W B entry exit r).weakReach M.quotientCounts
      (G.restoredPort D W B B.root) (G.restoredPort D W B v) := by
  let collapse := G.collapseVirtualBackbone (J := J) D W B
  have hm : ∀ u, (Y).weakReach M.quotientCounts (virt).root u →
      (G.collapsedRegionNetwork D W B entry exit r).weakReach M.quotientCounts (collapse (virt).root) (collapse u) := by
    intro u h
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨a, ha, he | he⟩ := he
      · exact ih.tail ⟨a, ha, Or.inl ⟨congrArg collapse he.1, congrArg collapse he.2⟩⟩
      · exact ih.tail ⟨a, ha, Or.inr ⟨congrArg collapse he.1, congrArg collapse he.2⟩⟩
  have hroot : G.restoredPort D W B B.root = collapse (virt).root := by
    unfold restoredPort collapse collapseVirtualBackbone
    rw [if_pos (show B.root ∈ B.vertices from Or.inl rfl)]
    exact (if_pos (G.privateBackbone_root D W B r hr)).symm
  rw [hroot, G.restoredPort_inside (J := J) D W B ⟨v, hv⟩]
  exact hm _ (M.connected _)

end
end ATSP.Network

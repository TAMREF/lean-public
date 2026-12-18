import DirectedSteiner.Counting.Graph

/-! A unit optimality certificate is verified by deleting each indicated set of arcs and testing reachability. The same lower bound holds for fractional cut capacities. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

variable {X T : Type} [Fintype X] {G : Layered X T} {O F : Finset (X × X)}

structure Certificate (G : Layered X T) (O : Finset (X × X)) where
  valid : G.Valid O
  spans : G.Spans O
  block : X × X → Finset (X × X)
  subset : ∀ e ∈ O, block e ⊆ G.arcs
  apart : ∀ e ∈ O, ∀ f ∈ O, e ≠ f → Disjoint (block e) (block f)
  test : ∀ e ∈ O, ∃ t, ¬ Reach G.root (G.arcs \ block e) (G.term t)

namespace Certificate
variable (C : Certificate G O)

include C in
theorem lower (hf : G.Valid F) (hs : G.Spans F) : O.card ≤ F.card := by
  have ex (e : X × X) (he : e ∈ O) : ∃ f ∈ F, f ∈ C.block e := by
    by_contra! hn
    obtain ⟨t,ht⟩ := C.test e he
    exact ht ((hs t).mono (fun f hf' => mem_sdiff.mpr ⟨G.valid_iff.mp hf hf',hn f hf'⟩))
  choose! pick hp hq using ex
  apply card_le_card_of_injOn pick
  · exact fun _ he => hp _ he
  · intro a ha b hb he
    by_contra hn
    exact disjoint_left.mp (C.apart a ha b hb hn) (hq _ ha) (he.symm ▸ hq _ hb)

include C in
theorem fractional (x : X × X → ℝ) (hx : ∀ e ∈ G.arcs, 0 ≤ x e)
    (hcut : ∀ S ⊆ G.arcs, ∀ t, ¬Reach G.root (G.arcs \ S) (G.term t) → 1 ≤ ∑ e ∈ S, x e) :
    (O.card : ℝ) ≤ ∑ e ∈ G.arcs, x e := by
  have h (e : X × X) (he : e ∈ O) : 1 ≤ ∑ f ∈ C.block e, x f := by
    obtain ⟨t,ht⟩ := C.test e he
    exact hcut _ (C.subset _ he) t ht
  have hb := sum_le_sum h
  have hd : Set.PairwiseDisjoint (↑O : Set (X × X)) C.block :=
    fun _ ha _ hb he => C.apart _ ha _ hb he
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_biUnion hd] at hb
  exact hb.trans (sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr C.subset)
    (fun e he _ => hx e he))

include C in
theorem tree : G.Tree O := by
  obtain ⟨R,hr,ht,hh⟩ := G.prune C.valid
  have he := eq_of_subset_of_card_le hr (C.lower ht.1 (fun t => (hh _).mpr (C.spans t)))
  exact he ▸ ht

end Certificate

def revised (O : Finset (X × X)) (Γ : ℕ) (F : Finset (X × X)) :=
  ∑ e ∈ F, if e ∈ O then Γ else 1

omit [Fintype X] in
theorem revised_old (O : Finset (X × X)) (Γ : ℕ) : revised O Γ O = Γ*O.card := by
  unfold revised
  rw [sum_congr rfl (g:=fun _ => Γ) (fun _ he => ite_eq_left he),sum_const,smul_eq_mul,mul_comm]

omit [Fintype X] in
theorem revised_mono (O : Finset (X × X)) (Γ : ℕ) {F D : Finset (X × X)} (hs : F ⊆ D) :
    revised O Γ F ≤ revised O Γ D := sum_le_sum_of_subset hs

omit [Fintype X] in
theorem revised_new {O F : Finset (X × X)} (Γ : ℕ) (hd : Disjoint O F) :
    revised O Γ F = F.card := by
  unfold revised
  rw [sum_congr rfl (g:=fun _ => 1)
    (fun _ he => ite_eq_right (disjoint_left.mp hd.symm he)),sum_const,smul_eq_mul,mul_one]

omit [Fintype X] in
theorem nondecrease {Γ : ℕ} (hg : 1 ≤ Γ) : F.card ≤ revised O Γ F := by
  apply le_trans _ (sum_le_sum (s:=F) (f:=fun _ => 1)
    (g:=fun e => if e ∈ O then Γ else 1) (fun _ _ => by split <;> omega))
  simp

theorem keep (C : Certificate G O) {Γ : ℕ} (hg : 1 ≤ Γ) (hf : G.Valid F) (hs : G.Spans F) :
    revised O Γ O ≤ Γ*revised O Γ F := by
  rw [revised_old]
  exact Nat.mul_le_mul_left _ ((C.lower hf hs).trans (nondecrease hg))

end DirectedSteiner.Reopt

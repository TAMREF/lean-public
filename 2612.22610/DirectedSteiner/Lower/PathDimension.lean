import DirectedSteiner.Lower.PathSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

omit [Fintype T] in
private theorem rank_cover {x : X} (h : Reach G.root G.arcs x) :
    ∀ i ≤ G.rank x, ∃ u, G.rank u = i := by
  induction h with
  | root =>
    intro i hi
    exact ⟨G.root,by have := G.start; omega⟩
  | @step x y _ he ih =>
    intro i hi
    have hy := G.up (G.mem_arcs.mp he)
    rcases hi.eq_or_lt with h|h
    · exact ⟨y,h.symm⟩
    · exact ih _ (by omega)

private theorem path_count {j n m : ℕ} (hj : 0 < j) (hn : j+1 ≤ n)
    (hm : m ≤ (j+1)*n^j) :
    n*n + (n*n + m*(1+(n+(n+n)))) ≤ n^(j+5) := by
  have hn' : 2 ≤ n := by omega
  have hs : n*n ≤ n^(j+1) := by
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp : m ≤ n^(j+1) := hm.trans ((Nat.mul_le_mul_right _ hn).trans_eq
    (pow_succ' n j).symm)
  have h₈ : 8*n ≤ n^4 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' 3)).trans_eq
    (pow_succ n 3).symm
  calc
    _ ≤ n^(j+1)+(n^(j+1)+n^(j+1)*(1+(n+(n+n)))) := by gcongr
    _ = n^(j+1)*(3+3*n) := by ring
    _ ≤ n^(j+1)*n^4 := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [← pow_add]

theorem path_dimension (ht : 0 < Fintype.card T) (hh : 0 < G.height) (hs : G.Spans G.arcs) :
    G.height + 1 ≤ Fintype.card X ∧
    Fintype.card (PathIndex X G.height) ≤ (Fintype.card X)^(G.height+5) := by
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp ht
  have sub : range (G.height+1) ⊆ univ.image G.rank := by
    intro i hi
    obtain ⟨x,hx⟩ := rank_cover (hs t) i (by rw [G.finish]; exact Nat.le_of_lt_succ (mem_range.mp hi))
    exact mem_image.mpr ⟨x,mem_univ _,hx⟩
  have hn : G.height+1 ≤ Fintype.card X := by
    simpa only [card_range,card_univ] using (card_le_card sub).trans card_image_le
  have : Nonempty X := ⟨G.root⟩
  have hm : Fintype.card (Prefixes X G.height) ≤ (G.height+1)*(Fintype.card X)^G.height := by
    rw [Fintype.card_coe]
    exact card_biUnion_le.trans (layers G.height)
  refine ⟨hn,?_⟩
  simp only [PathIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit]
  exact path_count hh hn hm

end DirectedSteiner.Lower.Flow

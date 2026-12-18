import DirectedSteiner.Fixed.Game
import DirectedSteiner.SAT.Work

/-! A single gap theorem applies to vector sums over any subfield.
Positions may have equal values or the lists may be empty. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

variable {K Z W : Type} [Field K] [Fintype K] {p d b w m L : ℕ} {V : Fin p → Type}
  [∀ i, Fintype (V i)] [Fintype W] [DecidableEq W] [Fintype Z]

namespace Code

variable (A : Code K (d*b) w m) (X : ∀ i, V i → Symbol K d b w)
    (E : K ↪ Vec Bit L) (R : Reader (Index K d L) Z W)

set_option synthInstance.maxSize 4096

def budget := (A.game X E R).scale * (p+1)

theorem xorgraph (hp : 0 < p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K) :
    let P := A.game X E R
    let G := P.unitGraph
    (∀ x, G.degree x ≤ 3) ∧ (∀ D, G.cost D = D.card) ∧ G.Spans G.arcs ∧
    0 < A.budget X E R ∧
    (∀ v : History V, (∑ i, X i (v i)) = 0 →
      ∃ D, G.Tree D ∧ G.Spans D ∧ D.card ≤ A.budget X E R) ∧
    (∀ D, G.Valid D → G.Spans D →
      (D.card:ℝ) < A.budget X E R * (2:ℝ)^w / (3*((p:ℝ)+1)) →
      (P.inspect (P.denormalize D)).Nonempty) ∧
    (∀ D v, v ∈ P.inspect (P.denormalize D) → (∑ i, X i (v i)) = 0) ∧
    (∀ D, (P.candidates (P.denormalize D)).card ≤ Fintype.card (Bundle m L Z)^p) := by
  let P := A.game X E R
  have H := A.laws X E R hp hl hq
  have ht := A.terminal_floor R hp hl
  refine ⟨Ports.degree _,Ports.unit_cost _,P.unit_feasible,
    Nat.mul_pos (Protocol.scale_pos H) (by omega),fun _ hv => Protocol.unit_complete H hv,
    fun D ok hs hc => Protocol.unit_detects H ht ok hs ?_,fun _ _ h => (Protocol.verified h).1,
    fun _ => P.candidates_card _⟩
  rw [budget,Nat.cast_mul,Nat.cast_add,Nat.cast_one,lt_div_iff₀ (by positivity)] at hc
  rw [error,← div_eq_mul_one_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ p+1 by positivity)
  linarith

theorem gap (hp : 0 < p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hg : 3*((p:ℝ)+1)*ρ < 2^w)
    {D} (ha : (A.game X E R).unitGraph.Approx ρ D) :
    ((A.game X E R).inspect ((A.game X E R).denormalize D)).Nonempty ↔
      ∃ v : History V, (∑ i, X i (v i)) = 0 := by
  apply Protocol.unit_gap (A.laws X E R hp hl hq) (A.terminal_floor R hp hl) hr _ ha
  rw [error,← div_eq_mul_one_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀
    (by positivity),one_mul]
  linarith

end Code

section Padding

omit [Fintype K]
variable {F : Type} [Field F] {s : ℕ}

def slot (hs : s ≤ b^d*w) : Fin s ↪ Exps d b × Fin w :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin]
    exact hs))

def pad (f : F →+* K) (hs : s ≤ b^d*w) : Vec F s →+ Symbol K d b w where
  toFun x v j := ∑ i : Fin s, if slot hs i = (v,j) then f (x i) else 0
  map_zero' := by ext; simp
  map_add' x y := by
    ext v j
    simp only [Pi.add_apply,map_add,ite_add_zero,sum_add_distrib]

theorem pad_inj (f : F →+* K) (hs : s ≤ b^d*w) : Function.Injective (pad f hs) := by
  have at_slot (x : Vec F s) (i : Fin s) :
      pad f hs x (slot hs i).1 (slot hs i).2 = f (x i) := by
    change (∑ j, if slot hs j = (slot hs i) then f (x j) else 0) = _
    simp
  intro x y h
  funext i
  apply f.injective
  rw [← at_slot x i,← at_slot y i,h]

theorem pad_sum (f : F →+* K) (hs : s ≤ b^d*w) (Y : Fin p → Vec F s) :
    (∑ i, pad f hs (Y i)) = 0 ↔ (∑ i, Y i) = 0 := by
  rw [← map_sum,← map_zero (pad f hs),(pad_inj f hs).eq_iff]

theorem fits {s p : ℕ} (hb : p^4 ≤ b^d) (hs : s ≤ p^4*w) : s ≤ b^d*w :=
  hs.trans (Nat.mul_le_mul_right _ hb)

end Padding
end DirectedSteiner.Fixed

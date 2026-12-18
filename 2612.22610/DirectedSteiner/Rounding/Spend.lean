import DirectedSteiner.Rounding.GKR

/-! Telescoping the expected cost by layer leaves precisely the discounted capacity objective. No expansion over the outcomes of all coins is necessary. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Allocation
variable {V : Type} [Fintype V] {G : Net V} {a : Allocation V} {j : ℕ}
open Gamble

def due (a : Allocation V) (G : Net V) (c : Cost V) (j : ℕ) (q : ℝ) (i : ℕ) :=
  ∑ w ∈ words V i, a.cap w * expected G.terminals q (a.draw G c (j-i) w)

theorem Rules.step_cost (h : a.Rules G j) (c : Cost V) (q : ℝ) {i : ℕ} (hi : i < j) :
    a.due G c j q i =
    (∑ w ∈ words V i, a.cap w * delta G c w) + a.due G c j q (i+1) := by
  rw [due,due,sum_layer,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  have he := in_words.mp hw
  rw [show j-i = j-(i+1)+1 by omega,draw,enter_cost,bundle_cost,mul_add,mul_sum]
  refine congrArg (fun x => a.cap w * delta G c w + x) ?_
  apply sum_congr rfl
  intro v _
  exact gate_cost (h.bounds (v::w) (by simp [he]; omega)).1
    (h.child w (he.trans_lt hi) v) _ _ _

theorem Rules.tail_cost (h : a.Rules G j) (c : Cost V) (q : ℝ) {i : ℕ} (hi : i+1 = j) :
    a.due G c j q j = q * a.layer G c i := by
  rw [due,layer,mul_sum,Nat.sub_self,← hi]
  apply sum_congr rfl
  intro w hw
  have he := (in_words.mp hw).trans hi
  rw [draw]
  by_cases ht : atEnd G.root w ∈ G.terminals
  · simp [expected,mean,Packet.stats,Packet.final,ht,delta]
    ring
  · have hz := h.labels w he.le _ ht
    rw [h.leaf w he,ite_eq_left rfl] at hz
    rw [hz,zero_mul,zero_mul,mul_zero]

theorem Rules.account (h : a.Rules G j) (c : Cost V) (q : ℝ) {i : ℕ} (hi : i < j) :
    expected G.terminals q (a.experiment G c j) =
    (∑ l ∈ range i, price j q l * a.layer G c l) + a.due G c j q (i+1) := by
  induction i with
  | zero =>
    have he := h.step_cost c q hi
    rw [sum_range_zero,zero_add]
    simpa [due,words,experiment,h.top,delta,fromEnd,atEnd] using he
  | succ i ih =>
    rw [ih (by omega),h.step_cost c q hi,sum_range_succ,price,ite_eq_right hi.ne,one_mul,add_assoc (G:=ℝ)]
    rfl

theorem Rules.cost (h : a.Rules G j) (hj : 0 < j) (c : Cost V) (q : ℝ) :
    expected G.terminals q (a.experiment G c j) = a.phi G c j q := by
  cases j with
  | zero => omega
  | succ i =>
    rw [h.account c q (Nat.lt_succ_self i),h.tail_cost c q rfl,phi,sum_range_succ,
      price,ite_eq_left rfl]

end Allocation

def budget (S : Shape) (q : ℝ) :=
  ∑ i ∈ range S.levels, Allocation.price S.levels q i * (2 * (S.arity i : ℝ))

theorem Copy.Constraints.phi {V : Type} [Fintype V] {G : Net V} {C : Copy V}
    {x : Vector V} {S : Shape} (h : C.Constraints G x S) (c : Cost V) {q : ℝ} (hq : 0 ≤ q) :
    C.toAllocation.phi G c S.levels q ≤ budget S q * c.value x G.arcs := by
  rw [budget,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (h.layer c (mem_range.mp hi))
  unfold Allocation.price
  split <;> first | assumption | exact zero_le_one

end DirectedSteiner.Rounding

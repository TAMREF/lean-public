import GroupSteiner.EntropyExchange.Basic

/-! A finite probability space with an explicit support. The only random choices in
the exchange proof will be two independent finite draws. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

structure Law (Ω : Type*) where
  support : Finset Ω
  weight : Ω → ℝ
  nonneg : ∀ x ∈ support, 0 ≤ weight x
  total : ∑ x ∈ support, weight x = 1

namespace Law
variable {Ω Λ ι : Type*} (P : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ x ∈ P.support, P.weight x * f x

theorem congr {f g : Ω → ℝ} (h : ∀ x ∈ P.support, f x = g x) :
    P.avg f = P.avg g :=
  sum_congr rfl fun x hx => congrArg (P.weight x * ·) (h x hx)

theorem mono {f g : Ω → ℝ} (h : ∀ x ∈ P.support, f x ≤ g x) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.nonneg x hx)

@[simp] theorem const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem le_of_le {f : Ω → ℝ} {a : ℝ} (h : ∀ x ∈ P.support, f x ≤ a) :
    P.avg f ≤ a := (P.mono h).trans_eq (P.const a)

theorem ge_of_ge {f : Ω → ℝ} {a : ℝ} (h : ∀ x ∈ P.support, a ≤ f x) :
    a ≤ P.avg f := (P.const a).symm.trans_le (P.mono h)

theorem avg_nonneg {f : Ω → ℝ} (h : ∀ x ∈ P.support, 0 ≤ f x) :
    0 ≤ P.avg f := P.ge_of_ge h

theorem support_nonempty : P.support.Nonempty := by
  by_contra! he
  have := P.total
  simp [he] at this

theorem exists_lt_of_avg_lt {f : Ω → ℝ} {a : ℝ} (h : P.avg f < a) :
    ∃ x ∈ P.support, f x < a := by
  by_contra! h'
  exact h.not_ge (P.ge_of_ge h')

theorem add (f g : Ω → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem mul_right (f : Ω → ℝ) (a : ℝ) :
    P.avg (fun x => f x * a) = P.avg f * a := by
  simp only [avg, sum_mul, mul_assoc]

theorem mul_left (a : ℝ) (f : Ω → ℝ) :
    P.avg (fun x => a * f x) = a * P.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

theorem div_right (f : Ω → ℝ) (a : ℝ) :
    P.avg (fun x => f x / a) = P.avg f / a := by
  simp only [div_eq_mul_inv, P.mul_right]

theorem sum_avg (s : Finset ι) (f : Ω → ι → ℝ) :
    P.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, P.avg (fun x => f x i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_comm (Q : Law Λ) (f : Ω → Λ → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

def prod (Q : Law Λ) : Law (Ω × Λ) where
  support := P.support ×ˢ Q.support
  weight := fun z => P.weight z.1 * Q.weight z.2
  nonneg z hz := mul_nonneg (P.nonneg _ (mem_product.mp hz).1)
    (Q.nonneg _ (mem_product.mp hz).2)
  total := by simp only [sum_product, ← mul_sum, Q.total, mul_one, P.total]

theorem avg_prod (Q : Law Λ) (f : Ω × Λ → ℝ) :
    (P.prod Q).avg f = P.avg (fun x => Q.avg (fun y => f (x,y))) := by
  simp only [avg, prod, sum_product, mul_sum, mul_assoc]

def prob (A : Ω → Prop) : ℝ := P.avg (fun x => if A x then 1 else 0)

theorem prob_nonneg (A : Ω → Prop) : 0 ≤ P.prob A := by
  apply P.avg_nonneg
  intro x _
  split <;> norm_num

theorem prob_le_one (A : Ω → Prop) : P.prob A ≤ 1 := by
  apply P.le_of_le
  intro x _
  split <;> norm_num

theorem prob_mono {A B : Ω → Prop} (h : ∀ x ∈ P.support, A x → B x) :
    P.prob A ≤ P.prob B := by
  apply P.mono
  intro x hx
  specialize h x hx
  split_ifs <;> norm_num
  tauto

theorem avg_ite (A : Ω → Prop) (a b : ℝ) :
    P.avg (fun x => if A x then a else b) = P.prob A * a + (1 - P.prob A) * b := by
  calc
    _ = P.avg (fun x => (if A x then 1 else 0) * (a - b) + b) := by
      apply P.congr
      intro x _
      split <;> ring
    _ = _ := by rw [P.add, P.const, P.mul_right, prob]; ring

end Law

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem pop_pos (ι : Type*) [Fintype ι] [Nonempty ι] : 0 < (Fintype.card ι : ℝ) :=
  by exact_mod_cast Fintype.card_pos

def rows (ι : Type*) [Fintype ι] [Nonempty ι] : Law ι where
  support := univ
  weight := fun _ => 1 / (Fintype.card ι : ℝ)
  nonneg _ _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self (pop_pos ι).ne']

theorem avg_rows (f : ι → ℝ) :
    (rows ι).avg f = (∑ i, f i) / Fintype.card ι := by
  simp only [Law.avg, rows, ← mul_sum, div_eq_inv_mul, mul_one]

theorem prob_rows (A : ι → Prop) :
    (rows ι).prob A = ((univ.filter A).card : ℝ) / Fintype.card ι := by
  rw [Law.prob, avg_rows, ← sum_filter]
  simp

end GroupSteiner

import GroupSteiner.RecursiveSearch.Local

/-! Direct induction in place of carrying probability mass down the call tree.
The Kraft sum bounds the sum of the exponential potentials of the children. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {P : Params} {s h x k : ℕ} {E G : Type*}

def exponent (P : Params) (k s x : ℕ) := (A+32+width P k)*s+x

def capacity (P : Params) (k s x : ℕ) := (s+1)*2^exponent P k s x

theorem capacity_pos (P : Params) (k s x : ℕ) : 0 < capacity P k s x := by
  unfold capacity
  positivity

theorem child_scale {l : ℕ} (hp : 0 < childParam x h l) :
    (2:ℝ) ^ childParam x h l = 2^(x+A*h) * kraft l := by
  rw [← childParam_pos hp,pow_add,kraft]
  field_simp

def cost (x h : ℕ) (w : Request E G → ℕ) (r : Request E G) :=
  if 0 < childParam x h r.len then w r else 0

theorem work_step {R : Finset (Request E G)} (hs : h ≤ s) (hp : P.p ≤ h)
    (hw : weight R ≤ 2^(32*h + width P k)) (w : Request E G → ℕ)
    (hc : ∀ r ∈ R, 0 < childParam x h r.len →
      w r ≤ capacity P k (s-h) (childParam x h r.len)) :
    1 + ∑ r ∈ R, cost x h w r ≤ capacity P k s x := by
  have hh := P.hp.trans hp
  let c := A+32+width P k
  let d := c*(s-h)+(x+A*h)
  have hd : d + (32*h+width P k) ≤ exponent P k s x := by
    have hm := Nat.mul_le_mul_left (width P k) (show 1 ≤ h by omega)
    have he : c*(s-h) + c*h = c*s := by rw [← mul_add, Nat.sub_add_cancel hs]
    unfold d exponent
    dsimp [c] at *
    linarith only [hm,he]
  have hb (r) (hr : r ∈ R) :
      (cost x h w r:ℝ) ≤ (s:ℝ)*2^d * kraft r.len := by
    unfold cost
    split
    · rename_i hpos
      calc
        _ ≤ ((s-h+1:ℕ):ℝ) * 2^(c*(s-h)+childParam x h r.len) := by
          exact_mod_cast hc r hr hpos
        _ ≤ (s:ℝ) * 2^(c*(s-h)+childParam x h r.len) := by
          gcongr
          omega
        _ = _ := by
          rw [pow_add,child_scale hpos,show d = c*(s-h)+(x+A*h) by rfl,pow_add]
          ring
    · rw [Nat.cast_zero]
      exact mul_nonneg (by positivity) (kraft_pos _).le
  have hm : ∑ r ∈ R, cost x h w r ≤ s*2^(exponent P k s x) := by
    have ha : (∑ r ∈ R, (cost x h w r:ℝ)) ≤ (s:ℝ)*2^exponent P k s x := by
      calc
        _ ≤ ∑ r ∈ R, (s:ℝ)*2^d * kraft r.len := sum_le_sum hb
        _ = (s:ℝ)*2^d * weight R := (mul_sum ..).symm
        _ ≤ (s:ℝ)*2^d * 2^(32*h + width P k) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
        _ = (s:ℝ)*2^(d+(32*h+width P k)) := by rw [pow_add _ d,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    exact_mod_cast ha
  rw [capacity,add_mul,one_mul,add_comm 1]
  exact Nat.add_le_add hm (Nat.one_le_pow _ _ (by decide))

def polyBase (P : Params) (k : ℕ) := 2^P.b * (k+1)
def searchDegree := (2*A+33)*1024

theorem capacity_root (P : Params) (k : ℕ) :
    capacity P k P.S (A*P.S) ≤ polyBase P k ^ searchDegree := by
  have hc : P.S+1 ≤ 2^P.S := Nat.lt_two_pow_self
  have he : P.S + exponent P k P.S (A*P.S) =
      P.b*searchDegree + width P k*P.b*1024 := by
    unfold exponent Params.S searchDegree
    ring
  have hw : width P k * P.b ≤ Nat.log 2 k := Nat.div_mul_le_self _ _
  have hk : 2^(width P k * P.b) ≤ k+1 := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans
    cases k with
    | zero => simp
    | succ k => exact (Nat.pow_log_le_self _ (by omega)).trans (by omega)
  calc
    _ ≤ 2^P.S * 2^exponent P k P.S (A*P.S) := Nat.mul_le_mul_right _ hc
    _ = (2^P.b)^searchDegree * (2^(width P k * P.b))^1024 := by
      rw [← pow_add,he,pow_add,pow_mul,pow_mul]
    _ ≤ _ := by
      rw [polyBase,mul_pow]
      have main (m n : ℕ) (h : m ≤ n) : (2^(width P k * P.b))^m ≤ (k+1)^n :=
        (Nat.pow_le_pow_left hk m).trans (Nat.pow_le_pow_right (Nat.succ_pos k) h)
      exact Nat.mul_le_mul_left _ (main 1024 searchDegree (by decide))

end GroupSteiner.Search

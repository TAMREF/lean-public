import GroupSteiner.CompressedTour.Drop
import GroupSteiner.CompressedTour.Circuit

/-! The ancestor of a slot at each height, and the cost of its two
endpoints. The offsets can change with height. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V : Type} {X : Space V} {C : Layout} {y : Line V} {r : V}

def base (C : Layout) (d l : ℕ) := l - l % C.span d

theorem base_zero {d l : ℕ} (h : l < C.span d) : base C d l = 0 := by
  rw [base,Nat.mod_eq_of_lt h,Nat.sub_self]

theorem base_add {d j : ℕ} (h : j ≤ d) (i l : ℕ) :
    base C j (i*C.span d+l) = i*C.span d + base C j l := by
  have hd : C.span j ∣ i*C.span d := dvd_mul_of_dvd_right (pow_dvd_pow C.P.q h) i
  rw [base,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,base]
  have := Nat.mod_le l (C.span j)
  omega

variable [Fintype V]

def endpointCost (X : Space V) (C : Layout) (y : Line V) (t d : ℕ) :=
  X.code C (y t).1 d

def levelCost (X : Space V) (C : Layout) (y : Line V) (t l d : ℕ) :=
  endpointCost X C y (t + base C d l) d +
  endpointCost X C y (t + (base C d l + C.span d)) d

def info (X : Space V) (C : Layout) (y : Line V) (d t l : ℕ) :=
  ∑ j ∈ range d, levelCost X C y t l j

theorem end_sum (H : Circuit X C r y) (hn : Fintype.card V ≤ C.n) (off : ℕ → ℕ) :
    ∑ d ∈ range C.D, ∑ i ∈ range C.M, endpointCost X C y (i+off d) d ≤
      C.M * (9*C.P.b) := by
  calc
    _ = ∑ d ∈ range C.D, ∑ i ∈ range C.M, endpointCost X C y i d := by
      apply sum_congr rfl
      intro d _
      exact rotate_sum (fun i => endpointCost X C y i d)
        (fun i => by simp only [endpointCost,H.periodic]) _
    _ ≤ _ := by
      rw [sum_comm]
      apply (sum_le_sum (s:=range C.M) (fun i _ => X.code_sum C (y i).1 hn)).trans
      simp

theorem info_sum (H : Circuit X C r y) (hn : Fintype.card V ≤ C.n) (l : ℕ) :
    ∑ i ∈ range C.M, info X C y C.D i l ≤ C.M * (18*C.P.b) := by
  unfold info levelCost
  rw [sum_comm]
  simp only [sum_add_distrib]
  apply (Nat.add_le_add (end_sum H hn (fun d => base C d l))
    (end_sum H hn (fun d => base C d l + C.span d))).trans
  exact le_of_eq (by ring)

def boundary (X : Space V) (C : Layout) (y : Line V) (d t i : ℕ) :=
  X.round C d (y (t+i*C.span d)).1

def pairCharge (X : Space V) (C : Layout) (y : Line V) (d t i : ℕ) :=
  4 * max (X.bits C d (boundary X C y d t i)) (X.bits C d (boundary X C y d t (i+1)))

theorem info_child (X : Space V) (C : Layout) (y : Line V) (d t i : ℕ) {l : ℕ}
    (hl : l < C.span d) :
    4*info X C y d (t+i*C.span d) l + pairCharge X C y d t i ≤
      4*info X C y (d+1) t (i*C.span d+l) := by
  have he : ∑ j ∈ range d, levelCost X C y t (i*C.span d+l) j =
      info X C y d (t+i*C.span d) l := by
    apply sum_congr rfl
    intro j hj
    rw [levelCost,base_add (mem_range.mp hj).le,levelCost]
    simp only [add_assoc]
  conv_rhs => unfold info
  rw [sum_range_succ,he,mul_add]
  apply Nat.add_le_add_left
  rw [pairCharge,levelCost,base_add le_rfl,base_zero hl,Nat.add_zero]
  simp only [endpointCost,Space.code,boundary,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

end GroupSteiner.Tour

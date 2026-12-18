import GroupSteiner.CompressedTour.Reports
import GroupSteiner.CompressedTour.Overhead

/-! Accounting for rounded endpoints separately from the walk inside
the interval. Only the start has to be exact for a leaf to report. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V : Type} {X : Space V} {C : Layout} {y : Line V} {u v r : V} {d t n i : ℕ}

structure Near (X : Space V) (C : Layout) (y : Line V) (d t : ℕ) (u v : V) : Prop where
  start : X.dist u (y t).1 ≤ C.R d
  stop : X.dist v (y (t+C.span d)).1 ≤ C.R d
  exactLeaf : d = 0 → u = (y t).1

def ceilingCost (X : Space V) (C : Layout) (y : Line V) (d t : ℕ) (u v : V) :=
  travel X y t (C.span d) + (X.dist u (y t).1 + X.dist v (y (t+C.span d)).1) + C.overhead d

theorem direct_cost (X : Space V) (C : Layout) (y : Line V) (d t : ℕ) (u v : V) :
    (C.up d (X.dist u v):ℝ) * C.unit d ≤ ceilingCost X C y d t u v := by
  apply (C.up_le d (X.nonneg _ _)).trans
  unfold ceilingCost
  have h := X.tri (y t).1 (y (t+C.span d)).1 v
  linarith only [X.tri u (y t).1 v,h,travel_dist X y t (C.span d),C.covers_unit d,
    X.symm (y (t+C.span d)).1 v]

theorem Near.cap (h : Near X C y d t u v) (hd : d ≤ C.D) (hs : Short X C y d t)
    (hp : (n:ℝ) * C.unit d ≤ ceilingCost X C y d t u v) : n ≤ C.cap := by
  apply C.cap_of_price
  apply hp.trans
  unfold ceilingCost
  unfold Short at hs
  linarith only [h.start,h.stop,hs,C.overhead_cap hd,C.R_pos d]

theorem root_near (H : Circuit X C r y) (t : ℕ) : Near X C y C.D t r r := by
  have hp : 0 < (C.M:ℝ) := by exact_mod_cast C.M_pos
  have he : (C.M:ℝ)/16 ≤ C.R C.D := by change (C.M:ℝ)/16 ≤ C.M; linarith
  exact ⟨(H.near t).trans he,(H.near _).trans he,fun e => (C.positive.ne' e).elim⟩

theorem root_short (H : Circuit X C r y) (t : ℕ) : Short X C y C.D t := by
  have he : travel X y t C.M = travel X y 0 C.M := by
    unfold travel
    simp only [zero_add]
    simpa only [add_comm t] using rotate_sum (jump X y) (jump_periodic H) t
  have hp : 0 < (C.M:ℝ) := by exact_mod_cast C.M_pos
  change travel X y t C.M ≤ 2*(C.M:ℝ)
  rw [he]
  linarith only [H.cost,hp]

variable [Fintype V]

theorem displaced (X : Space V) (C : Layout) (y : Line V) (d t i : ℕ) :
    X.dist (boundary X C y d t i) (y (t+i*C.span d)).1 ≤ C.rho d := by
  rw [X.symm]
  exact X.round_close C d _

theorem displaced_next (X : Space V) (C : Layout) (y : Line V) (d t i : ℕ) :
    X.dist (boundary X C y d t (i+1)) (y (t+i*C.span d+C.span d)).1 ≤ C.rho d := by
  simpa only [add_mul,one_mul,add_assoc] using displaced X C y d t (i+1)

theorem child_near (X : Space V) (C : Layout) (y : Line V) (d t i : ℕ) :
    Near X C y d (t+i*C.span d) (boundary X C y d t i) (boundary X C y d t (i+1)) :=
  ⟨(displaced ..).trans (C.rho_le d),(displaced_next ..).trans (C.rho_le d),
    fun he => by subst d; simp [boundary]⟩

theorem Near.admissible_label (h : Near X C y (d+1) t u v) (hs : Short X C y (d+1) t)
    (hi : i ≤ C.P.q) : boundary X C y d t i ∈ X.admissible C d u := by
  apply X.rounded_mem
  have he : i*C.span d ≤ C.span (d+1) := by rw [C.span_succ]; exact Nat.mul_le_mul_right _ hi
  have hp := (travel_dist X y t (i*C.span d)).trans ((travel_mono X y t he).trans hs)
  have hm := (X.round_close C d (y (t+i*C.span d)).1).trans (Space.rho_next C d)
  linarith only [h.start,hp,hm,X.tri u (y t).1 (y (t+i*C.span d)).1,
    X.tri u (y (t+i*C.span d)).1 (X.round C d (y (t+i*C.span d)).1)]

end GroupSteiner.Tour

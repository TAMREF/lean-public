import GroupSteiner.RecursiveSearch.Round

/-! Unrolling the actual adaptive letter stream. Code lengths are
evaluated on the post-exchange words. No independence across ticks
or lower bound on the population of a cell is assumed. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search.Frame

variable {ι E G V : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [DecidableEq G]
    {P : Params} {h x t : ℕ} {D : DAG V E} {F : E → Family G}
    (U : ℕ) (active : Finset G) (O : Oracle P x h F) (w : ι → Plan E)

def stream (t : ℕ) := (run U active O w t).label P U

theorem word_run (t : ℕ) :
    (run U active O w t).word = (histories (stream U active O w) t).words := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (tick (run U active O w t).word (stream U active O w t)).words = _
    rw [ih]
    rfl

theorem paid_run (t : ℕ) (i : ι) :
    (run U active O w t).paid i = tickCost (stream U active O w) t i := by
  induction t with
  | zero => simp [run,start,tickCost]
  | succ t ih =>
    change (run U active O w t).paid i +
      (tick (run U active O w t).word (stream U active O w t)).paid i = _
    rw [ih,word_run,tickCost,tickCost,sum_range_succ]
    rfl

theorem lengths_run (t : ℕ) (i : ι) :
    (run U active O w t).lengths i =
      ∑ j ∈ range t, codeLen (histories (stream U active O w) (j+1)).words i := by
  induction t with
  | zero => simp [run,start]
  | succ t ih =>
    change (run U active O w t).lengths i + codeLen
      (tick (run U active O w t).word (stream U active O w t)).words i = _
    rw [ih,word_run,sum_range_succ]
    rfl

theorem lengths_mean {M : ℕ}
    (hz : ∀ j < P.T, (values (stream U active O w j)).card ≤ M) :
    (rows ι).avg (fun i => ((run U active O w P.T).lengths i:ℝ)) ≤
      P.T * (1 + entropyCap M P.T) := by
  simp only [lengths_run,Nat.cast_sum]
  rw [Law.sum_avg]
  calc
    _ ≤ ∑ _j ∈ range P.T, (1 + entropyCap M P.T) := by
      apply sum_le_sum
      intro j hj
      exact (codeLen_mean _).trans (add_le_add_right
        (histories_entropy _ hz (j+1) (mem_range.mp hj)) _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

variable {U active O w}

omit [LinearOrder ι] in
theorem Sound.alphabet [Fintype E] {s : Frame ι E G t}
    (H : Sound D O active U w s) (bd : D.Bounds P h) (v : ∀ i, Valid P D (w i))
    (hu : 0 < U) (hx : x ≤ P.L) (hm : ∀ i, ¬ Hit P x U (s.prefixSet i)) :
    (values (s.label P U)).card ≤ P.letters h := by
  apply mark_bound bd
  intro i
  have hc := (H.legal i).clock_bound bd hu hx (hm i)
  have hr : 2 * P.Q + P.r ≤ P.T := by
    have := P.two_r_le_Q
    unfold Params.T
    omega
  exact ⟨(H.schedule i).wait_le (v i),(H.debt i).trans (hc.trans hr),hc.trans hr⟩

omit [LinearOrder ι] in
theorem Sound.score_bound {s : Frame ι E G t}
    (H : Sound D O active U w s) (hd : ∀ i, (s.track i).debt = 0) (i : ι) :
    score P U (s.track i).book ≤ U * (t + s.paid i + s.lengths i) := by
  have hf : fee (s.track i).book ≤ s.lengths i :=
    (Nat.le_add_right _ _).trans (H.reserve i)
  rw [score,mul_add U (t+s.paid i)]
  exact Nat.add_le_add (H.excluded.finish i (hd i)) (Nat.mul_le_mul_left _ hf)

omit [LinearOrder ι] [DecidableEq G] in
theorem scale_cost (P : Params) (hh : P.p ≤ h) (U : ℕ) {a d l : ℝ}
    (ha : a ≤ U * (P.T + d + l))
    (hd : d ≤ P.T * (entropyCap (P.letters h) P.T + lg (P.letters h)))
    (hl : l ≤ P.T * (1 + entropyCap (P.letters h) P.T)) :
    4*a ≤ A * (h:ℝ) * (P.Q * (U:ℝ)) := by
  have hc := P.charge_bound hh
  have hq : 0 < (P.Q:ℝ) := by exact_mod_cast P.Q_pos
  rw [div_mul_eq_mul_div,div_le_iff₀ hq] at hc
  have hu : 0 ≤ (U:ℝ) := by positivity
  linarith only [ha, mul_le_mul_of_nonneg_left hd hu, mul_le_mul_of_nonneg_left hl hu,
    mul_le_mul_of_nonneg_left hc hu]

theorem total_score
    (H : Sound D O active U w (run U active O w P.T))
    (hh : P.p ≤ h) (hd : ∀ i, ((run U active O w P.T).track i).debt = 0)
    (hz : ∀ j < P.T, (values (stream U active O w j)).card ≤ P.letters h) :
    4 * (∑ i, score P U ((run U active O w P.T).track i).book) ≤
      A*h * (P.Q*U) * Fintype.card ι := by
  let s := run U active O w P.T
  have ha : (rows ι).avg (fun i => (score P U (s.track i).book:ℝ)) ≤
      U * ((P.T:ℝ) + (rows ι).avg (fun i => (s.paid i:ℝ)) +
        (rows ι).avg (fun i => (s.lengths i:ℝ))) := by
    rw [← (rows ι).const (P.T:ℝ),← Law.add,← Law.add,← Law.mul_left]
    apply Law.mono
    intro i _
    exact_mod_cast H.score_bound hd i
  have hp : (rows ι).avg (fun i => (s.paid i:ℝ)) ≤
      P.T * (entropyCap (P.letters h) P.T + lg (P.letters h)) := by
    simpa only [s,paid_run] using tick_telescope _ hz
  have he := scale_cost P hh U ha hp (lengths_mean _ _ _ _ hz)
  rw [avg_rows,← mul_div_assoc, div_le_iff₀ (pop_pos ι)] at he
  exact_mod_cast he

end GroupSteiner.Search.Frame

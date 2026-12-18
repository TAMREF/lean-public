import GroupSteiner.RecursiveSearch.Work

/-! Finite scan complexity in the comparison model of Sections 5–7.
The units are DP edge pairs, generated words, tick rows and candidate
comparisons. They include unsuccessful scans. Bit sizes are bounded
separately. Graph generation and realization are outside this count. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {P : Params} {k s x h t : ℕ} {V E ι α : Type*}

def scale (P : Params) (k : ℕ) := 2^(32*P.S) * (k+1)

theorem scale_pos (P : Params) (k : ℕ) : 0 < scale P k := by unfold scale; positivity

def scaleDegree := 32768

theorem scale_pow (P : Params) (k : ℕ) : scale P k ≤ polyBase P k ^ scaleDegree := by
  rw [scale,polyBase,mul_pow,← pow_mul,show 32*P.S = P.b*scaleDegree by unfold Params.S scaleDegree; ring]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem exp_le_scale (P : Params) (k : ℕ) {d : ℕ} (hd : d ≤ 32*P.S) :
    2^d ≤ scale P k :=
  (Nat.pow_le_pow_right (by decide) hd).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem count_le_scale (P : Params) (k : ℕ) : k+1 ≤ scale P k :=
  Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

theorem passes_le_scale (P : Params) (k : ℕ) : passes P + 1 ≤ scale P k := by
  apply (show passes P + 1 ≤ 2^(passes P) from Nat.lt_two_pow_self).trans
  apply exp_le_scale
  unfold Params.S passes
  have := P.b_pos
  omega

theorem ticks_le_scale (P : Params) (k : ℕ) : P.T+1 ≤ scale P k := by
  apply (P.T_bound le_rfl).trans
  apply exp_le_scale
  have hp : P.p < 2^(2*P.p) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (show P.p ≤ 2*P.p by omega))
  rw [← P.b_pow] at hp
  unfold Params.S
  omega

theorem list_work [Fintype E] {D : DAG V E} (bd : D.Bounds P h)
    (hs : h < P.q) (k : ℕ) :
    (lists (options P E) P.r).card ≤ scale P k := by
  have hq := P.q_ge
  have hr : h * P.r ≤ P.q * (P.q+2) := Nat.mul_le_mul_right _ hs.le
  calc
    _ ≤ _ := lists_count _ _
    _ ≤ (2^(67*h))^P.r := Nat.pow_le_pow_left (options_bound bd) _
    _ = 2^(67*h*P.r) := (pow_mul ..).symm
    _ ≤ _ := exp_le_scale P k (by unfold Params.S Params.b; nlinarith)

/-- A scan includes the final unsuccessful pass, every block seed and
every pair of common choices in that pass. The added one in each factor
also charges a row or a pass when no candidate is successful. -/
def scanSlots (m t : ℕ) :=
  (m+1) * (t*m^2+1) * ((m+1)^4+1)

theorem scan_bound [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (ht : 0 < t) (W : ι → Word α t) :
    ((exchange ht W).steps+1) * ((tests ι t).length+1) *
      ((outcomes (Fintype.card ι)).length+1) ≤ scanSlots (Fintype.card ι) t :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (exchange_trace ht W).length_bound)
    (Nat.succ_le_succ (tests_bound ι t))) (Nat.succ_le_succ (outcomes_bound _))


theorem pow_inc {n m d : ℕ} (hn : 1 < n) (hm : m ≤ n^d) : m+1 ≤ n^(d+1) :=
  lt_of_le_of_lt hm (Nat.pow_lt_pow_right hn (Nat.lt_succ_self _))

theorem scan_poly {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (ht : t ≤ n) :
    scanSlots m t ≤ (n+1)^10 := by
  have h₀ : t*m^2 ≤ (n+1)^3 := by
    rw [show 3=1+2 by rfl,pow_add _ 1 2,pow_one]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have h₁ : t*m^2+1 ≤ (n+1)^4 := pow_inc (by omega) h₀
  have h₂ : (m+1)^4+1 ≤ (n+1)^5 := pow_inc (by omega) (Nat.pow_le_pow_left (by omega) 4)
  calc
    _ ≤ (n+1) * (n+1)^4 * (n+1)^5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h₁) h₂
    _ = _ := by ring

def nodeSlots (arcs m g l t k : ℕ) :=
  (k+1) * (arcs+1)^2 * (m+1) * (g+1) * (l+1) * (t+1) * scanSlots m t

def allowance (P : Params) (k : ℕ) := (scale P k + 1)^20

theorem node_poly {n m a g l : ℕ} (hn : 0 < n) (hm : m ≤ n) (ht : t ≤ n)
    (ha : a ≤ n) (hg : g+1 ≤ (n+1)^4) (hl : l ≤ n) (hk : k ≤ n) :
    nodeSlots a m g l t k ≤ (n+1)^20 := by
  calc
    _ ≤ (n+1) * (n+1)^2 * (n+1) * (n+1)^4 * (n+1) * (n+1) * (n+1)^10 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.succ_le_succ hk) (Nat.pow_le_pow_left (Nat.succ_le_succ ha) _))
        (Nat.succ_le_succ hm)) hg) (Nat.succ_le_succ hl)) (Nat.succ_le_succ ht))
        (scan_poly hn hm ht)
    _ = _ := by ring

def localSlots (P : Params) (k h : ℕ) (E : Type*) [Fintype E] (n : ℕ) : ℕ :=
  let m := if h < P.q then (lists (options P E) P.r).card else 0
  nodeSlots (Fintype.card E) m (guesses P n).card (passes P) P.T k

theorem local_poly [Fintype E] {D : DAG V E} (bd : D.Bounds P h)
    (hs : h ≤ P.S) {n : ℕ} (hk : n ≤ k) :
    localSlots P k h E n ≤ allowance P k := by
  have h₀ := scale_pos P k
  have h₁ := count_le_scale P k
  have h₂ := ticks_le_scale P k
  apply node_poly h₀ _ (by omega) _ _ _ (by omega)
  · split
    · exact list_work bd ‹_› _
    · omega
  · exact bd.arcs.trans (exp_le_scale _ _ (Nat.mul_le_mul_left 32 hs))
  · apply pow_inc (by omega)
    have hl : 2*P.L ≤ scale P k := by
      have := P.L_le_Q
      unfold Params.T at h₂
      omega
    have hj := Nat.log_le_self 2 n
    apply (guesses_count P n).trans
    apply (Nat.mul_le_mul (hl.trans (Nat.le_succ _))
      (show Nat.log 2 n + 1 ≤ scale P k+1 by omega)).trans
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · exact (Nat.le_succ _).trans (passes_le_scale P k)

theorem score_bits [Fintype ι] [Nonempty ι] {n : ℕ} (hm : Fintype.card ι ≤ n) (ht : t ≤ n)
    (W V U : ι → Word α t) :
    numerator V * denominator W U ≤ 2 ^ ((n+1)^3) := by
  apply (score_bit_bound W V U).trans
  apply Nat.pow_le_pow_right (by decide)
  have hc : Nat.clog 2 (Fintype.card ι) ≤ n :=
    Nat.clog_le_of_le_pow (hm.trans Nat.lt_two_pow_self.le)
  rw [show (n+1)^3 = (n+1)*(n+1)*(n+1) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

end GroupSteiner.Search

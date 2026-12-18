import GroupSteiner.EntropyExchange.Loop

/-! Appending letters and telescoping the potential (Section 6.1).
The letter bound is per tick. It places no restriction on how the next letter
is chosen from past history. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {t T M : ℕ}

def entropyCap (M T : ℕ) : ℝ := lg M + 10 * (1 + lg T)

theorem entropyCap_nonneg (M T : ℕ) : 0 ≤ entropyCap M T := by
  have hh (n : ℕ) : 0 ≤ lg n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · apply lg_nonneg
      exact_mod_cast hn
  unfold entropyCap
  linarith [hh M, hh T]

def tick (W : ι → Word α t) (Z : ι → α) : ExchangeResult ι α (t+1) :=
  exchange (Nat.succ_pos t) (fun i => appendLetter (W i) (Z i))

theorem tick_trace (W : ι → Word α t) (Z : ι → α) :
    ExchangeTrace (Nat.succ_pos t) (fun i => appendLetter (W i) (Z i)) (tick W Z) :=
  exchange_trace ..

theorem tick_entropy (W : ι → Word α t) (Z : ι → α) (ht : t < T)
    (hz : (values Z).card ≤ M) :
    entropy (tick W Z).words ≤ entropyCap M T := by
  let V := (tick W Z).words
  let A := fun i => appendLetter (W i) (Z i)
  have he : bucketOf (Nat.succ_pos t) A = Z := by funext i; simp [A,bucketOf]
  have hcopy : Copy (Nat.succ_pos t) A V := (tick_trace W Z).spec.2.1
  have hlast (i : ι) : lastLetter (Nat.succ_pos t) (V i) = Z i :=
    (hcopy.last i).trans (congrFun he i)
  have hpair : entropy (fun i => (Z i,V i)) = entropy V := by
    apply entropy_congr
    intro i j
    rw [Prod.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨by rw [← hlast i,← hlast j,h],h⟩⟩
  have hc : condEntropy V (bucketOf (Nat.succ_pos t) A) ≤ 10 * (1 + lg (t+1:ℕ)) :=
    (tick_trace W Z).entropy
  rw [he,condEntropy,hpair] at hc
  have ht' : ((t+1:ℕ):ℝ) ≤ T := by exact_mod_cast ht
  have hl := lg_mono (by positivity : 0 < ((t+1:ℕ):ℝ)) ht'
  change entropy V ≤ _
  unfold entropyCap
  linarith [entropy_card_le hz]

theorem tick_pay (W : ι → Word α t) (Z : ι → α) (hz : (values Z).card ≤ M) :
    potential (tick W Z).words + (rows ι).avg (fun i => ((tick W Z).paid i:ℝ)) ≤
      potential W + entropy W + lg M := by
  have h := (tick_trace W Z).spec.2.2.2.2
  rw [potential_append] at h
  linarith [entropy_pair_le W Z,entropy_card_le hz]

/-- The exact state after n ticks, with the charge at the most recent tick. -/
def histories (letters : ℕ → ι → α) : (n : ℕ) → ExchangeResult ι α n
  | 0 => ExchangeResult.idle (fun _ => Fin.elim0)
  | n+1 => tick (histories letters n).words (letters n)

def tickCost (letters : ℕ → ι → α) (n : ℕ) (i : ι) : ℕ :=
  ∑ j ∈ range n, (histories letters (j+1)).paid i

theorem histories_entropy (letters : ℕ → ι → α) (h : ∀ n < T, (values (letters n)).card ≤ M)
    (n : ℕ) (hn : n ≤ T) :
    entropy (histories letters n).words ≤ entropyCap M T := by
  cases n with
  | zero =>
    rw [histories,ExchangeResult.idle]
    simp only [entropy_const]
    exact entropyCap_nonneg M T
  | succ n => exact tick_entropy _ _ hn (h n hn)

theorem telescope_prefix (letters : ℕ → ι → α) (h : ∀ n < T, (values (letters n)).card ≤ M)
    (n : ℕ) (hn : n ≤ T) :
    potential (histories letters n).words + (rows ι).avg (fun i => (tickCost letters n i:ℝ)) ≤
      n * (entropyCap M T + lg M) := by
  induction n with
  | zero => simp [potential_nil,tickCost]
  | succ n ih =>
    have hh := histories_entropy letters h n (by omega)
    have hpay := tick_pay (histories letters n).words (letters n) (h n hn)
    have hcost (i : ι) : tickCost letters (n+1) i = tickCost letters n i +
        (tick (histories letters n).words (letters n)).paid i := by
      rw [tickCost,sum_range_succ]
      rfl
    have he : histories letters (n+1) = tick (histories letters n).words (letters n) := rfl
    simp only [he,hcost,Nat.cast_succ,Nat.cast_add,Law.add]
    linarith only [hpay,hh,ih (by omega)]

/-- The bound labelled eq:changes, with the costs of all exchanges within a tick. -/
theorem tick_telescope (letters : ℕ → ι → α) (h : ∀ n < T, (values (letters n)).card ≤ M) :
    (rows ι).avg (fun i => (tickCost letters T i:ℝ)) ≤ T * (entropyCap M T + lg M) :=
  (le_add_of_nonneg_left (potential_nonneg _)).trans (telescope_prefix letters h T le_rfl)

end GroupSteiner

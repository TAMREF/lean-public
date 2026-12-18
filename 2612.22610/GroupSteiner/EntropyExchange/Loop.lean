import GroupSteiner.EntropyExchange.Select

/-! The deterministic exchange loop. Fuel bounds follow from strict loss of a
distinct word. The trace records the cost actually paid on every record. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

variable {ι α : Type*} {t : ℕ} [Fintype ι] [LinearOrder ι]

abbrev TestIndex (ι : Type*) (t : ℕ) := ↥(layers t) × ι × ι

def tests (ι : Type*) [Fintype ι] [LinearOrder ι] (t : ℕ) : List (TestIndex ι t) :=
  (univ : Finset ↥(layers t)).sort (· ≤ ·) ×ˢ
    ((univ : Finset ι).sort (· ≤ ·) ×ˢ (univ : Finset ι).sort (· ≤ ·))

theorem mem_tests (k : TestIndex ι t) : k ∈ tests ι t := by
  obtain ⟨d,a,j⟩ := k
  simp [tests]

theorem tests_bound (ι : Type*) [Fintype ι] [LinearOrder ι] (t : ℕ) :
    (tests ι t).length ≤ t * Fintype.card ι ^ 2 := by
  simp only [tests, List.length_product, length_sort,card_univ,Fintype.card_coe,sq]
  exact Nat.mul_le_mul_right _ (card_layers t)

def atTest (ht : 0 < t) (W : ι → Word α t) (k : TestIndex ι t) : Block ι α t :=
  testBlock W ht k.1.val k.1.property k.2.1

def firstTest (ht : 0 < t) (W : ι → Word α t) : Option (TestIndex ι t) :=
  (tests ι t).find? (fun k => (atTest ht W k).check k.2.2)

theorem no_test {ht : 0 < t} {W : ι → Word α t} : firstTest ht W = none ↔ Stable ht W := by
  rw [firstTest,List.find?_eq_none]
  constructor
  · intro h d hd a j hf
    let k : TestIndex ι t := (⟨d,hd⟩,a,j)
    exact h k (mem_tests k) (((atTest ht W k).check_iff j).mpr hf)
  · intro h k _ hk
    exact h _ k.1.property k.2.1 k.2.2 (((atTest ht W k).check_iff k.2.2).mp hk)

variable [Nonempty ι]

def takeStep (ht : 0 < t) (W : ι → Word α t) (k : TestIndex ι t) : ι → Word α t :=
  let b := atTest ht W k
  b.choose (b.rate (b.Z k.2.2))

theorem step_spec {ht : 0 < t} {W : ι → Word α t} {k : TestIndex ι t}
    (h : firstTest ht W = some k) :
    Copy ht W (takeStep ht W k) ∧
    (values (takeStep ht W k)).card < (values W).card ∧
    potential (takeStep ht W k) + meanCost W (takeStep ht W k) < potential W := by
  let b := atTest ht W k
  let δ := b.rate (b.Z k.2.2)
  unfold firstTest at h
  have hfound := List.find?_some h
  have hf : b.Fires δ := (b.check_iff _).mp hfound
  have hg := b.rate_grid hf.pos
  change Copy b.ht b.W (b.choose δ) ∧ (values (b.choose δ)).card < (values b.W).card ∧
      potential (b.choose δ) + meanCost b.W (b.choose δ) < potential b.W
  refine ⟨?_,?_,hf.choose_pay hg⟩
  · obtain ⟨ω,_,he⟩ := b.choose_mem δ
    rw [he]
    exact hf.legal ω
  · obtain ⟨ω,_,he⟩ := b.choose_mem δ
    rw [he]
    exact hf.decreases ω

structure ExchangeResult (ι α : Type*) (t : ℕ) where
  words : ι → Word α t
  paid : ι → ℕ
  steps : ℕ

namespace ExchangeResult

def idle (W : ι → Word α t) : ExchangeResult ι α t := ⟨W,fun _ => 0,0⟩

def prepend (W V : ι → Word α t) (r : ExchangeResult ι α t) : ExchangeResult ι α t :=
  ⟨r.words,fun i => changeCost (W i) (V i) + r.paid i,r.steps+1⟩

end ExchangeResult

open ExchangeResult

/-- Each constructor corresponds to an actual test, with no oracle for the
next list. The entry on each record is a sum of suffix costs, not a bound
on the distance between the initial and final histories. -/
inductive ExchangeTrace (ht : 0 < t) :
    (ι → Word α t) → ExchangeResult ι α t → Prop
  | done {W} (stop : firstTest ht W = none) : ExchangeTrace ht W (idle W)
  | step {W k r} (fire : firstTest ht W = some k)
      (tail : ExchangeTrace ht (takeStep ht W k) r) :
      ExchangeTrace ht W (prepend W (takeStep ht W k) r)

def runExchange (ht : 0 < t) (W : ι → Word α t) : ℕ → ExchangeResult ι α t
  | 0 => idle W
  | n+1 =>
    match firstTest ht W with
    | none => idle W
    | some k =>
      let V := takeStep ht W k
      prepend W V (runExchange ht V n)

theorem run_trace (ht : 0 < t) (W : ι → Word α t) (n : ℕ) (hf : (values W).card ≤ n) :
    ExchangeTrace ht W (runExchange ht W n) := by
  induction n generalizing W with
  | zero =>
    have hp := card_pos.mpr ⟨_,in_values W (Classical.arbitrary ι)⟩
    omega
  | succ n ih =>
    rw [runExchange]
    cases he : firstTest ht W with
    | none => exact .done he
    | some k =>
      have hh := (step_spec he).2.1
      exact .step he (ih _ (by omega))

def exchange (ht : 0 < t) (W : ι → Word α t) : ExchangeResult ι α t :=
  runExchange ht W (Fintype.card ι)

theorem exchange_trace (ht : 0 < t) (W : ι → Word α t) :
    ExchangeTrace ht W (exchange ht W) := run_trace _ _ _ (values_card W)

variable {ht : 0 < t} {W : ι → Word α t} {r : ExchangeResult ι α t}

theorem ExchangeTrace.spec (h : ExchangeTrace ht W r) :
    Stable ht r.words ∧ Copy ht W r.words ∧
    (∀ i, changeCost (W i) (r.words i) ≤ r.paid i) ∧
    r.steps + (values r.words).card ≤ (values W).card ∧
    potential r.words + (rows ι).avg (fun i => (r.paid i:ℝ)) ≤ potential W := by
  induction h with
  | done hs =>
    refine ⟨no_test.mp hs,Copy.refl _ _,?_,?_,?_⟩ <;> simp [idle]
  | @step W k r fire tail ih =>
    obtain ⟨hc,hd,hpay⟩ := step_spec fire
    obtain ⟨hs,hco,hm,hn,hp⟩ := ih
    refine ⟨hs,hc.trans hco,?_,?_,?_⟩
    · intro i
      exact (cost_triangle (W i) (takeStep ht W k i) (r.words i)).trans
        (Nat.add_le_add_left (hm i) _)
    · simp only [prepend]
      omega
    · simp only [prepend,Nat.cast_add,Law.add]
      unfold meanCost at hpay
      linarith

theorem ExchangeTrace.entropy (h : ExchangeTrace ht W r) :
    condEntropy r.words (bucketOf ht W) ≤ 10 * (1 + lg t) := by
  have he : bucketOf ht W = bucketOf ht r.words := funext (fun i => (h.spec.2.1.last i).symm)
  rw [he]
  exact stable_bound h.spec.1

theorem ExchangeTrace.length_bound (h : ExchangeTrace ht W r) :
    r.steps ≤ Fintype.card ι := by
  have he := h.spec.2.2.2.1
  have hh := values_card W
  omega

end GroupSteiner

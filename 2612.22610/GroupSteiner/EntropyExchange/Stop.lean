import GroupSteiner.EntropyExchange.Block
import GroupSteiner.EntropyExchange.Tail

/-! The stopping criterion. It suffices to test the rate of each record's
last letter. The dyadic chain uses t, floor(t/2), ... until zero. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
namespace Block
variable {ι α : Type*} {t : ℕ} [Fintype ι] (b : Block ι α t)

def Stops : Prop := ∀ j : ι, ¬ b.Fires (b.rate (b.Z j))

variable {b}

/-- Counting version of the stopping condition; the endpoint r=1 is automatic. -/
theorem Stops.count (h : b.Stops) (i : ι) (hi : i ∈ fiber b.Y b.y) :
    (((fiber b.Y b.y).filter (fun j => b.rate (b.Z j) ≤ b.rate (b.Z i))).card:ℝ) ≤
      256 * (fiber b.Y b.y).card * b.rate (b.Z i) := by
  have hpos := b.rate_at (mem_fiber.mp hi)
  have hub := b.rate_le (b.Z i)
  have hle : b.beta (b.rate (b.Z i)) ≤ 256 * b.rate (b.Z i) := by
    by_cases hr : b.rate (b.Z i) < 1
    · exact le_of_not_ge (fun hf => h i ⟨hpos,hr,hf⟩)
    · exact (b.beta_le _).trans (by linarith)
  have ha : (fiber b.Y b.y).filter (fun j => b.rate (b.Z j) ≤ b.rate (b.Z i)) =
      b.selected (b.rate (b.Z i)) := by
    ext j
    simp only [mem_filter, mem_fiber,mem_selected,rare]
    exact ⟨fun h' => ⟨h'.1,b.rate_at h'.1,h'.2⟩, fun h' => ⟨h'.1,h'.2.2⟩⟩
  rw [ha]
  rw [beta,portion,div_le_iff₀ b.y_pos] at hle
  linarith

theorem Stops.tail (h : b.Stops) (v : ℝ) :
    (((fiber b.Y b.y).filter (fun i => v < lg (1 / b.rate (b.Z i)))).card:ℝ) /
        (fiber b.Y b.y).card ≤ min 1 (256 * (2:ℝ)^(-v)) :=
  finite_tail_prob _ (fun i => b.rate (b.Z i)) ⟨b.pivot,mem_fiber.mpr rfl⟩
    (fun _ hi => b.rate_at (mem_fiber.mp hi)) h.count v

theorem Stops.mean (h : b.Stops) :
    ∑ i ∈ fiber b.Y b.y, lg (1 / b.rate (b.Z i)) ≤
      (fiber b.Y b.y).card * (8 + lg (Real.exp 1)) :=
  finite_tail_mean _ (fun i => b.rate (b.Z i))
    (fun _ hi => b.rate_at (mem_fiber.mp hi)) h.count

end Block

namespace Block
variable {ι α : Type*} {t : ℕ} [Fintype ι] [Nonempty ι] (b : Block ι α t)

def withPivot (i : ι) : Block ι α t := { b with pivot := i }

def rowRate (i : ι) : ℝ := (b.withPivot i).rate (b.Z i)

omit [Nonempty ι] in
theorem rowRate_eq {i : ι} (hi : b.Y i = b.y) :
    b.rowRate i = b.rate (b.Z i) := by
  have hx : (b.withPivot i).x = b.x := b.xy hi
  have hy : (b.withPivot i).y = b.y := hi
  simp only [rowRate,rate,pool,part,hx,hy]
  rfl

theorem chain : entropy (fun i => (b.Y i,b.Z i)) - entropy (fun i => (b.X i,b.Z i)) =
    (rows ι).avg (fun i => lg (1/b.rowRate i)) := by
  rw [entropy, entropy, ← Law.sub]
  apply Law.congr
  intro i _
  let A := fiber (fun j => (b.Y j,b.Z j)) (b.Y i,b.Z i)
  let B := fiber (fun j => (b.X j,b.Z j)) (b.X i,b.Z i)
  have ha : 0 < (A.card:ℝ) := fiber_pos_at (fun j => (b.Y j,b.Z j)) i
  have hb : 0 < (B.card:ℝ) := fiber_pos_at (fun j => (b.X j,b.Z j)) i
  change -lg (A.card / (Fintype.card ι:ℝ)) - -lg (B.card / (Fintype.card ι:ℝ)) =
    lg (1 / (A.card / (B.card:ℝ)))
  rw [lg_div ha.ne' (pop_pos ι).ne',lg_div hb.ne' (pop_pos ι).ne',
    one_div, inv_div, lg_div hb.ne' ha.ne']
  ring

theorem increment (h : ∀ i, (b.withPivot i).Stops) :
    entropy (fun i => (b.Y i,b.Z i)) - entropy (fun i => (b.X i,b.Z i)) ≤ 10 := by
  rw [b.chain, avg_rows,div_le_iff₀ (pop_pos ι)]
  let f := fun i => lg (1/b.rowRate i)
  have hy (y) (hy : y ∈ values b.Y) :
      ∑ i ∈ fiber b.Y y, f i ≤ ∑ _i ∈ fiber b.Y y, (10:ℝ) := by
    obtain ⟨j,rfl⟩ := mem_values.mp hy
    have he : ∑ i ∈ fiber b.Y (b.Y j), f i =
        ∑ i ∈ fiber b.Y (b.Y j), lg (1/(b.withPivot j).rate (b.Z i)) := by
      apply sum_congr rfl
      intro i hi
      have hi' : (b.withPivot j).Y i = (b.withPivot j).y := mem_fiber.mp hi
      exact congrArg (fun r => lg (1/r)) ((b.withPivot j).rowRate_eq hi')
    rw [he,sum_const,nsmul_eq_mul]
    exact (h j).mean.trans (mul_le_mul_of_nonneg_left
      (by linarith [lg_e_lt_two]) (by positivity))
  have hu := sum_le_sum hy
  rw [sum_fibers, sum_fibers, sum_const, card_univ, nsmul_eq_mul,mul_comm] at hu
  exact hu

end Block

def layers (t : ℕ) : Finset ℕ :=
  if 0 < t then insert t (layers (t/2)) else ∅
termination_by t
decreasing_by omega

theorem layers_pos {t : ℕ} (ht : 0 < t) : layers t = insert t (layers (t/2)) := by
  rw [layers, ite_eq_left ht]

theorem layer_size {t d : ℕ} (hd : d ∈ layers t) : 0 < d ∧ d ≤ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [layers] at hd
    split at hd
    · rcases mem_insert.mp hd with rfl | hm
      · omega
      · have := ih (t/2) (by omega) hm
        omega
    · simp at hd

theorem card_layers (t : ℕ) : (layers t).card ≤ t := by
  apply (card_le_card (t:=Icc 1 t) (fun _ h => mem_Icc.mpr (layer_size h))).trans
  rw [Nat.card_Icc]
  omega

theorem dyadic_sum (H : ℕ → ℝ) {t : ℕ} (ht : 0 < t)
    (h : ∀ d ∈ layers t, H (d/2) - H d ≤ 10) :
    H 0 - H t ≤ 10 * (1 + lg t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [layers_pos ht] at h
    have hh := h t (mem_insert_self _ _)
    rcases Nat.eq_zero_or_pos (t/2) with he|hp
    · rw [he] at hh
      have hg : 0 ≤ lg t := lg_nonneg (by exact_mod_cast ht)
      linarith
    · have ht' := ih (t/2) (by omega) hp (fun d hd => h d (mem_insert_of_mem hd))
      have hp' : 0 < ((t/2 : ℕ):ℝ) := by exact_mod_cast hp
      have he := lg_mono (mul_pos (by norm_num : (0:ℝ)<2) hp')
        (show (2:ℝ) * ((t/2:ℕ):ℝ) ≤ (t:ℝ) by exact_mod_cast (by omega : 2 * (t/2) ≤ t))
      rw [lg_mul (by norm_num) hp'.ne',lg_two] at he
      linarith

variable {ι α : Type*} {t : ℕ} [Fintype ι]

def testBlock (W : ι → Word α t) (ht : 0 < t) (d : ℕ) (hd : d ∈ layers t) (a : ι) :
    Block ι α t := ⟨W,ht,d,(layer_size hd).1,(layer_size hd).2,a⟩

def Stable (ht : 0 < t) (W : ι → Word α t) : Prop :=
  ∀ d (hd : d ∈ layers t) (a : ι), (testBlock W ht d hd a).Stops

variable [Nonempty ι]

def bucketOf (ht : 0 < t) (W : ι → Word α t) : ι → α := fun i => lastLetter ht (W i)

theorem stable_bound {W : ι → Word α t} {ht : 0 < t} (h : Stable ht W) :
    condEntropy W (bucketOf ht W) ≤ 10 * (1 + lg t) := by
  let Z := bucketOf ht W
  let H := fun d => entropy (fun i => (prefixes W (t-d) i,Z i))
  have h0 : H 0 = entropy (fun i => (Z i,W i)) := by
    apply entropy_congr
    intro i j
    simp only [Nat.sub_zero, prefixes, Prod.mk.injEq, pref_full_iff, and_comm]
  have h1 : H t = entropy Z := by
    apply entropy_congr
    intro i j
    simp [prefixes]
  change entropy (fun i => (Z i,W i)) - entropy Z ≤ _
  rw [← h0, ← h1]
  refine dyadic_sum H ht ?_
  intro d hd
  let b := testBlock W ht d hd (Classical.arbitrary ι)
  exact b.increment (fun i => h d hd i)

end GroupSteiner

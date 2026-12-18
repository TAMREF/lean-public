import GroupSteiner.EntropyExchange.Move

/-! Each selected event pays for the entire suffix exchange. This proof counts
the integer prefix lengths explicitly, including the endpoints. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Block

variable {ι α : Type*} {t : ℕ} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    {b : Block ι α t} {δ : ℝ}

theorem Fires.potential (h : b.Fires δ) (hgrid : δ ∈ grid (Fintype.card ι)) :
    3 * b.d * b.p * b.beta δ < GroupSteiner.potential b.W -
      (coins ι).avg (fun ω => GroupSteiner.potential (b.after δ ω)) := by
  let g := fun j => entropy (prefixes b.W (j+1)) -
    (coins ι).avg (fun ω => entropy (prefixes (b.after δ ω) (j+1)))
  let r := t - b.d/2 - 1
  have hr : r ≤ t := by unfold r; omega
  have ht := b.ht
  have hd := b.hd
  have hdt := b.hdt
  have hlength : b.d ≤ 2 * (Ico r t).card := by
    rw [Nat.card_Ico]
    dsimp [r]
    omega
  have hpos : 0 < ((Ico r t).card : ℝ) := by exact_mod_cast (by omega : 0 < (Ico r t).card)
  have hβ : 0 < b.beta δ := by linarith [h.pos, h.trigger]
  have hp := b.p_pos
  have hsig : 6 * b.beta δ < binaryKL (b.beta δ) δ :=
    binaryKL_gt_six (b.beta_le δ) h.pos h.trigger
  have hl : 3 * b.d * b.p * b.beta δ <
      (Ico r t).card * (b.p * binaryKL (b.beta δ) δ) := by
    have hn : (b.d:ℝ) ≤ 2 * (Ico r t).card := by exact_mod_cast hlength
    calc
      _ ≤ 3 * (2 * (Ico r t).card) * b.p * b.beta δ := by gcongr
      _ = (Ico r t).card * (b.p * (6 * b.beta δ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsig hp) hpos
  have h0 : 0 ≤ ∑ j ∈ range r, g j := by
    apply sum_nonneg
    intro j _
    exact sub_nonneg.mpr (h.mean.map (pref (j+1))).entropy
  have hg : (Ico r t).card * (b.p * binaryKL (b.beta δ) δ) ≤
      ∑ j ∈ Ico r t, g j := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    have hle := (mem_Ico.mp hj).1
    exact h.prefix_gain hgrid (s:=j+1) (by unfold r at hle; omega)
  simp only [GroupSteiner.potential, Law.sum_avg, ← sum_sub_distrib]
  change 3 * _ * _ * _ < ∑ j ∈ range t, g j
  rw [← sum_range_add_sum_Ico g hr]
  exact (hl.trans_le hg).trans_le (le_add_of_nonneg_left h0)

theorem Fires.improves (h : b.Fires δ) (hgrid : δ ∈ grid (Fintype.card ι)) :
    (coins ι).avg (fun ω => GroupSteiner.potential (b.after δ ω) +
      meanCost b.W (b.after δ ω)) < GroupSteiner.potential b.W := by
  rw [Law.add]
  have hβ : 0 < b.beta δ := by linarith [h.pos,h.trigger]
  have hd : 0 < (b.d:ℝ) := by exact_mod_cast b.hd
  have hp := b.p_pos
  have hz : 0 < b.d * b.p * b.beta δ := by positivity
  linarith only [h.potential hgrid,h.cost,hz]

theorem Fires.exists_improving (h : b.Fires δ) (hgrid : δ ∈ grid (Fintype.card ι)) :
    ∃ ω ∈ (coins ι).support,
      GroupSteiner.potential (b.after δ ω) + meanCost b.W (b.after δ ω) <
      GroupSteiner.potential b.W :=
  Law.exists_lt_of_avg_lt _ (h.improves hgrid)

end GroupSteiner.Block

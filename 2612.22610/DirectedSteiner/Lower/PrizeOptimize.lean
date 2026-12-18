import DirectedSteiner.Lower.PrizeGradient
import DirectedSteiner.Lower.MixtureMW
import DirectedSteiner.Lower.SimplexRules

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {V : Type} [Fintype V] (M : Market V) (p : V → ℝ)

def solution (J : ℕ) :=
  MW.prob (arms M p) (trained (simplexGame M p) M.j J ())

def optimized (J : ℕ) := partialAlloc M p (solution M p J)

theorem optimize (hm : M.Limits) (hq : M.q = 1)
    {J : ℕ} (hJ : 0 < J) {z : Arm V → ℝ} (hz : simplex M p z) :
    PartialRules (optimized M p J) M.G M.j ∧
    (optimized M p J).Live M.G M.j ∧ normalized (optimized M p J) M.G p ∧
    (optimized M p J).phi M.G M.c M.j 1 ≤ objective M p z + M.P / J := by
  let E := simplexGame M p
  have hlabels : E.labels = {()} := rfl
  have stable : E.Stable := by
    intro w _ _ _ i hi
    exact loss_bound M p hm (MW.prob (arms M p) (w ())) i hi
  have hb (w) (_ : E.Good w) :
      (∑ i ∈ E.arms (), z i * E.loss w () i) ≤ objective M p z / M.norm := by
    rw [le_div_iff₀ hm.pos,mul_comm]
    exact (subgradient M p hm (MW.prob (arms M p) (w ())) z).1
  obtain ⟨hgood,hregret⟩ := mixture_bound hm.depth hJ E hlabels stable z hz.1 hz.2 hb
  have hn : (arms M p).Nonempty := by
    by_contra hempty
    have h := hz.2
    rw [not_nonempty_iff_eq_empty.mp hempty,sum_empty] at h
    exact zero_ne_one h
  have hw : MW.Positive (arms M p) (trained E M.j J ()) := hgood () (by simp [hlabels])
  have hy : simplex M p (solution M p J) :=
    ⟨fun i hi => div_nonneg (hw i hi).le (hw.total hn).le,hw.mass hn⟩
  obtain ⟨hr,hl,hnorm,hphi⟩ := simplex_rules M p hm hq hy
  refine ⟨hr,hl,hnorm,hphi.le.trans ?_⟩
  have hplayed : E.played (trained E M.j J) =
      ∑ i ∈ arms M p, solution M p J i * gradient M p (solution M p J) i := by
    rw [MW.Experts.played,hlabels,sum_singleton]
    rfl
  rw [hplayed] at hregret
  rw [← (subgradient M p hm (solution M p J) z).2]
  apply (mul_le_mul_of_nonneg_left hregret hm.pos.le).trans_eq
  rw [mul_add,mul_div_cancel₀ _ hm.pos.ne']
  have hj : (0:ℝ) < M.j := Nat.cast_pos.mpr hm.depth
  unfold Market.norm
  field_simp

end DirectedSteiner.Rounding.Prize

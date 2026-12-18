import DirectedSteiner.SAT.LogSize
import DirectedSteiner.Approximation

/-! The sufficient ratio for full coverage. An inspected assignment is
valid even on a failed approximation attempt. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


theorem full_ratio {h U b : ℕ} {e ρ : ℝ} (hb : 0 < b) (he : 0 < e)
    (hs : e ≤ 2/(2:ℝ)^U) (hp : 0 ≤ ρ) (hg : 3*((h:ℝ)+1)*ρ < 2^U) :
    ρ*b < 1*(b:ℝ)/(((h:ℝ)+1)*e) := by
  have hg' : 2*((h:ℝ)+1)*ρ < 2^U := by nlinarith
  rw [one_mul,lt_div_iff₀ (by positivity)]
  calc
    _ = b * (ρ*((h:ℝ)+1)*e) := by ring
    _ < b * 1 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ρ*((h:ℝ)+1))).trans_lt
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      linarith
    _ = _ := mul_one _

set_option synthInstance.maxSize 1024
namespace Design

variable {s U h : ℕ} (B : Design s U)
variable (F : Formula s) (h : ℕ) [NeZero h]

include B in
theorem loss_bound :
    0 < loss (degree s) (order s) U ∧
    loss (degree s) (order s) U ≤ 2/(2:ℝ)^U := by
  have hh := B.N.half
  rw [B.field] at hh
  have he := cost_rate (U:=U) (degree_pos s) (by unfold order; positivity) hh
  exact ⟨he.1,he.2.1.trans he.2.2⟩

theorem certified {X : Finset (B.Edges F h)}
    (he : (B.extract F h X).Nonempty) : F.Sat := by
  obtain ⟨a,ha⟩ := he
  exact ⟨a,B.correct F h X ha⟩

theorem gap (hs : 0 < s) {ρ : ℝ} (hp : 0 ≤ ρ) (hg : 3*((h:ℝ)+1)*ρ < 2^U)
    {X : Finset (B.Edges F h)} (hx : (B.reduction F h).unitGraph.Approx ρ X) :
    (B.extract F h X).Nonempty ↔ F.Sat := by
  refine ⟨B.certified F h,fun hf => ?_⟩
  obtain ⟨T,ht,hs',hc⟩ := B.complete F h hs hf
  have hv := hx.compare ht hs'
  rw [Protocol.unitGraph,Ports.unit_cost,Ports.unit_cost] at hv
  have hm := (B.laws F h hs)
  have : Nonempty (B.Sinks h) := Fintype.card_pos_iff.mp hm.terminals
  apply B.recover F h hs hx.1
  dsimp only [price]
  rw [Layered.full _ hx.2.1]
  apply (hv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp)).trans_lt
  exact full_ratio (Protocol.budget_pos hm) B.loss_bound.1 B.loss_bound.2 hp hg

end Design
end DirectedSteiner.SAT

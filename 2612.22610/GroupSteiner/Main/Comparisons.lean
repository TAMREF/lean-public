import GroupSteiner.Main.Size

/-! Reduction of the geometric tests to integer products. The scaled
metric need never be represented by a real-valued oracle. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Tour

variable {V E G : Type} [Fintype V] [Fintype E]

namespace Network
variable (N : Network V E G) (j : ℕ)

def working := N.metric.scaled (factor N.layout (N.budget j)) (factor_pos _ (N.budget_real j))

theorem distance_test (u v : N.Vertex) (a m : ℕ) (hm : 0 < m) :
    (N.working j).dist u v ≤ (a:ℝ)/m ↔
      N.layout.M * (N.entry u.val v.val).1 * m ≤ 32*N.budget j*a := by
  change (N.layout.M:ℝ) / (32*N.budget j) * (N.entry u.val v.val).1 ≤ (a:ℝ)/m ↔ _
  have hp := N.budget_real j
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (a:ℝ)]
  norm_cast

theorem arc_test (a b : Point N.Vertex) (d : ℕ) :
    Pays (N.working j) N.layout d a b ↔
      N.layout.M * (N.entry a.label.val b.label.val).1 * N.layout.D^2 +
        a.spent*N.layout.span d*(32*N.budget j) ≤ b.spent*N.layout.span d*(32*N.budget j) := by
  let C := N.layout
  let p := (N.entry a.label.val b.label.val).1
  change (C.M:ℝ)/(32*N.budget j) * p + a.spent*((C.span d:ℝ)/(C.D:ℝ)^2) ≤
    b.spent*((C.span d:ℝ)/(C.D:ℝ)^2) ↔ _
  have h₀ : 0 < (C.D:ℝ) := C.D_pos
  have h₁ := N.budget_real j
  rw [← mul_le_mul_iff_of_pos_right (show (0:ℝ) < (C.D:ℝ)^2 * (32*N.budget j) by positivity)]
  have he : ((C.M:ℝ)/(32*N.budget j) * p + a.spent*((C.span d:ℝ)/(C.D:ℝ)^2)) *
      ((C.D:ℝ)^2 * (32*N.budget j)) =
      C.M * (p:ℝ) * (C.D:ℝ)^2 + a.spent * (C.span d:ℝ) * (32*N.budget j) := by
    field_simp
  have he' : b.spent*((C.span d:ℝ)/(C.D:ℝ)^2) * ((C.D:ℝ)^2 * (32*N.budget j)) =
      b.spent * (C.span d:ℝ)*(32*N.budget j) := by field_simp
  rw [he,he']
  norm_cast

end Network
end GroupSteiner

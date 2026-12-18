import DirectedSteiner.Lower.MomentSystem

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] (G : Layered X T) (d : ℕ)
set_option maxHeartbeats 13000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

omit [Fintype X] in
private theorem positive_add (y z : Moments X T) (A : Finset (Var X T)) :
    positive (y+z) A = positive y A + positive z A := by
  funext v
  cases v <;> rfl

omit [Fintype X] in
private theorem positive_smul (c : ℝ) (y : Moments X T) (A : Finset (Var X T)) :
    positive (c • y) A = c • positive y A := by
  funext v
  cases v <;> rfl

omit [Fintype X] in
private theorem literal_add (y z : Moments X T) (A B : Finset (Var X T)) :
    literal (y+z) A B = literal y A B + literal z A B := by
  funext v
  simp only [literal,positive_add,Pi.add_apply,mul_add,sum_add_distrib]

omit [Fintype X] in
private theorem literal_smul (c : ℝ) (y : Moments X T) (A B : Finset (Var X T)) :
    literal (c • y) A B = c • literal y A B := by
  funext v
  simp only [literal,positive_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro C _
  ring

theorem affine_linear : ∃ L : (Option (Var X T) → ℝ) →ₗ[ℝ] Row X T → ℝ,
    ∀ h, L h = affine G h := by
  refine ⟨{toFun := affine G, map_add' := ?_, map_smul' := ?_},fun _ => rfl⟩
  · intro y z
    funext r
    rcases r with _|⟨b,v⟩|⟨t,e⟩|x|⟨b,t,x⟩ <;>
      simp only [Pi.add_apply,affine,sum_add_distrib] <;>
      (try split_ifs) <;> ring
  · intro c y
    funext r
    rcases r with _|⟨b,v⟩|⟨t,e⟩|x|⟨b,t,x⟩ <;>
      simp only [Pi.smul_apply,affine,smul_eq_mul,RingHom.id_apply,← mul_sum] <;>
      (try split_ifs) <;> ring

theorem sa_linear : ∃ L : Moments X T →ₗ[ℝ] SAIndex X T d → ℝ,
    ∀ y, L y = sherali G d y := by
  obtain ⟨L,hL⟩ := affine_linear G
  refine ⟨{toFun := sherali G d, map_add' := ?_, map_smul' := ?_},fun _ => rfl⟩
  · intro y z
    funext i
    simp only [sherali,Pi.add_apply,← hL,literal_add,map_add]
    split <;> simp
  · intro c y
    funext i
    simp only [sherali,Pi.smul_apply,RingHom.id_apply,← hL,literal_smul,map_smul]
    split <;> simp

theorem sos_linear : ∃ L : Moments X T →ₗ[ℝ] Mat (SOSIndex X T d),
    ∀ y, L y = lasserre G d y := by
  obtain ⟨L,hL⟩ := affine_linear G
  let _ : DecidableEq (Bool × Var X T ⊕ T × X × X ⊕ X ⊕ Bool × T × X) :=
    fun _ _ => Classical.propDecidable _
  refine ⟨{toFun := lasserre G d, map_add' := ?_, map_smul' := ?_},fun _ => rfl⟩
  · intro y z
    unfold lasserre
    rw [← blockDiagonal_add]
    apply congrArg blockDiagonal
    funext r
    ext A B
    simp only [Pi.add_apply,localizer,of_apply,Matrix.add_apply,← hL,positive_add,map_add]
  · intro c y
    unfold lasserre
    rw [← blockDiagonal_smul]
    apply congrArg blockDiagonal
    funext r
    ext A B
    simp only [Pi.smul_apply,RingHom.id_apply,localizer,of_apply,Matrix.smul_apply,← hL,
      positive_smul,map_smul]

end DirectedSteiner.Lower.Flow

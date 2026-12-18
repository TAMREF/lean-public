import DirectedSteiner.SAT.Gap
import DirectedSteiner.SAT.Asymptotic

/-! Theorem 10.3. Build an instance for every allowed choice of h and U.
The single overhead function has the uniform bound sharp_overhead and
the asymptotic estimate subpolynomial. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace DirectedSteiner.SAT

set_option synthInstance.maxSize 8192

variable {s U : ℕ}

def Guarantee (B : Design s U) (F : Formula s) (h : ℕ) [NeZero h] : Prop :=
  let P := B.reduction F h
  let G := P.unitGraph
  (∀ x, G.degree x ≤ 3) ∧ (∀ X, G.cost X = X.card) ∧ G.Spans G.arcs ∧
  0 < P.budget ∧ P.budget = P.scale * (h+1) ∧
  (lg (Fintype.card (B.Sinks h)) ≤ h*U*(overhead s:ℝ) ∧
    max (lg (Fintype.card (B.Nodes₁ F h))) (lg (B.work F h)) ≤
      1206*(s/h:ℝ) + h*U*(overhead s:ℝ)) ∧
  (F.Sat → ∃ X, G.Tree X ∧ G.Spans X ∧ X.card ≤ P.budget) ∧
  (∀ X, G.Valid X → (X.card:ℝ) < B.price F h X → (B.extract F h X).Nonempty) ∧
  (∀ X a, a ∈ B.extract F h X → F.Satisfies a) ∧
  (∀ X, (P.candidates (P.denormalize X)).card ≤ Fintype.card (B.Nodes₁ F h)) ∧
  (¬ F.Sat → ∀ X, G.Valid X → B.price F h X ≤ X.card)

theorem guarantee (B : Design s U) (F : Formula s) (h : ℕ) [NeZero h] (hh : h ≤ s) :
    Guarantee B F h := by
  have hs := (NeZero.pos h).trans_le hh
  exact ⟨Ports.degree _,Ports.unit_cost _,(B.reduction F h).unit_feasible,
    Protocol.budget_pos (B.laws F h hs),rfl,B.satbounds F h hh,B.complete F h hs,
    fun _ => B.recover F h hs,fun X _ => B.correct F h X,B.inspections F h,
    fun hf _ => B.sound F h hs hf⟩

theorem satred (F : Formula s) (h : ℕ) [NeZero h] (hh : h ≤ s)
    (hu : 0 < U) (hw : 2*(degree s*U) ≤ order s) :
    Guarantee (design ((NeZero.pos h).trans_le hh) hu hw) F h ∧
    (overhead s:ℝ) ≤ two (20480 * shape (bits s)) :=
  ⟨guarantee _ F h hh,sharp_overhead ((NeZero.pos h).trans_le hh)⟩

theorem degree_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop, (degree s:ℝ) ≤ (s:ℝ)^a := by
  filter_upwards [subpolynomial ha,eventually_gt_atTop (0:ℕ)] with s h hs
  exact (Nat.cast_le.mpr ((degree_width hs).trans
    (Nat.le_self_pow (by decide : 10 ≠ 0) _))).trans h

theorem available : ∀ᶠ s : ℕ in atTop, 2*(degree s*1) ≤ order s := by
  filter_upwards [degree_small (by norm_num : (0:ℝ) < 1)] with s hs
  rw [Real.rpow_one] at hs
  have hd : degree s ≤ s := by exact_mod_cast hs
  have he := order_lower s
  omega

end DirectedSteiner.SAT

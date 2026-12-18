import DirectedSteiner.Reopt.Threshold
import DirectedSteiner.SAT.Gap

/-! Section 14. Apply the certified transformation to the SAT game.
Every unqueried output uses the original address and side. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Design
open Reopt Reopt.Exact

variable {s U : ℕ} (B : Design s U) (F : Formula s) (h : ℕ) [NeZero h]

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 2500000

private theorem unqueried_copies {I J T : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype T] [DecidableEq T]
    (m : Encoding.Matching (Fintype.card J) T) (x : J → Bit) :
    Set.BijOn (Copies.applyAll (fun _ : I => Encoding.unqueried (D:=T)))
      (Fintype.piFinset (fun _ : I => m.entries x)) Set.univ := by
  have he : ((m.entries x).image Encoding.unqueried).card = Fintype.card (Encoding.Symbol T) :=
    (card_image_of_injOn (m.table x).2.1.injOn).trans (m.entry_size x)
  apply Copies.bijection
  · simp only [Fintype.card_piFinset,m.entry_size,prod_const,card_univ,Fintype.card_fun]
  · rw [Copies.image_all]
    simp only [Fintype.card_piFinset,he,prod_const,card_univ,Fintype.card_fun]

private theorem common_laws (hs : 0 < s) :
    (B.reduction F h).Laws (1 / (2:ℝ)^U) (1 / (2:ℝ)^U) := by
  have H := B.laws F h hs
  have hh := B.N.half
  rw [B.field] at hh
  have hq : 0 < order s := by unfold order; positivity
  have hu : honestRate (degree s) (order s) U ≤ 1 / (2:ℝ)^U := by
    have he := (cost_rate (U:=U) (degree_pos s) hq hh).2.2
    rw [div_eq_mul_one_div (2:ℝ)] at he
    exact le_of_mul_le_mul_left he (by norm_num)
  have hf := (rate_compare (degree_pos s) hq).trans hu
  refine ⟨H.stages,H.branching,by positivity,by positivity,H.size,H.truthful,H.local_flag,?_,?_⟩
  · exact fun v hv => (H.unflagged v hv).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  · exact fun v c i => (H.flagged v c i).trans (mul_le_mul_of_nonneg_right hf (by positivity))

theorem reoptimization (hs : 0 < s) {Γₘ : ℕ} (hm : 2 ≤ Γₘ)
    (hd : 6*h*Γₘ ≤ 2^U) :
    ∃ R : Reader (B.reduction F h),
      (∀ i z j, R.read i z j = Encoding.unqueried (z j)) ∧
      let G := (Reopt.Exact.laws R).instanceAt Γₘ
      ∀ Γ : ℕ, 2 ≤ Γ → Γ ≤ Γₘ →
        (F.Sat → G.Value Γ G.tree.card) ∧
        (¬F.Sat → G.Value Γ (Γ * G.tree.card)) ∧
        (∀ D, G.Solution D → revised G.tree Γ D < Γ * G.tree.card →
          ∃ v ∈ (B.reduction F h).inspect (ordinaryArcs ((layout R).plan.collapse
            ((layout R).plan.multiplier Γₘ) D)), F.Satisfies (F.recover v)) := by
  let R : Reader (B.reduction F h) :=
    ⟨fun _ z j => Encoding.unqueried (z j),
      fun i a => unqueried_copies B.m (word B.E ((B.family F h).localPoly i a))⟩
  have hd' : 6 * (1 / (2:ℝ)^U) * h * Γₘ ≤ 1 := by
    rw [← div_eq_mul_one_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hd
  have equiv : F.Sat ↔ ∃ v, (B.reduction F h).witness v :=
    (F.sat_iff h).trans (exists_congr fun v => (B.identity F h v).symm)
  refine ⟨R,fun _ _ _ => rfl,fun Γ hg hΓ => ?_⟩
  obtain ⟨yes,inspect,no⟩ :=
    (exactthreshold R (B.common_laws F h hs) hm hd').2.2 Γ hg hΓ
  refine ⟨fun hf => yes (equiv.mp hf),fun hf => no (mt equiv.mpr hf),?_⟩
  intro D hs' hc
  obtain ⟨v,hv⟩ := inspect D hs' hc
  exact ⟨v,hv,F.verified ((B.identity F h v).mp (Protocol.verified hv).1)⟩

end DirectedSteiner.SAT.Design

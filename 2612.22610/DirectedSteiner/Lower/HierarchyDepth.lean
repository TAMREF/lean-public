import DirectedSteiner.Lower.DepthBound
import DirectedSteiner.Lower.LevelSize
import DirectedSteiner.Lower.FlowLift

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower.Flow

set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

private theorem level_log {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ n →
      c * lg (2*(t:ℝ)) ≤ (n:ℝ)^a := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_atTop ha).bound
    (by positivity : 0 < Real.log 2 / (2*c))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop (2:ℕ)]
    with n hbound hn t ht ht'
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have htn : 2*(t:ℝ) ≤ (n:ℝ)*(n:ℝ) :=
    mul_le_mul hn' (Nat.cast_le.mpr ht') (by positivity) hn₀.le
  have hle : lg (2*(t:ℝ)) ≤ lg n + lg n :=
    (log_mono (by positivity) htn).trans_eq (Real.logb_mul hn₀.ne' hn₀.ne')
  change ‖Real.log (n:ℝ)‖ ≤ _ * ‖(n:ℝ)^a‖ at hbound
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ n)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^a)] at hbound
  apply (mul_le_mul_of_nonneg_left hle hc.le).trans
  rw [lg,Real.logb]
  field_simp at hbound ⊢
  linarith only [hbound]

private theorem depth_ineq {n H d : ℕ} {c : ℝ} (hn : 2 ≤ n) (hH : 40 ≤ c*H)
    (h : (n:ℝ)^(c*H) ≤ ↑(n^(20*(d+1)):ℕ)) :
    c/40*H ≤ (d:ℝ) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_pow,← Real.rpow_natCast] at h
  have hle := (Real.rpow_le_rpow_left_iff hn').mp h
  push_cast at hle
  linarith only [hle,hH]

theorem hierarchy_rounds :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ᶠ H : ℕ in atTop, ∀ K : ℝ, 0 < K →
      ∀ n₀ : ℕ, ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T)
        (G : Layered X T) (M : ℕ),
        letI : Fintype X := fx
        letI : Fintype T := ft
        let n := Fintype.card X
        n₀ ≤ n ∧ 2 ≤ n ∧ 0 < Fintype.card T ∧ G.height = H ∧ G.Spans G.arcs ∧
        1 ≤ M ∧ M ≤ n^B ∧
        ∀ d : ℕ, ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ K*H*lg (2*(Fintype.card T:ℝ)) →
          (gap G (SA G d) M ρ ∨ gap G (SOS G d) M ρ) → c*H ≤ (d:ℝ) := by
  obtain ⟨A,c,_,hc,B,hex⟩ := layers_rapid
  have htop : Tendsto (fun H : ℕ => c*H) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  refine ⟨c/40,by positivity,B,?_⟩
  filter_upwards [hex,htop.eventually (eventually_ge_atTop 40),eventually_gt_atTop (0:ℕ)]
    with H hgraph hH hpos
  intro K hK n₀
  let g := two (A * (lg (lg (4*(H:ℝ))))^2)
  have hg : 0 < g := two_pos _
  obtain ⟨N,hN⟩ := eventually_atTop.mp <| level_log
    (by positivity : 0 < c/((H:ℝ)*g)) (by positivity : 0 < K*H)
  obtain ⟨X,T,fx,ft,G,M,hsize,hn,ht,hh,hs,hm,hM,hard⟩ := hgraph (max n₀ N)
  let _ := fx
  let _ := ft
  have ht' : Fintype.card T ≤ Fintype.card X := Fintype.card_le_of_injective _ G.term.injective
  refine ⟨X,T,fx,ft,G,M,(le_max_left ..).trans hsize,hn,ht,hh,hs,hm,hM,?_⟩
  intro d ρ hρ hρ' hlift
  have hr := hard ρ hρ (hρ'.trans (hN _ ((le_max_right ..).trans hsize) _ ht ht'))
  obtain ⟨hsa,hsos⟩ := level_size G hn d
  apply depth_ineq hn hH
  rcases hlift with h|h
  · obtain ⟨E,a,m,hf⟩ := sa_formulation h
    let _ := a
    let _ := m
    exact (hr (SAIndex X T d) E (Or.inr hf)).trans (Nat.cast_le.mpr hsa)
  · obtain ⟨E,a,m,hf⟩ := sos_formulation h
    let _ := a
    let _ := m
    exact (hr (SOSIndex X T d) E (Or.inl hf)).trans (Nat.cast_le.mpr hsos)

end DirectedSteiner.Lower.Flow

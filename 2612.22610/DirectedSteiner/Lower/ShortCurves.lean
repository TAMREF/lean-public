import DirectedSteiner.Lower.CurveGap
import DirectedSteiner.Lower.ShortSize
import DirectedSteiner.Lower.ShortGap
import DirectedSteiner.Lower.ShortModel

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short
open Filter
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem bound_ratio {n s : ℕ} {X γ : ℝ}
    (hn : 0 < n) (hs : 700 ≤ s) (he : X ≤ s) (hl : lg n ≤ 700*X) (hγ : 0 ≤ γ) :
    (lg n)^γ + lg (lg n) ≤ 2*((700*X)^γ + lg s) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs' : 700 ≤ (s:ℝ) := by exact_mod_cast hs
  have h0 : 0 ≤ lg n := by
    simpa [lg] using log_mono (by norm_num : (0:ℝ)<1) hn'
  have hp := Real.rpow_le_rpow h0 hl hγ
  have hl' : lg (lg n) ≤ 2*lg s := by
    rcases h0.eq_or_lt with heq|hpos
    · rw [← heq]
      have ht := Encoding.log_one (show (2:ℝ) ≤ s by linarith)
      simp only [lg, Real.logb_zero]
      unfold lg at ht
      linarith only [ht]
    refine (log_mono hpos (show lg n ≤ (s:ℝ)*s by
      exact hl.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 700)).trans
        (mul_le_mul_of_nonneg_right hs' (by positivity))))).trans_eq ?_
    unfold lg; rw [Real.logb_mul (by linarith : (s:ℝ) ≠ 0) (by linarith : (s:ℝ) ≠ 0), two_mul]
  linarith only [hp,hl',Real.rpow_nonneg h0 γ]

theorem short_curves {a b : ℕ} (hr : (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 9))
    {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ < 1) :
    let P : Tradeoff.Target := ⟨γ,0,hγ,le_rfl,by simpa using hu⟩
    ∃ (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧ ∀ K : ℝ, 0 < K →
      ∀ᶠ s : ℕ in atTop, ∃ hs : 0 < s,
      let h := height P C s
      let U := samples P C s
      ∃ (hh : NeZero h) (B : Model s U),
        letI : NeZero h := hh
        Fixed.Compact.Fraction B.B a b ∧ h ≤ s ∧ 0 < U ∧
        2*(bits s*2*U) ≤ order s ∧ (h:ℝ)*U ≤ 4*(s:ℝ)^P.p ∧
        margin C s ≤ two (D * Fixed.Binary.Design.psiOne s) ∧
        lg (Fintype.card (Sinks B h)) ≤ 8 * scale P C s ∧
        ∀ F : Formula s,
          let Q := reduction B F h hs
          let n := Fintype.card Q.UnitNode
          lg n ≤ 700 * scale P C s ∧
          (∀ v, Q.unitGraph.degree v ≤ 3) ∧ Q.unitGraph.Spans Q.unitGraph.arcs ∧
          ∀ ρ : ℝ, 1 ≤ ρ → lg ρ ≤ K*((lg n)^γ + lg (lg n)) →
          ∀ X, Q.unitGraph.Approx ρ X →
            ((extract B F h hs X).Nonempty ↔ F.Sat) := by
  intro P
  have src : Fixed.Compact.Source a b := by
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Fixed.Compact.binary_source
    · exact Fixed.Compact.odd_source
  obtain ⟨A,hA,mk⟩ := Fixed.Compact.models src
  obtain ⟨C,hC,D,hD,hm⟩ := short_margin A hA
  refine ⟨C,D,hC,hD,?_⟩
  intro K hK
  filter_upwards [curve_window P C hC,hm,target_gap P C hC (show 0 < 2*K by positivity),
    eventually_ge_atTop (700:ℕ)] with s win hm' hgap hs
  let h := height P C s
  let U := samples P C s
  obtain ⟨hs2,hh,hh',hU,hfits,hprod,hdiv,hsmall⟩ := win
  have hs' : 0 < s := by omega
  let _ : NeZero h := ⟨by change height P C s ≠ 0; omega⟩
  obtain ⟨B,hfrac,hcost⟩ := mk s U hs2 hU hfits
  have hmul : ((h:ℝ)*U)*Lower.compactCost s B.B.z ≤ 4*scale P C s := by
    rw [scale,← mul_assoc]
    exact mul_le_mul hprod ((Nat.cast_le.mpr hcost).trans hm'.1) (by positivity) (by positivity)
  refine ⟨hs',inferInstance,B,hfrac,hh',hU,hfits,hprod,hm'.2,?_,?_⟩
  · let F : Formula s := ⟨fun _ => 0,fun _ => by decide,fun o => Fin.elim0 o.2,fun _ => 0⟩
    exact (short_logs B F h hs' hh').1.trans (by linarith only [hmul])
  intro F Q n
  have hlog : lg n ≤ 700 * scale P C s := by
    apply (short_logs B F h hs' hh').2.trans
    change (s:ℝ)/h ≤ scale P C s at hdiv
    rw [show 300*(s:ℝ)/h = 300*((s:ℝ)/h) by ring]
    linarith only [hmul,hdiv]
  refine ⟨hlog,Ports.degree _,Q.unit_feasible,?_⟩
  intro ρ hρ hrho X hx
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨Q.unitGraph.root⟩
  apply gap B F h hs' (zero_le_one.trans hρ) _ hx
  apply hgap ρ hρ
  exact hrho.trans ((mul_le_mul_of_nonneg_left (bound_ratio hn hs hsmall hlog hγ) hK.le).trans_eq
    (by change K*(2*((700*scale P C s)^γ+lg s)) = 2*K*((700*scale P C s)^γ+lg s); ring))

end DirectedSteiner.SAT.Short

import DirectedSteiner.Lower.ShortCurves
import DirectedSteiner.Lower.DecisionGraphs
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

private theorem decision_ratio {n s : ℕ} {X γ : ℝ}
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

private theorem decision_costly {s U h : ℕ} [NeZero h] {ρ : ℝ}
    (B : Model s U) (F : Formula s) (hs : 0 < s) (hp : 0 ≤ ρ)
    (hg : 3*((h:ℝ)+1)*ρ < 2^U) (hn : ¬ F.Sat) :
    let Q := reduction B F h hs
    ∀ X, Q.unitGraph.Valid X → Q.unitGraph.Spans X → ρ*Q.budget < (X.card:ℝ) := by
  intro Q X hx hspan
  by_contra! hcheap
  apply hn
  have hm := laws B F h hs
  let _ : Nonempty (Terminal h (W B) (C B)) := Fintype.card_pos_iff.mp hm.terminals
  have he : (extract B F h hs X).Nonempty := by
    apply recover B F h hs hx
    rw [Layered.full _ hspan]
    apply hcheap.trans_lt
    have hh := B.N.half
    have hK : Fintype.card B.K = order s := field_size B.E
    rw [hK] at hh
    have hb := cost_rate (U:=U) B.N.pos (by unfold order; positivity) hh
    exact full_ratio (Protocol.budget_pos hm) hb.1 (hb.2.1.trans hb.2.2) hp hg
  obtain ⟨v,hv⟩ := he
  exact ⟨v,correct B F h hs X hv⟩

theorem short_decision {a b : ℕ} (hr : (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 9))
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
        (∀ F : Formula s, let Q := reduction B F h hs
          lg (Fintype.card Q.UnitNode) ≤ 700 * scale P C s ∧
          (∀ v, Q.unitGraph.degree v ≤ 3) ∧ Q.unitGraph.Spans Q.unitGraph.arcs) ∧
        ∀ (ρ : Formula s → ℝ),
        (∀ F, let n := Fintype.card (reduction B F h hs).UnitNode
              1 ≤ ρ F ∧ lg (ρ F) ≤ K*((lg n)^γ + lg (lg n))) →
        ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (oracle : Formula s → Ω → Bool),
        (∀ F, let Q := reduction B F h hs
              (∃ X, Q.unitGraph.Valid X ∧ Q.unitGraph.Spans X ∧ X.card ≤ Q.budget) →
              Tradeoff.Often fun r => oracle F r = true) →
        (∀ F, let Q := reduction B F h hs
              (∀ X, Q.unitGraph.Valid X → Q.unitGraph.Spans X → ρ F * Q.budget < (X.card:ℝ)) →
              Tradeoff.Often fun r => oracle F r = false) →
        ∀ F : Formula s,
          (∀ w a, Decide.witness oracle F w = some a → F.Satisfies a) ∧
          (F.Sat → 3*Fintype.card (Decide.Coins s Ω) ≤
            4*(univ.filter fun w => (Decide.witness oracle F w).isSome).card) := by
  intro P
  obtain ⟨C,D,hC,hD,curves⟩ := short_curves hr hγ hu
  refine ⟨C,D,hC,hD,?_⟩
  intro K hK
  filter_upwards [curves K hK,curve_window P C hC,target_gap P C hC
    (by positivity : 0 < 2*K),eventually_ge_atTop (700:ℕ)] with s hcurves win hgap hs
  let h := height P C s
  let U := samples P C s
  obtain ⟨hs',hh,B,hfrac,hsz,hU,hfits,hprod,hm,hsinks,graphs⟩ := hcurves
  let _ : NeZero h := hh
  obtain ⟨_,_,_,_,_,_,_,hsmall⟩ := win
  refine ⟨hs',hh,B,hfrac,hsz,hU,hfits,hprod,hm,hsinks,?_,?_⟩
  · intro F
    exact ⟨(graphs F).1,(graphs F).2.1,(graphs F).2.2.1⟩
  intro ρ hρ Ω _ _ oracle yes no F
  refine Decide.decision_search oracle F hs' ?_
  intro R
  by_cases hR : R.Sat
  · obtain ⟨X,hx,hspan,hcard⟩ := complete B R h hs' hR
    simpa [hR] using yes R ⟨X,hx.1,hspan,hcard⟩
  have hn : 0 < Fintype.card (reduction B R h hs').UnitNode :=
    Fintype.card_pos_iff.mpr ⟨(reduction B R h hs').unitGraph.root⟩
  obtain ⟨hr₁,hr₂⟩ := hρ R
  have hstrict : 3*((h:ℝ)+1)*ρ R < 2^U := by
    apply hgap (ρ R) hr₁
    have hb := decision_ratio hn hs hsmall (graphs R).1 hγ
    apply hr₂.trans
    apply (mul_le_mul_of_nonneg_left hb hK.le).trans_eq
    change K*(2*((700*scale P C s)^γ+lg s)) = 2*K*((700*scale P C s)^γ+lg s)
    ring
  simpa [hR] using no R (decision_costly (h:=h) B R hs' (zero_le_one.trans hr₁) hstrict hR)

end DirectedSteiner.SAT.Short

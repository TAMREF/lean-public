import DirectedSteiner.Lower.LimitFit
import DirectedSteiner.Lower.BudgetGraph
import DirectedSteiner.Lower.BudgetRank

/-! Section 20. A common LP or SDP for each graph and price at a single pair of input limits. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open SAT Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768

def SufficesAt (n k S : ℕ) (ρ : ℝ) :=
  ∀ (X T : Type) [Fintype X] [Fintype T] (G : Layered X T),
    Fintype.card X ≤ n → Fintype.card T ≤ k → 0 < Fintype.card T →
    (∀ v, G.degree v ≤ 3) → G.Spans G.arcs →
    ∀ Γ : ℕ, 2 ≤ Γ →
    ∃ (r E : Type) (fr : Fintype r) (a : AddCommGroup E) (m : Module ℝ E),
      letI : Fintype r := fr
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      Fintype.card r ≤ S ∧ (HasFormulation G Γ ρ r E ∨ HasLinearFormulation G Γ ρ r E)

private theorem fit_power {m n : ℕ} (hn : 0 < n) (h : (m:ℝ) ≤ lg n) :
    2^m ≤ n := by
  have h' := (two_le (show (0:ℝ) < n by positivity)).mpr h
  rw [two_nat] at h'
  exact_mod_cast h'

private theorem pay_loss {x c : ℝ} {C P : ℕ}
    (h : 2*(C:ℝ)*24*((P:ℝ)+6+1/c) ≤ envelopeLoss x) :
    (2*C*envelopeLoss x)*(24*envelopeLoss x)*((P:ℝ)+6+1/c)
      ≤ two (30000000 * shape (lg (4*x))) := by
  calc
    _ = (2*(C:ℝ)*24*((P:ℝ)+6+1/c))*(envelopeLoss x)^2 := by ring
    _ ≤ envelopeLoss x*(envelopeLoss x)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = (envelopeLoss x)^3 := by ring
    _ = _ := by rw [envelopeLoss,two_pow]; congr 1; push_cast; ring

theorem envsize :
    ∀ᶠ n : ℕ in atTop, ∀ k S : ℕ, 2 ≤ k → k ≤ n →
      ∀ ρ : ℝ, 1 ≤ ρ → SufficesAt n k S ρ →
        lg n * lg k / two (30000000 * shape (lg (4 * lg n))) ≤
          lg (max n S) * lg (2*ρ) := by
  obtain ⟨C,hC,graphs⟩ := budget_graph (by norm_num : (0:ℝ) < 1/2) le_rfl
  obtain ⟨M,hM⟩ := eventually_atTop.mp graphs
  let P := 6*(M+1)
  let c := 1/(24*(C:ℝ)^2)
  have hc : 0 < c := by unfold c; positivity
  have hlog : Tendsto (fun n : ℕ => lg n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hlog.eventually (eventually_ge_atTop (2*(C:ℝ))),
    (loss_top.comp hlog).eventually (eventually_ge_atTop
      (2*(C:ℝ)*24*((P:ℝ)+6+1/c)))] with n hn hx hlarge k S hk hkn ρ hr H
  let x := lg n
  let y := lg k
  let R := lg (2*ρ)
  let A := 2*(C:ℝ)*envelopeLoss x
  let B := 24*envelopeLoss x
  have he : 0 < envelopeLoss x := two_pos _
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hy : 0 ≤ y := zero_le_one.trans (Encoding.log_one (by exact_mod_cast hk))
  have hyx : y ≤ x := log_mono (by positivity) (by exact_mod_cast hkn)
  have hR : 1 ≤ R := Encoding.log_one (by linarith)
  obtain ⟨L,U,hl,hu,hnl,hnr,hrU,hU,hfit⟩ := limits hC hx hy hyx hR
  have hU' : 0 < (U:ℝ) := by positivity
  have main : P ≤ blocksAt y U A →
      c * (blocksAt y U A:ℝ) * x ≤ lg (max n S) := by
    intro h
    let q := ⌊y / (6*U*A)⌋₊
    have heq : blocksAt y U A = 6*q := rfl
    have hq : M ≤ q := by change 6*(M+1) ≤ 6*q at h; omega
    have hp : 0 < blocksAt y U A := lt_of_lt_of_le (by unfold P; positivity) h
    obtain ⟨htest,hbudget,hterm⟩ := hfit hp
    obtain ⟨X,T,fx,ft,G,hΓ,hx₁,hx₂,ht₁,ht₂,hdeg,hsp,hlower⟩ :=
      hM q hq L U htest hbudget
    let : Fintype X := fx
    let : Fintype T := ft
    have hn' : Fintype.card X ≤ n := by
      apply hx₂.trans
      rw [← pow_mul,mul_comm L]
      exact fit_power (by omega) (by rw [Nat.cast_mul]; exact hnl)
    have hk' : Fintype.card T ≤ k := ht₂.trans (fit_power (by omega) hterm)
    obtain ⟨r,E,fr,a,m,hord,Hf⟩ := H X T G hn' hk' (lt_of_lt_of_le (by positivity) ht₁)
      hdeg hsp (fuel U) hΓ
    let : Fintype r := fr
    let : AddCommGroup E := a
    let : Module ℝ E := m
    have hρ : ρ ≤ (1-(1/2:ℝ))*fuel U := by
      have hh := two_mono.monotone hrU
      rw [two_nat,two_log (by linarith : 0 < 2*ρ)] at hh
      have ht : 2*ρ ≤ (fuel U:ℝ) := by unfold fuel; push_cast; exact hh
      linarith
    have H' := relax_factor (by positivity) (by linarith : 0 < ρ) hρ (Hf.elim id diagonal_lift)
    have hlo := hlower (fuel U) (by exact_mod_cast hΓ) le_rfl r E H'
    rw [heq]
    apply budget_rank hn hC hnr
    exact (Nat.pow_le_pow_left hx₁ q).trans
      (hlo.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hord 1) _))
  have hprod := size_product hy hyx hU' ha hR hc (show (U:ℝ) ≤ B*R from hU) main
  have hmax : x ≤ lg (max n S) := log_mono (by positivity) (le_max_left _ _)
  rw [max_eq_right hmax] at hprod
  apply le_trans _ hprod
  exact div_le_div_of_nonneg_left (mul_nonneg (hy.trans hyx) hy)
    (by positivity) (pay_loss (C:=C) (c:=c) (P:=P) hlarge)

end DirectedSteiner.Lower

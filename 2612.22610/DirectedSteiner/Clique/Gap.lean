import DirectedSteiner.Clique.Polynomial
import DirectedSteiner.Approximation

/-! Both graphs implement the Clique gap. The acceptance test checks
a concrete sequence and is one-sided on arbitrary supplied arc sets. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


set_option synthInstance.maxSize 1024

variable {N q : ℕ} {G : Graph N} {ρ : ℝ}

def accepts (G : Graph N) (q : ℕ) (A : Finset (Arcs G q)) :=
  ((reduction G q).inspect A).Nonempty

def acceptsUnit (G : Graph N) (q : ℕ) (D : Finset (reduction G q).UnitEdge) :=
  accepts G q ((reduction G q).denormalize D)

theorem accept_sound (hq : 3 ≤ q) {A} (h : accepts G q A) : G.Has q := by
  obtain ⟨v,hv⟩ := h
  exact Graph.decode hq (v:=v) (Protocol.verified hv).1

theorem equivalence (hq : 3 ≤ q) :
    (∃ v, (reduction G q).witness v) ↔ G.Has q :=
  ⟨fun ⟨_,hv⟩ => Graph.decode hq hv, Graph.yes⟩

theorem yes_unit (p : Large N q) (hh : G.Has q) :
    ∃ D, (reduction G q).unitGraph.Tree D ∧ (reduction G q).unitGraph.Spans D ∧
      D.card ≤ (reduction G q).scale*(height q+1) := by
  obtain ⟨v,hv⟩ := (equivalence p.min).mpr hh
  exact Protocol.unit_complete (reduction_laws G p) hv

theorem yes_integral (p : Large N q) (hh : G.Has q) :
    ∃ A, (reduction G q).graph.Tree A ∧ (reduction G q).graph.Spans A ∧
      (reduction G q).graph.cost A = height q * Protocol.normalizer (height q) (Alphabet N q) := by
  obtain ⟨v,hv⟩ := (equivalence p.min).mpr hh
  obtain ⟨A,ht,hs,hc,_⟩ := Protocol.complete (reduction_laws G p) v hv
  exact ⟨A,ht,hs,hc⟩

theorem threshold {c s : ℝ} {w : ℕ} (h : c < s * two ((w:ℝ)/8)/3) :
    3 * delta w * c < s := by
  rw [delta,neg_div,two_neg]
  have hp := two_pos ((w:ℝ)/8)
  field_simp
  linarith

theorem low_unit (p : Large N q) {D}
    (ok : (reduction G q).unitGraph.Valid D) (hs : (reduction G q).unitGraph.Spans D)
    (hc : (D.card:ℝ) < (reduction G q).scale * two ((blocks N q:ℝ)/8)/3) :
    acceptsUnit G q D ∧ G.Has q := by
  have : Nonempty (Tests N q) := Fintype.card_pos_iff.mp (tests_pos p)
  have ha := Protocol.unit_detects (reduction_laws G p) (error_floor p) ok hs (threshold hc)
  exact ⟨ha,accept_sound p.min ha⟩

theorem low_integral (p : Large N q) {A}
    (ok : (reduction G q).graph.Valid A) (hs : (reduction G q).graph.Spans A)
    (hc : ((reduction G q).graph.cost A:ℝ) <
      Protocol.normalizer (height q) (Alphabet N q) * two ((blocks N q:ℝ)/8)/3) :
    accepts G q A ∧ G.Has q := by
  have : Nonempty (Tests N q) := Fintype.card_pos_iff.mp (tests_pos p)
  have ha := Protocol.integral_detects (reduction_laws G p) (error_floor p) ok hs (threshold hc)
  exact ⟨ha,accept_sound p.min ha⟩

theorem margin {h w : ℕ} (hw : 128*(h+1) ≤ w) (hr : ρ ≤ two ((w:ℝ)/32)) :
    3 * delta w * ρ * (h+1:ℝ) < 1 := by
  have he : (128:ℝ)*(h+1:ℝ) ≤ w := by exact_mod_cast hw
  have hn : (0:ℝ) ≤ h := by positivity
  have ht : 3*(h+1:ℝ) < two (3*(h+1:ℝ)) := by
    rw [show 3*(h+1:ℝ) = ((3*(h+1):ℕ):ℝ) by push_cast; ring,two_nat]
    exact_mod_cast (Nat.lt_two_pow_self (n:=3*(h+1)))
  calc
    _ = (3*(h+1:ℝ))*(ρ*delta w) := by ring
    _ ≤ (3*(h+1:ℝ))*(two ((w:ℝ)/32)*delta w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (delta_pos _).le) (by positivity)
    _ < two (3*(h+1:ℝ))*(two ((w:ℝ)/32)*delta w) :=
      mul_lt_mul_of_pos_right ht (mul_pos (two_pos _) (delta_pos _))
    _ ≤ _ := by
      rw [delta,← two_add,← two_add]
      exact (two_mono.monotone (show _ ≤ (0:ℝ) by linarith)).trans_eq two_zero

theorem unit_approx (p : Large N q) (hw : 128*(height q+1) ≤ blocks N q)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ two ((blocks N q:ℝ)/32)) {D}
    (ha : (reduction G q).unitGraph.Approx ρ D) : acceptsUnit G q D ↔ G.Has q := by
  have : Nonempty (Tests N q) := Fintype.card_pos_iff.mp (tests_pos p)
  exact (Protocol.unit_gap (reduction_laws G p) (error_floor p) hr (margin hw hr') ha).trans
    (equivalence p.min)

theorem integral_approx (p : Large N q) (hw : 128*(height q+1) ≤ blocks N q)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ two ((blocks N q:ℝ)/32)) {A}
    (ha : (reduction G q).graph.Approx ρ A) : accepts G q A ↔ G.Has q := by
  have : Nonempty (Tests N q) := Fintype.card_pos_iff.mp (tests_pos p)
  have hd := delta_pos (blocks N q)
  have h : 3 * delta (blocks N q) * ρ * (height q:ℝ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity)) (margin hw hr')
  exact (Protocol.integral_gap (reduction_laws G p) (error_floor p) h ha).trans (equivalence p.min)

end DirectedSteiner.Clique

import DirectedSteiner.Inspect

/-! A solution guarantee compares against every feasible subgraph.
This is equivalent on these finite instances to comparison with an
optimum, and allows one-sided certification even on a failed run. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner

def Layered.Approx {X T : Type} (G : Layered X T) (ρ : ℝ) (A : Finset (X × X)) :=
  G.Valid A ∧ G.Spans A ∧ ∀ B, G.Valid B → G.Spans B →
    (G.cost A:ℝ) ≤ ρ * G.cost B

theorem Layered.Approx.compare {X T : Type} {G : Layered X T} {A : Finset (X × X)} {ρ : ℝ}
    (h : G.Approx ρ A) {B} (ht : G.Tree B) (hs : G.Spans B) :
    (G.cost A:ℝ) ≤ ρ * G.cost B := h.2.2 B ht.1 hs

namespace Protocol

private theorem cheap {s c k : ℕ} {δ ρ : ℝ} (hs : 0 < s) (hd : 0 ≤ δ)
    (hc : (c:ℝ) ≤ ρ*((s:ℝ)*k)) (hg : 3*δ*ρ*k < 1) :
    3*δ*(c:ℝ) < s := by
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  calc
    _ ≤ 3*δ*(ρ*((s:ℝ)*k)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (3*δ*ρ*k)*s := by ring
    _ < _ := mul_lt_of_lt_one_left hp hg

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
  [Fintype W] [Fintype C] [Nonempty C] [Fintype Z] [∀ i, Fintype (V i)]
  {P : Protocol V Z W C B} {δ ρ : ℝ}

theorem integral_gap (H : P.Laws δ δ) (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ)
    (hg : 3*δ*ρ*h < 1) {A} (ha : P.graph.Approx ρ A) :
    (P.inspect A).Nonempty ↔ ∃ v, P.witness v := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(verified hv).1⟩
  · rintro ⟨v,hv⟩
    obtain ⟨T,ht,hs,hc,_⟩ := complete H v hv
    have he := ha.compare ht hs
    rw [hc,Nat.cast_mul,mul_comm (h:ℝ)] at he
    exact integral_detects H hd ha.1 ha.2.1 (cheap H.positive H.nonnegative₀ he hg)

theorem unit_gap (H : P.Laws δ δ) (hd : 1 / (Fintype.card (Terminal h W C):ℝ) ≤ δ)
    (hr : 0 ≤ ρ) (hg : 3*δ*ρ*(h+1 : ℝ) < 1) {D} (ha : P.unitGraph.Approx ρ D) :
    (P.inspect (P.denormalize D)).Nonempty ↔ ∃ v, P.witness v := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(verified hv).1⟩
  · rintro ⟨v,hv⟩
    obtain ⟨T,ht,hs,hc⟩ := unit_complete H hv
    have he := ha.compare ht hs
    rw [unitGraph,Ports.unit_cost,Ports.unit_cost] at he
    have hc' : (D.card:ℝ) ≤ ρ*((P.scale:ℝ)*((h+1:ℕ):ℝ)) :=
      he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hr)
    exact unit_detects H hd ha.1 ha.2.1
      (cheap (scale_pos H) H.nonnegative₀ hc' (by push_cast; exact hg))

end Protocol
end DirectedSteiner

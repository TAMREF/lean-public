import DirectedSteiner.Reopt.Omitted
import DirectedSteiner.Reopt.Footprint
import DirectedSteiner.Inspect

/-! Section 14. A single certified graph for all increases up to the cap.
Recovery inspects the ordinary decisions of the collapsed solution. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt.Exact
open Protocol Frame

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Nonempty W] [Fintype C] [Nonempty C]
variable [Fintype Z] [∀ i, Fintype (V i)]

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

/- The omitted bill would pay for every new decision. With no witness,
the real terminals served by these decisions can account for at most
one third of that positive bill. -/
private theorem insufficient {k f m r g d s : ℝ} (hk : 0 < k) (hf : 0 < f)
    (hg : 0 ≤ g) (hs : 0 ≤ s) (hd : 6*d*s*g ≤ 1)
    (hcap : f ≤ g*m) (hom : k*m ≤ s*r) (hc : r ≤ k*(d+d)*f) : False := by
  apply lt_irrefl (k*f)
  calc
    k*f ≤ k*(g*m) := mul_le_mul_of_nonneg_left hcap hk.le
    _ = g*(k*m) := by ring
    _ ≤ g*(s*r) := mul_le_mul_of_nonneg_left hom hg
    _ ≤ g*(s*(k*(d+d)*f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hs) hg
    _ = (2*d*s*g)*(k*f) := by ring
    _ < k*f := mul_lt_of_lt_one_left (mul_pos hk hf) (by linarith)

omit [Nonempty W] in
private theorem inspect_useful {U : Reader P} {D : Finset (EdgeID P)}
    {δ : ℝ} (H : P.Laws δ δ) {Γ : ℕ} (hd : 6*δ*h*Γ ≤ 1)
    (hu : (layout U).plan.Useful Γ D) : (P.inspect (ordinaryArcs D)).Nonempty := by
  have hp := P.retained_spec (valid D)
  suffices Found hp.2.1.1 by
    obtain ⟨z,hz⟩ := this
    refine ⟨_,mem_filter.mpr ⟨?_,hz⟩⟩
    rw [candidates,dite_eq_left (valid D)]
    exact mem_image_of_mem _ (mem_univ z)
  by_contra hn
  have hc := raw_count H hp.2.1.1 hp.2.1.2.1 hn
  have he : P.graph.reached (P.retained (valid D)) = P.graph.reached (ordinaryArcs D) := by
    ext t
    rw [Layered.mem_reached,Layered.mem_reached]
    exact hp.2.2 _
  rw [he,no_private H.stages hp.1,card_empty,Nat.cast_zero,add_zero] at hc
  have hd₀ := H.nonnegative₀
  have hk : 0 < (Fintype.card C : ℝ)*Fintype.card W :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr H.pos)
  apply insufficient hk (Nat.cast_pos.mpr (positive H hu)) (Nat.cast_nonneg Γ)
    (Nat.cast_nonneg h) hd (m:=((layout U).plan.bill ((layout U).plan.omitted D) : ℝ))
    (r:=((P.graph.reached (ordinaryArcs D)).card : ℝ))
  · exact_mod_cast hu.cap
  · exact_mod_cast omitted_bound hu.spans
  · exact hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (charge U hp.1))
      (mul_nonneg hk.le (add_nonneg hd₀ hd₀)))

theorem exactthreshold (U : Reader P) {δ : ℝ} (H : P.Laws δ δ)
    {Γₘ : ℕ} (hm : 2 ≤ Γₘ) (hd : 6 * δ * h * Γₘ ≤ 1) :
    let R := (laws U).instanceAt Γₘ
    Fintype.card ((layout U).Network Γₘ) ≤
      expandedSize Γₘ (layout U).depth (layout U).footprint (normalizer h W) ∧
    Fintype.card (Ends P) = Fintype.card W ^ h * (Fintype.card C + ports P) ∧
    ∀ Γ : ℕ, 2 ≤ Γ → Γ ≤ Γₘ →
      ((∃ v, P.witness v) → R.Value Γ R.tree.card) ∧
      (∀ F, R.Solution F → revised R.tree Γ F < Γ * R.tree.card →
        (P.inspect (ordinaryArcs ((layout U).plan.collapse
          ((layout U).plan.multiplier Γₘ) F))).Nonempty) ∧
      ((¬ ∃ v, P.witness v) → R.Value Γ (Γ * R.tree.card)) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(layout U).size (2+q) _ (toll_le H),terminals P,?_⟩
  intro Γ hg hΓ
  have hd₀ := H.nonnegative₀
  have hδ : 6 * δ * h * Γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hΓ) (by positivity)).trans hd
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,hv⟩
    obtain ⟨S⟩ := complete U H hv
    exact (laws U).yes (by omega) (S.lift (laws U))
  · intro F hs hc
    exact inspect_useful H hδ ((laws U).better hΓ hs hc)
  · intro hn
    apply (laws U).no hΓ
    intro D hu
    obtain ⟨v,hv⟩ := inspect_useful H hδ hu
    exact hn ⟨v,(verified hv).1⟩

end DirectedSteiner.Reopt.Exact

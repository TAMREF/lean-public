import DirectedSteiner.Models.Wires

/-! An inclusion-minimal tree with one overhead independent of all
predicates and prices. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models
open Protocol Ports

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
  [Fintype Z] [Fintype W] [Fintype C] [Nonempty C] [∀ i, Fintype (V i)]
  {P : Protocol V Z W C B} {α β : ℝ}

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private theorem minimal_spanning {X T : Type} (G : Layered X T) {D : Finset (X × X)}
    (ok : G.Valid D) (hs : G.Spans D) :
    ∃ U ⊆ D, G.Tree U ∧ G.Spans U ∧ (∀ R ⊆ U, G.Spans R → R = U) := by
  have hne : (D.powerset.filter G.Spans).Nonempty :=
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image _ Finset.card hne
  obtain ⟨hsub,hspan⟩ := mem_filter.mp hU
  have hu := mem_powerset.mp hsub
  have ht : ∀ R ⊆ U, G.Spans R → R = U := by
    intro R hR hRs
    exact eq_of_subset_of_card_le hR
      (hmin R (mem_filter.mpr ⟨mem_powerset.mpr (hR.trans hu),hRs⟩))
  obtain ⟨R,hR,htr,hreach⟩ := G.prune (ok.subset hu)
  exact ⟨U,hu,ht R hR (fun t => (hreach _).mpr (hspan t)) ▸ htr,hspan,ht⟩

private theorem project_subset {X T : Type} [Fintype X] (G : Layered X T)
    {A : Finset (X × X)} {U : Finset (Wire G)} (hsub : U ⊆ expand G A) :
    project G U ⊆ A := by
  intro e he
  have hw : unit G e 0 ∈ chain G e :=
    mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩
  have ha := hsub ((mem_filter.mp he).2 hw)
  rcases mem_union.mp ha with hl | hb
  · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hl
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact (internal G (Nat.zero_lt_succ 0) (len_pos G e) (x,i.succ)
      (congrArg Prod.snd hi.symm)).elim
  · obtain ⟨f,hf,hc⟩ := mem_biUnion.mp hb
    obtain ⟨k,hk,heq⟩ := mem_image.mp hc
    have hfe := (point_unique G (mem_range.mp hk).le (Nat.zero_le _)
      (congrArg Prod.fst heq)).1
    exact hfe ▸ hf

omit [Nonempty C] in
private theorem expanded_bill {A : Finset (Edge V Z W C)} {U : Finset P.UnitEdge}
    (hsub : U ⊆ expand P.graph A) (he : P.denormalize U = A)
    (bad : Invalid V) (Γ : ℝ) :
    bill P bad Γ U = (U.card:ℝ) + (Γ-1)*(factor (n (Node V Z W C)) : ℝ)*penalty bad A := by
  have hc : (U ∩ marked P bad).card = factor (n (Node V Z W C)) * penalty bad A := by
    refine le_antisymm ((card_le_card (inter_subset_inter_right hsub)).trans_eq
      (charge_expand P bad A)) ?_
    rw [← he]
    exact charge_project P bad U
  calc
    _ = ∑ e ∈ U, ((1:ℝ) + if e ∈ marked P bad then Γ-1 else 0) := by
      apply sum_congr rfl
      intro e _
      unfold tariff
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hc, Nat.cast_mul]
      ring

theorem expanded (H : P.Laws α β) {v : History V} (hv : P.witness v) :
    ∃ (U : Finset P.UnitEdge) (Δ : ℝ),
      P.unitGraph.Tree U ∧ P.unitGraph.Spans U ∧
      (∀ R ⊆ U, P.unitGraph.Spans R → R = U) ∧
      0 ≤ Δ ∧ Δ ≤ 1 ∧
      ∀ (bad : Invalid V) (Γ : ℝ), bill P bad Γ U =
        (P.scale:ℝ) * (h + (Γ-1)*(violations bad v).card + Δ) := by
  obtain ⟨A,ht,hs,hmin,hcost,_⟩ := tree H hv
  obtain ⟨U,hsub,hU,hspan,hminimal⟩ :=
    minimal_spanning _ (expand_valid P.graph ht.1) (expand_spans P.graph hs)
  have he : P.denormalize U = A :=
    hmin _ (project_subset P.graph hsub) (fun t => project_reaches P.graph hU.1 (hspan t))
  let f := factor (n (Node V Z W C))
  have hlo : f * P.graph.cost A ≤ U.card := by
    rw [← he]
    exact project_cost P.graph U
  have hhi : U.card ≤ f * P.graph.cost A + P.scale :=
    (card_le_card hsub).trans ((expand_cost P.graph A).trans
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right f H.positive) _))
  have hpos : (0:ℝ) < P.scale := Nat.cast_pos.mpr (scale_pos H)
  let Δ := ((U.card:ℝ) - (f:ℝ)*P.graph.cost A) / P.scale
  refine ⟨U,Δ,hU,hspan,hminimal,?_,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)) hpos.le
  · apply (div_le_iff₀ hpos).mpr
    rw [one_mul,sub_le_iff_le_add']
    exact_mod_cast hhi
  · intro bad Γ
    have hΔ : (P.scale:ℝ) * Δ = (U.card:ℝ) - (f:ℝ)*P.graph.cost A :=
      mul_div_cancel₀ _ hpos.ne'
    rw [expanded_bill hsub he, ← hcost bad Γ, mul_add, hΔ, cost, scale, Nat.cast_mul,
      mul_assoc _ (normalizer h W : ℝ), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr H.positive.ne')]
    unfold f n
    ring

end DirectedSteiner.Models

import DirectedSteiner.Models.Sound
import DirectedSteiner.MasterCounting

/-! Put the higher price on an initial segment of each invalid decision chain. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models
open Protocol Ports

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
  [Fintype Z] [Fintype W] [Fintype C] [∀ i, Fintype (V i)]
  (P : Protocol V Z W C B)

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def marked (bad : Invalid V) : Finset P.UnitEdge :=
  (univ.filter fun d : Protocol.Decision V Z => bad d.1 d.2.2).biUnion fun d =>
    (range (factor (n (Node V Z W C)) * fee W d.1)).image (unit P.graph (paid d))

def tariff (bad : Invalid V) (Γ : ℝ) (e : P.UnitEdge) : ℝ :=
  if e ∈ marked P bad then Γ else 1

def bill (bad : Invalid V) (Γ : ℝ) (U : Finset P.UnitEdge) :=
  ∑ e ∈ U, tariff P bad Γ e

private theorem in_chain {X T : Type} [Fintype X] (G : Layered X T) {e : X × X} {j : ℕ}
    (hj : j < len G e) : unit G e j ∈ chain G e :=
  mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt hj),rfl⟩

private theorem chain_project {X T : Type} [Fintype X] (G : Layered X T)
    {U : Finset (Wire G)} {e : X × X} (he : e ∈ project G U) : chain G e ⊆ U :=
  (mem_filter.mp he).2

private theorem chain_expand {X T : Type} [Fintype X] (G : Layered X T)
    {A : Finset (X × X)} {e : X × X} (he : e ∈ A) : chain G e ⊆ expand G A := by
  intro w hw
  exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,hw⟩)

private theorem of_unit_expand {X T : Type} [Fintype X] (G : Layered X T)
    {A : Finset (X × X)} {e : X × X} {j : ℕ} (hj : j < len G e)
    (ha : unit G e j ∈ expand G A) : e ∈ A := by
  rcases mem_union.mp ha with hl | hb
  · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hl
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact (internal G (Nat.zero_lt_succ j) hj (x,i.succ) (congrArg Prod.snd hi.symm)).elim
  · obtain ⟨f,hf,hc⟩ := mem_biUnion.mp hb
    obtain ⟨k,hk,heq⟩ := mem_image.mp hc
    have hfe := (point_unique G (mem_range.mp hk).le (Nat.le_succ_of_le hj.le)
      (congrArg Prod.fst heq)).1
    exact hfe ▸ hf

private theorem prefix_bound (d : Decision V Z) {j : ℕ}
    (hj : j ∈ range (factor (n (Node V Z W C)) * fee W d.1)) :
    j < len P.graph (paid d) := by
  rw [len,paid_price]
  exact (mem_range.mp hj).trans_le (Nat.le_add_left ..)

private theorem prefix_subset (d : Decision V Z) :
    (range (factor (n (Node V Z W C)) * fee W d.1)).image (unit P.graph (paid d)) ⊆
      chain P.graph (paid d) := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact in_chain P.graph (prefix_bound P d hj)

private theorem charged_size (bad : Invalid V) (A : Finset (Edge V Z W C)) :
    ((penalized bad A).biUnion fun d =>
      (range (factor (n (Node V Z W C)) * fee W d.1)).image (unit P.graph (paid d))).card =
      factor (n (Node V Z W C)) * penalty bad A := by
  rw [card_biUnion,penalty,mul_sum]
  · apply sum_congr rfl
    intro d _
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    exact (point_unique P.graph (Nat.le_succ_of_le (prefix_bound P d hi).le)
      (Nat.le_succ_of_le (prefix_bound P d hj).le) (congrArg Prod.fst he)).2
  · intro d _ d' _ hne
    apply Disjoint.mono (prefix_subset P d) (prefix_subset P d')
    exact Ports.disjoint P.graph univ (mem_univ _) (mem_univ _) (paid_inj.ne hne)

private theorem charged_subset (bad : Invalid V) (A : Finset (Edge V Z W C))
    (U : Finset P.UnitEdge) (hc : ∀ d : Decision V Z, paid d ∈ A → chain P.graph (paid d) ⊆ U) :
    ((penalized bad A).biUnion fun d =>
      (range (factor (n (Node V Z W C)) * fee W d.1)).image (unit P.graph (paid d))) ⊆
      U ∩ marked P bad := by
  intro e he
  obtain ⟨d,hd,hw⟩ := mem_biUnion.mp he
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  exact mem_inter.mpr ⟨hc d (mem_decisions.mp ha) (prefix_subset P d hw),
    mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hb⟩,hw⟩⟩

private theorem bill_eq (bad : Invalid V) (Γ : ℝ) (U : Finset P.UnitEdge) :
    bill P bad Γ U = (U.card:ℝ) + (Γ-1)*(U ∩ marked P bad).card := by
  calc
    _ = ∑ e ∈ U, ((1:ℝ) + if e ∈ marked P bad then Γ-1 else 0) := by
      apply sum_congr rfl
      intro e _
      unfold tariff
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm _ (Γ-1)]

theorem charge_project (bad : Invalid V) (U : Finset P.UnitEdge) :
    factor (n (Node V Z W C)) * penalty bad (P.denormalize U) ≤
      (U ∩ marked P bad).card := by
  rw [← charged_size P]
  apply card_le_card
  exact charged_subset P bad _ U fun _ hd => chain_project P.graph hd

theorem charge_expand (bad : Invalid V) (A : Finset (Edge V Z W C)) :
    (expand P.graph A ∩ marked P bad).card =
      factor (n (Node V Z W C)) * penalty bad A := by
  rw [← charged_size P]
  apply congrArg Finset.card
  refine Subset.antisymm ?_ (charged_subset P bad A _ ?_)
  · intro e he
    obtain ⟨ha,hm⟩ := mem_inter.mp he
    obtain ⟨d,hd,hw⟩ := mem_biUnion.mp hm
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_decisions.mpr ?_,(mem_filter.mp hd).2⟩,hw⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact of_unit_expand P.graph (prefix_bound P d hj) ha
  · exact fun _ hd => chain_expand P.graph hd

theorem projected_bill {α β Γ : ℝ} (H : P.Laws α β) (hg : 1 ≤ Γ)
    (bad : Invalid V) (U : Finset P.UnitEdge) :
    (P.scale:ℝ) * cost P bad Γ (P.denormalize U) ≤ bill P bad Γ U := by
  have hc := (Nat.cast_le (α:=ℝ)).mpr (project_cost P.graph U)
  have hp := (Nat.cast_le (α:=ℝ)).mpr (charge_project P bad U)
  rw [Nat.cast_mul] at hc hp
  rw [bill_eq, scale, Nat.cast_mul, cost, mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr H.positive.ne'), mul_add, mul_left_comm _ (Γ-1)]
  exact add_le_add hc (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hg))

end DirectedSteiner.Models

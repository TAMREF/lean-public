import DirectedSteiner.Lower.ArcModel

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models Protocol Ports

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

variable {I : Type} [Fintype I] {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}

omit [Nonempty C] in
private theorem wired_marks (P : Protocol (S.Tuple N) Z F C B) :
    Wired (X:=P.UnitNode) (V:=S.Tuple N)
      (fun bad e => if e ∈ marked P bad then false else true) := by
  let _ : DecidableEq (Vertex P.graph) := fun x y => Classical.propDecidable (x = y)
  intro e
  by_cases hit : ∃ bad, e ∈ marked P bad
  · obtain ⟨bad,he⟩ := hit
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    refine Or.inr ⟨a.1,a.2.2,fun b => ?_⟩
    have same : e ∈ marked P b ↔ b a.1 a.2.2 := by
      constructor
      · intro hb
        obtain ⟨c,hc,hc'⟩ := mem_biUnion.mp hb
        have bound (u : Decision (S.Tuple N) Z) {j : ℕ}
            (hj : j ∈ range (Ports.factor (n (Node (S.Tuple N) Z F C)) * fee F u.1)) :
            j ≤ len P.graph (paid u) + 1 := by
          rw [len,paid_price]
          exact (mem_range.mp hj).le.trans ((Nat.le_add_left ..).trans (Nat.le_succ _))
        obtain ⟨j,hj,hja⟩ := mem_image.mp ha
        obtain ⟨k,hk,hkc⟩ := mem_image.mp hc'
        have eq : c = a := paid_inj (point_unique P.graph (bound c hk) (bound a hj)
          (congrArg Prod.fst (hkc.trans hja.symm))).1
        subst c
        exact (mem_filter.mp hc).2
      · exact fun hb => mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hb⟩,ha⟩
    simp only [same]
  · exact Or.inl fun b => ite_eq_right (fun h => hit ⟨b,h⟩)

theorem discount_separates (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y, Few P (S.negative y) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))
    (hΓ : 1 ≤ Γ) (hm : 0 ≤ m)
    (hgap : ρ*(p+1) < Γ*m / (1 + 3*Γ*m/J))
    {W : Type} (D : ArcCircuit P.UnitNode W)
    (hD : DiscountGap P.unitGraph D (P.scale*(p+1)) Γ ρ) :
    ∃ G : Circuit (S.Tuple N) W, (∀ x, G.accepts (S.positive x)) ∧
      ∀ y, ¬ G.accepts (S.negative y) := by
  let map := fun (bad : Invalid (S.Tuple N)) (e : P.UnitEdge) =>
    if e ∈ marked P bad then false else true
  have cost_map (b : Invalid (S.Tuple N)) (U : Finset P.UnitEdge) :
      (∑ e ∈ U, if map b e then 1 else Γ) = bill P b Γ U := by
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ marked P b <;> simp [map,tariff,he]
  have hs : (0:ℝ) < P.scale := Nat.cast_pos.mpr (scale_pos H)
  obtain ⟨G,he⟩ := wired_circuit D (wired_marks S P)
  refine ⟨G,fun x => (he _).mpr ((hD (map (S.positive x))).1 ?_),
    fun y h => (hD (map (S.negative y))).2 ?_ ((he _).mp h)⟩
  · obtain ⟨U,Δ,ht,hu,_,_,hΔ,hcost⟩ := expanded H (hw x)
    refine ⟨U,ht.1,hu,?_⟩
    dsimp only
    rw [cost_map,hcost,S.coherent,card_empty,Nat.cast_zero,mul_zero,add_zero,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hΔ _) hs.le
  · intro U ok span
    have hp : P.graph.Spans (P.denormalize U) :=
      fun t => project_reaches P.graph ok (span t)
    dsimp only
    rw [cost_map,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_left_comm]
    apply lt_of_lt_of_le _ (projected_bill P H hΓ (S.negative y) U)
    exact mul_lt_mul_of_pos_left (hgap.trans_le
      (sound_fraction H htp (few y) hJ hk hΓ hm (projected P.graph) hp)) hs

end DirectedSteiner.Lower.Blocks

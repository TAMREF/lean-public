import DirectedSteiner.Lower.ShortDesign
import DirectedSteiner.Lower.CompactEstimate

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s U : ℕ} (B : Model s U) (F : Formula s) (h : ℕ) [NeZero h] (hs : 0 < s)
abbrev Sinks := Terminal h (W B) (C B)
abbrev Nodes₁ := (reduction B F h hs).UnitNode

private theorem compact_copies {z : ℕ} (hl : 2 ≤ bits s) :
    16 * bits s^3 * z ≤ Lower.compactCost s z := by
  have hw : 16 ≤ bits s^4 := Nat.pow_le_pow_left hl 4
  have hb : 16 * bits s^3 ≤ bits s^256 :=
    ((Nat.mul_le_mul_right _ hw).trans_eq (pow_add (bits s) 4 3).symm).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  exact Nat.mul_le_mul hb (Nat.le_add_left _ _)

omit [NeZero h] in
private theorem short_states (hl : 2 ≤ bits s) :
    Fintype.card (Z B)^h ≤ 2^(h*U*Lower.compactCost s B.B.z) := by
  rw [Fintype.card_fun,← pow_mul]
  apply (Nat.pow_le_pow_left B.B.length _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = h*U*(16 * bits s^3 * B.B.z) := by
      simp only [Rep,Query,Visit,Fintype.card_prod,Fintype.card_fin]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (compact_copies hl)

private theorem short_tests (hl : 2 ≤ bits s) :
    4*s ≤ Fintype.card (C B) ∧
    Fintype.card (C B) ≤ 2^(h*U*Lower.compactCost s B.B.z) := by
  have hu := B.N.samples
  have hp : 0 < bits s := by omega
  rw [tests,field_size B.E]
  refine ⟨(order_lower s).trans (Nat.le_self_pow (Nat.mul_pos hp hu).ne' _),?_⟩
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = U * (bits s)^2 := by ring
    _ ≤ h*U*Lower.compactCost s B.B.z :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (NeZero.pos h))
        ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 256)).trans
          (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+B.B.z)))

theorem short_size (hh : h ≤ s) :
    Fintype.card (Sinks B h) ≤ 2^(2*(h*U*Lower.compactCost s B.B.z)) ∧
    Fintype.card (Nodes₁ B F h hs) ≤
      2^(100*(h*U*Lower.compactCost s B.B.z)+150*blocks s h) := by
  have H := laws B F h hs
  let m := h*U*Lower.compactCost s B.B.z
  let P := 2^(2*m+3*blocks s h)
  have hout : Fintype.card (W B) ≤ Fintype.card (Z B) := by
    rw [Fintype.card_fun,Fintype.card_fun]
    exact Nat.pow_le_pow_left ((B.B.R.size (fun _ => 0)).symm.trans_le (card_le_univ _)) _
  have hz := short_states B h (bits_lower hs)
  obtain ⟨ht,hc⟩ := short_tests B h (bits_lower hs)
  have hk : Fintype.card (Sinks B h) ≤ 2^(2*m) := by
    rw [Protocol.count_terminals,two_mul m,pow_add]
    exact Nat.mul_le_mul hc ((Nat.pow_le_pow_left hout _).trans hz)
  have hk' : Fintype.card (Sinks B h) ≤ P :=
    hk.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hlow : 4*s ≤ Fintype.card (Sinks B h) := by
    rw [Protocol.count_terminals]
    exact ht.trans (Nat.le_mul_of_pos_right _ (pow_pos H.pos _))
  have hp := hlow.trans hk'
  have hz' : Fintype.card (Z B)^h ≤ P :=
    hz.trans (Nat.pow_le_pow_right (by decide) (by change m ≤ 2*m+3*blocks s h; omega))
  have hv : 2^(3*blocks s h) ≤ P :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  let n := Fintype.card (Protocol.Node (F.Choice (h:=h)) (Z B) (W B) (C B))
  have hn : 3 ≤ n := (show 3 ≤ Fintype.card (Sinks B h) by omega).trans
    (Fintype.card_le_of_injective _ (reduction B F h hs).graph.term.injective)
  have hnum : n ≤ P^5 := by
    refine (Protocol.vertices_bound (W:=W B) (C:=C B) (V:=F.Choice (h:=h))
      (fun i => F.choices i) (H.pos.trans_le hout)).trans ?_
    exact vertex_count (by omega) (by omega) hz' hv hk'
  refine ⟨hk,(Protocol.bounded H).2.1.trans ((Clique.port_size hn).trans ?_)⟩
  apply (Nat.pow_le_pow_left hnum 10).trans_eq
  unfold P m
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

theorem short_logs (hh : h ≤ s) :
    lg (Fintype.card (Sinks B h)) ≤ 2*(h:ℝ)*U*Lower.compactCost s B.B.z ∧
    lg (Fintype.card (Nodes₁ B F h hs)) ≤
      100*(h:ℝ)*U*Lower.compactCost s B.B.z + 300*(s:ℝ)/h := by
  obtain ⟨hk,hn⟩ := short_size B F h hs hh
  have ht : 0 < Fintype.card (Sinks B h) := (laws B F h hs).terminals
  have hp : 0 < Fintype.card (Nodes₁ B F h hs) :=
    Fintype.card_pos_iff.mpr ⟨(reduction B F h hs).unitGraph.root⟩
  constructor
  · apply (log_nat ht hk).trans_eq
    push_cast
    ring
  · apply (log_nat hp hn).trans
    push_cast
    rw [show 300*(s:ℝ)/h = 300*((s:ℝ)/h) by ring]
    linarith only [block_bound (NeZero.pos h) hh]

end DirectedSteiner.SAT.Short

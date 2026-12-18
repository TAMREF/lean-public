import DirectedSteiner.Fixed.Graph

/-! A finite size and enumeration bound. The stage overhead isolates the
only dependence on the particular bit reader, namely the number of bits z
for its local encoding. The factor for lists of length N has absolute degree. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

def loss (d L μ z : ℕ) := 2 + d*L + μ*L + z*(μ*L*(8*L))

theorem exponent {p w m d L μ z : ℕ} (hp : 0 < p) (hw : 0 < w) (hm : m ≤ μ*w) :
    2*p + L*w*d + L*m*p + z*(m*L*(8*L))*p ≤ p*w*loss d L μ z := by
  calc
    _ ≤ 2*p*w + L*w*d*p + L*(μ*w)*p + z*(μ*w*L*(8*L))*p :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ hw)
        (Nat.le_mul_of_pos_right _ hp)) (by gcongr)) (by gcongr)
    _ = _ := by unfold loss; ring

variable {K Z W : Type} [Field K] [Fintype K] {p d b w m L : ℕ} {V : Fin p → Type}
  [∀ i, Fintype (V i)] [Fintype W] [DecidableEq W] [Fintype Z]

namespace Code
variable (A : Code K (d*b) w m) (X : ∀ i, V i → Symbol K d b w)
    (E : K ↪ Vec Bit L) (R : Reader (Index K d L) Z W)

set_option synthInstance.maxSize 8192

def work (N : ℕ) :=
  SAT.scan 1 0 p N (Fintype.card (Query K d w)) (Fintype.card (Replies p K m))
    (Fintype.card (Protocol.Node V (Bundle m L Z) (Bundle m L W) (Query K d w)))
    (Fintype.card (A.game X E R).UnitNode)

include A E R in
theorem sizes {N μ z : ℕ} (hp : 2 ≤ p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K)
    (hN : 0 < N) (hv : ∀ i, Fintype.card (V i) ≤ N) (hm : m ≤ μ*w)
    (hz : Fintype.card Z ≤ 2^z) :
    Fintype.card (Terminal p (Bundle m L W) (Query K d w)) ≤ 2^(p*w*loss d L μ z) ∧
    max (Fintype.card (A.game X E R).UnitNode) (A.work X E R N) ≤
      (N*2^(p*w*loss d L μ z))^201 := by
  let P := A.game X E R
  let v := Fintype.card (Protocol.Node V (Bundle m L Z) (Bundle m L W) (Query K d w))
  let t := Fintype.card (Terminal p (Bundle m L W) (Query K d w))
  let H := p*w*loss d L μ z
  let U := N*2^H
  have hu : 2^H ≤ U := Nat.le_mul_of_pos_left _ hN
  have hN' : N ≤ U := Nat.le_mul_of_pos_right _ (by positivity)
  have ha := A.laws X E R (by omega) hl hq
  have hW : Fintype.card W ≤ Fintype.card Z :=
    (R.size (fun _ => 0)).symm.trans_le (card_le_univ _)
  have hw : Fintype.card (Bundle m L W) ≤ Fintype.card (Bundle m L Z) := by
    rw [Fintype.card_fun,Fintype.card_fun]
    exact Nat.pow_le_pow_left hW _
  have hzpos := ha.pos.trans_le hw
  have hZ : Fintype.card (Bundle m L Z)^p ≤ 2^(z*(m*L*(8*L))*p) := by
    simp only [Bundle,CopiesAt,Request,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [pow_mul 2, pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hz _) _
  have hC : Fintype.card (Query K d w) ≤ 2^(L*w*d) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (encodable E) _) _
  have hb : 2*p + L*w*d + L*m*p + z*(m*L*(8*L))*p ≤ H :=
    exponent (by omega) A.positive hm
  have ht : t ≤ 2^H := by
    unfold t
    rw [Protocol.count_terminals]
    refine (Nat.mul_le_mul hC ((Nat.pow_le_pow_left hw p).trans hZ)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hA : Fintype.card (Replies p K m) ≤ U := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (encodable E) _) _).trans (le_trans ?_ hu)
    rw [← pow_mul 2,← pow_mul 2]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlow : 2*p+1 ≤ U :=
    (show 2*p < 2^(2*p) from Nat.lt_two_pow_self).trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans hu)
  have hU : 2 ≤ U := by omega
  have ht' : 3 ≤ t := by
    unfold t
    rw [Protocol.count_terminals]
    have hpow : 2^2 ≤ Fintype.card (Bundle m L W)^p :=
      (Nat.pow_le_pow_left ha.branching _).trans (Nat.pow_le_pow_right ha.pos hp)
    exact ((show 3 ≤ 2^2 by decide).trans hpow).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hv' : 3 ≤ v := ht'.trans (Fintype.card_le_of_injective _ P.graph.term.injective)
  have h₁ : v ≤ U^5 := by
    refine (Protocol.vertices_bound (W:=Bundle m L W) (C:=Query K d w) hv hzpos).trans
      (SAT.vertex_count hU hlow ?_ hN' (ht.trans hu))
    exact hZ.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hu)
  have h₂ : Fintype.card P.UnitNode ≤ U^50 := by
    refine (Protocol.bounded ha).2.1.trans ((Clique.port_size hv').trans ?_)
    exact (Nat.pow_le_pow_left h₁ 10).trans_eq (pow_mul _ 5 10).symm
  refine ⟨ht,max_le (h₂.trans (Nat.pow_le_pow_right (by omega) (by decide))) ?_⟩
  exact SAT.scan_le (P:=U) hU (Nat.one_le_pow _ _ (by omega)) (Nat.zero_le _) (by omega) hN'
    (hC.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans hu)) hA h₁ h₂

end Code
end DirectedSteiner.Fixed

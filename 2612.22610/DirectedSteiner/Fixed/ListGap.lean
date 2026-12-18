import DirectedSteiner.Fixed.Integers
import DirectedSteiner.Fixed.Syndrome
import DirectedSteiner.Fixed.Size

/-! Section 13 and Appendix C. Run the unit-graph reduction for each allowed
weight vector or carry sequence. The inspected outputs certify the
original equation with its weight or magnitude bounds. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

variable {K Z W : Type} [Field K] [Fintype K] [Fintype W] [DecidableEq W] [Fintype Z]
    {p d b w m L r s q : ℕ} {ρ : ℝ} (A : Code K (d*b) w m)
    (E : K ↪ Vec Bit L) (R : Reader (Index K d L) Z W)
    (hp : 0 < p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K)
    (hr : 0 ≤ ρ) (hg : 3*((p:ℝ)+1)*ρ < 2^w)

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2000000

include hl hq hr hg

theorem integer_gap {V : Fin p → Type} [∀ i, Fintype (V i)] [Fact q.Prime]
    (f : ZMod q →+* K) (hs : s ≤ b^d*w)
    {B : ℕ} (hb : 0 < B) (hprime : 4*p*B < q)
    (M : ℕ) (hm : 2*p*M < B^s) (x : ∀ i, V i → ℤ) (t : ℤ)
    (hx : ∀ i v, |x i v| ≤ (M:ℤ)) (ht : |t| ≤ (p:ℤ)*M) :
    let X := fun (a : Integer.Trial p s) (i : Fin p) (v : V i) =>
      pad f hs (Integer.vector B q hp (t + (p:ℤ)*M).toNat a i (x i v + M).toNat)
    let P := fun a => A.game (X a) E R
    ∀ D : (a : Integer.Trial p s) → Finset (P a).UnitEdge,
      (∀ a, (P a).unitGraph.Approx ρ (D a)) →
      ((∃ a, ((P a).inspect ((P a).denormalize (D a))).Nonempty) ↔
        ∃ v : History V, (∑ i, x i (v i)) = t) := by
  intro X P D hD
  refine (exists_congr fun a : Integer.Trial p s =>
    A.gap (D := D a) (X a) E R hp hl hq hr hg (hD a)).trans ?_
  rw [exists_comm]
  refine exists_congr fun v => ?_
  refine Iff.trans ?_ (Integer.integer_lists hp hb hprime M hm x t hx ht v).symm
  exact exists_congr fun a => pad_sum f hs fun i =>
    Integer.vector B q hp (t + (p:ℤ)*M).toNat a i (x i (v i) + M).toNat

theorem syndrome_gap (f : ZMod 2 →+* K) (hs : r ≤ b^d*w)
    (g : Fin s → Fin p) (v : ℕ) (Y : Fin s → Vec (ZMod 2) r) (t : Vec (ZMod 2) r) :
    let X := fun (u : Fin p → ℕ) (i : Fin p) (D : ↥(Syndrome.choices g u i)) =>
      pad f hs (Syndrome.entry Y t hp i D.val)
    let P := fun u => A.game (X u) E R
    ∀ D : (u : ↥(Syndrome.weights g v)) → Finset (P u.val).UnitEdge,
      (∀ u, (P u.val).unitGraph.Approx ρ (D u)) →
      ((∃ u : ↥(Syndrome.weights g v), ((P u.val).inspect ((P u.val).denormalize (D u))).Nonempty) ↔
        ∃ S : Finset (Fin s), S.card ≤ v ∧ (∑ j ∈ S, Y j) = t) := by
  intro X P D hD
  refine (exists_congr fun u : ↥(Syndrome.weights g v) =>
    A.gap (D := D u) (X u.val) E R hp hl hq hr hg (hD u)).trans ?_
  rw [Syndrome.decoding g hp v Y t]
  constructor
  · rintro ⟨u, z, hz⟩
    exact ⟨u.val, u.property, fun i => (z i).val, fun i => (z i).property,
      (pad_sum f hs (fun i => Syndrome.entry Y t hp i (z i).val)).mp hz⟩
  · rintro ⟨u, hu, z, hmem, hz⟩
    exact ⟨⟨u,hu⟩, fun i => ⟨z i,hmem i⟩,
      (pad_sum f hs (fun i => Syndrome.entry Y t hp i (z i))).mpr hz⟩

end DirectedSteiner.Fixed

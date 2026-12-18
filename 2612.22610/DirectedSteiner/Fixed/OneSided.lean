import DirectedSteiner.Fixed.ListGap

/-! Section 13 and Appendix C. One-sided recovery. Every inspected
output is valid even on a failed run. On positive inputs it suffices
that the solver succeed for a single fixed trial. -/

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

theorem integer_trial {V : Fin p → Type} [∀ i, Fintype (V i)] [Fact q.Prime]
    (f : ZMod q →+* K) (hs : s ≤ b^d*w)
    {B : ℕ} (hb : 0 < B) (hprime : 4*p*B < q)
    (M : ℕ) (hm : 2*p*M < B^s) (x : ∀ i, V i → ℤ) (t : ℤ)
    (hx : ∀ i v, |x i v| ≤ (M:ℤ)) (ht : |t| ≤ (p:ℤ)*M) :
    let X := fun (a : Integer.Trial p s) (i : Fin p) (v : V i) =>
      pad f hs (Integer.vector B q hp (t + (p:ℤ)*M).toNat a i (x i v + M).toNat)
    let P := fun a => A.game (X a) E R
    (∀ (a : Integer.Trial p s) (D : Finset (P a).UnitEdge),
      ∀ v ∈ (P a).inspect ((P a).denormalize D), (∑ i, x i (v i)) = t) ∧
    ((∃ v : History V, (∑ i, x i (v i)) = t) →
      ∃ a : Integer.Trial p s, ∀ D, (P a).unitGraph.Approx ρ D →
        ((P a).inspect ((P a).denormalize D)).Nonempty) := by
  intro X P
  have digits (a : Integer.Trial p s) (v : History V) :=
    pad_sum f hs fun i => Integer.vector B q hp (t + (p:ℤ)*M).toNat a i (x i (v i) + M).toNat
  constructor
  · intro a D v hv
    have witness := (Protocol.verified (P := P a) (A := (P a).denormalize D) (v := v) hv).1
    exact (Integer.integer_lists hp hb hprime M hm x t hx ht v).mpr ⟨a,(digits a v).mp witness⟩
  · rintro ⟨v,hv⟩
    obtain ⟨a,ha⟩ := (Integer.integer_lists hp hb hprime M hm x t hx ht v).mp hv
    exact ⟨a, fun D hD => (A.gap (D := D) (X a) E R hp hl hq hr hg hD).mpr
      ⟨v, (digits a v).mpr ha⟩⟩

theorem syndrome_trial (f : ZMod 2 →+* K) (hs : r ≤ b^d*w)
    (g : Fin s → Fin p) (v : ℕ) (Y : Fin s → Vec (ZMod 2) r) (t : Vec (ZMod 2) r) :
    let X := fun (u : Fin p → ℕ) (i : Fin p) (D : ↥(Syndrome.choices g u i)) =>
      pad f hs (Syndrome.entry Y t hp i D.val)
    let P := fun u => A.game (X u) E R
    (∀ (u : ↥(Syndrome.weights g v)) (D : Finset (P u.val).UnitEdge),
      ∀ z ∈ (P u.val).inspect ((P u.val).denormalize D),
        let S := univ.biUnion fun i => (z i).val
        S.card ≤ v ∧ (∑ j ∈ S, Y j) = t) ∧
    ((∃ S : Finset (Fin s), S.card ≤ v ∧ (∑ j ∈ S, Y j) = t) →
      ∃ u : ↥(Syndrome.weights g v), ∀ D, (P u.val).unitGraph.Approx ρ D →
        ((P u.val).inspect ((P u.val).denormalize D)).Nonempty) := by
  intro X P
  constructor
  · intro u D z hz S
    have witness := (Protocol.verified (P := P u.val) (A := (P u.val).denormalize D)
      (v := z) hz).1
    have hsum := (pad_sum f hs (fun i => Syndrome.entry Y t hp i (z i).val)).mp witness
    have ht : -t = t := funext fun j => ZMod.neg_eq_self_mod_two (t j)
    simp only [Syndrome.entry, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      add_eq_zero_iff_eq_neg, ht] at hsum
    have hpart (i : Fin p) : (z i).val ⊆ Syndrome.part g i ∧ (z i).val.card = u.val i :=
      mem_powersetCard.mp (z i).property
    have hd : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
        (fun i => (z i).val) := by
      intro i _ l _ hil
      apply disjoint_left.mpr
      intro j hi hl
      have hi' : g j = i := (mem_filter.mp ((hpart i).1 hi)).2
      have hl' : g j = l := (mem_filter.mp ((hpart l).1 hl)).2
      exact hil (hi'.symm.trans hl')
    refine ⟨?_, (sum_biUnion hd).trans hsum⟩
    unfold S
    rw [card_biUnion hd, sum_congr rfl (fun i _ => (hpart i).2)]
    exact (mem_filter.mp u.property).2
  · intro h
    obtain ⟨u,hu,z,hmem,hz⟩ := (Syndrome.decoding g hp v Y t).mp h
    refine ⟨⟨u,hu⟩, fun D hD => (A.gap (D := D) (X u) E R hp hl hq hr hg hD).mpr ?_⟩
    exact ⟨fun i => ⟨z i,hmem i⟩, (pad_sum f hs (fun i => Syndrome.entry Y t hp i (z i))).mpr hz⟩

end DirectedSteiner.Fixed

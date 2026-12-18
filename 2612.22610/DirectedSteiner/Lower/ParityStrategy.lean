import DirectedSteiner.Lower.RealTriangles

/-! A positive cylinder supplies a consistent choice for the next small set. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Cslib.Communication.Lifting

set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

variable {I : Type} [Fintype I] {p d n : ℕ}

private theorem fill_cylinder (S : Blocks I p d) (A : Finset I) (x : Models.Bits I)
    (h : 0 < mass S.D (Cylinder.mk A x True).mem)
    (B : Finset I) (size : A.card + B.card ≤ d / 2) :
    ∃ y : Models.Bits I, (∀ i ∈ A, y i = x i) ∧
      0 < mass S.D (Cylinder.mk (A ∪ B) y True).mem := by
  -- Add one coordinate at a time, retaining positive mass on the union.
  induction B using Finset.induction_on with
  | empty => exact ⟨x,fun _ _ => rfl,by rwa [union_empty]⟩
  | @insert i B hi ih =>
    rw [card_insert_of_notMem hi] at size
    obtain ⟨y,agree,pos⟩ := ih (by omega)
    rw [union_insert]
    by_cases hi' : i ∈ A ∪ B
    · rw [insert_eq_of_mem hi']
      exact ⟨y,agree,pos⟩
    let old := Cylinder.mk (A ∪ B) y True
    let child := fun a : ZMod 2 => Cylinder.mk (insert i (A ∪ B)) (Function.update y i a) True
    have incl {z : Models.Bits I} (hz : old.mem z) (a : ZMod 2) (he : z i = a) :
        (child a).mem z := by
      refine ⟨trivial,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · simpa [child] using he
      · have jne : j ≠ i := fun he => hi' (he ▸ hj)
        simpa [child,Function.update_of_ne jne] using hz.2 j hj
    have cover (z : Models.Bits I) (hz : old.mem z) :
        (child 0).mem z ∨ (child 1).mem z :=
      ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z i)).imp (incl hz 0) (incl hz 1)
    have hs : (A ∪ B).card + 1 ≤ d/2 := by
      have := card_union_le A B
      omega
    have hs' := (card_insert_le i (A ∪ B)).trans hs
    have good : ∃ a, 0 < mass S.D (child a).mem := by
      rcases descend S.density old (child 0) (child 1) hs hs' hs' cover pos with hz | ho
      · exact ⟨0,hz⟩
      · exact ⟨1,ho⟩
    obtain ⟨a,ha⟩ := good
    refine ⟨Function.update y i a,fun j hj => ?_,ha⟩
    have jne : j ≠ i := fun he => hi' (mem_union_left B (he ▸ hj))
    exact (Function.update_of_ne jne _ _).trans (agree j hj)

omit [Fintype I] in
private theorem restore_bits (e : I ↪ Fin n) (A : Finset (Fin n)) (x : Fin n → Bool)
    (y : Models.Bits I) (ha : ∀ j ∈ A.preimage e e.injective.injOn, y j = booleanBit (x (e j))) :
    ∃ t : Fin n → Bool, (fun j => booleanBit (t (e j))) = y ∧ ∀ i ∈ A, t i = x i := by
  let bit := fun j => decide (y j = 1)
  refine ⟨fun i => if i ∈ A then x i else Function.extend e bit x i,?_,
    fun _ h => ite_eq_left h⟩
  funext j
  dsimp only
  by_cases h : e j ∈ A
  · rw [ite_eq_left h]
    exact (ha j (mem_preimage.mpr h)).symm
  · rw [ite_eq_right h,e.injective.extend_apply]
    exact (by decide : ∀ v : ZMod 2, booleanBit (decide (v = 1)) = v) (y j)

theorem Blocks.strategy (S : Blocks I p d) (e : I ↪ Fin n) :
    Nonempty (Strategy (S.relation e) d) := by
  let pre := fun A : Finset (Fin n) => A.preimage e e.injective.injOn
  let bits := fun (x : Fin n → Bool) (j : I) => booleanBit (x (e j))
  let cyl := fun x A => Cylinder.mk (pre A) (bits x) True
  have bound (A : Finset (Fin n)) : (pre A).card ≤ A.card := by
    apply card_le_card_of_injOn e
    · exact fun _ h => mem_preimage.mp h
    · exact e.injective.injOn
  refine ⟨⟨fun x A => 0 < mass S.D (cyl x A).mem,?_,?_,?_⟩⟩
  · refine ⟨fun _ => false,?_⟩
    simp only [mass,DirectedSteiner.Lower.ind,cyl,pre,preimage_empty,Cylinder.mem,
      notMem_empty,false_implies,implies_true,true_and,ite_true,mul_one,S.density.norm]
    exact_mod_cast Fintype.card_pos
  · intro x A h hA B hB
    have ha := (bound A).trans hA
    have hb := (bound B).trans hB
    obtain ⟨y,agree,pos⟩ := fill_cylinder S (pre A) (bits x) h (pre B) (by omega)
    obtain ⟨t,ht,ht'⟩ := restore_bits e A x y agree
    refine ⟨t,?_,ht'⟩
    change 0 < mass S.D (Cylinder.mk (pre B) (fun j => booleanBit (t (e j))) True).mem
    rw [ht]
    have hu : (pre A ∪ pre B).card ≤ d/2 :=
      (card_union_le _ _).trans (by omega)
    exact pos.trans_le (mass_mono S.density (Cylinder.mk (pre A ∪ pre B) y True).reads
      (Cylinder.mk (pre B) y True).reads hu (by change (pre B).card ≤ d/2; omega)
      (fun _ hz => ⟨trivial,fun j hj => hz.2 j (mem_union_right _ hj)⟩))
  · intro x A h hA i
    have ha := (bound A).trans hA
    -- A positive cylinder cannot lie in a block of mass zero.
    have witness : ∃ y, (cyl x A).mem y ∧ ¬ S.bad i y := by
      by_contra! hn
      have zero := mass_mono S.density (cyl x A).reads (S.localBad i)
        (by change (pre A).card ≤ d/2; omega) (S.small i) hn
      exact h.not_ge (zero.trans_eq (S.zero i))
    obtain ⟨y,hy,good⟩ := witness
    obtain ⟨t,ht,ht'⟩ := restore_bits e A x y hy.2
    refine ⟨t,?_,ht'⟩
    rwa [Blocks.relation,ht]

theorem Blocks.lifted {W : Type} [Fintype W] {L : ℕ}
    (S : Blocks I p d) (hp : 0 < p) (hd : 1 ≤ d) (hu : d ≤ Fintype.card I)
    (hL : 1000 ≤ L) (hv : Fintype.card I ≤ 2^(L/1000))
    (G : Circuit (S.Tuple (2^L)) W)
    (hP : ∀ x, G.accepts (S.positive x)) (hQ : ∀ y, ¬ G.accepts (S.negative y)) :
    2^((L/1000)*d) < Fintype.card W := by
  let v := 2^(L/1000)
  have hv2 : 2 ≤ v := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ L/1000)
  obtain ⟨e⟩ : Nonempty (I ↪ Fin v) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hv)
  have logv : Nat.clog 2 v = L/1000 := Nat.clog_pow _ _ (by decide)
  have hm : 2^(1000*Nat.clog 2 v) ≤ 2^L := by
    rw [logv]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le L 1000)
  obtain ⟨T⟩ := S.circuit_dag e hm G hp hP hQ
  obtain ⟨U⟩ := S.strategy e
  have h := triangle_lower U hv2 hd (hu.trans hv) T
  rwa [logv] at h

end DirectedSteiner.Lower

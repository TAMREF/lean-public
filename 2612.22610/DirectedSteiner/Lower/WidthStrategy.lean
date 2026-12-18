import DirectedSteiner.Lower.WidthGame

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models Cslib.Communication.Lifting

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

variable {I B : Type} {R : B → Bits I → Prop} {w n : ℕ}

def encodedRelation (R : B → Bits I → Prop) (e : I ↪ Fin n) (x : Fin n → Bool) (b : B) :=
  R b (fun j => booleanBit (x (e j)))

private theorem losing_extension (A : Finset I) (x : Models.Bits I)
    (h : ¬ Wins R w (Cylinder.mk A x True))
    (B : Finset I) (size : A.card + B.card ≤ w) :
    ∃ y : Models.Bits I, (∀ i ∈ A, y i = x i) ∧
      ¬ Wins R w (Cylinder.mk (A ∪ B) y True) := by
  -- Add one coordinate at a time, preserving the absence of a winning tree.
  induction B using Finset.induction_on with
  | empty => exact ⟨x,fun _ _ => rfl,by rwa [union_empty]⟩
  | @insert i B hi ih =>
    rw [card_insert_of_notMem hi] at size
    obtain ⟨y,agree,loses⟩ := ih (by omega)
    rw [union_insert]
    by_cases hi' : i ∈ A ∪ B
    · rw [insert_eq_of_mem hi']
      exact ⟨y,agree,loses⟩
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
    have hs : old.fixed.card ≤ w :=
      (card_union_le A B).trans (by omega)
    have good : ∃ a, ¬ Wins R w (child a) := by
      by_contra! hall
      exact loses (Wins.fork hs cover (hall 0) (hall 1))
    obtain ⟨a,ha⟩ := good
    refine ⟨Function.update y i a,fun j hj => ?_,ha⟩
    have jne : j ≠ i := fun he => hi' (mem_union_left B (he ▸ hj))
    exact (Function.update_of_ne jne _ _).trans (agree j hj)

private theorem restore_assignment (e : I ↪ Fin n) (A : Finset (Fin n)) (x : Fin n → Bool)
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

theorem width_lt [Fintype I] (total : Total R) (hard : HardWidth I B R w) :
    w < Fintype.card I := by
  by_contra! hc
  have hroot := root_loses hard 0
  obtain ⟨y,_,h⟩ := losing_extension ∅ 0 hroot univ (by simpa using hc)
  rw [empty_union] at h
  obtain ⟨b,hb⟩ := total y
  apply h
  refine Wins.leaf (by simpa using hc) b ?_
  intro x hx
  have he : x = y := funext fun i => hx.2 i (mem_univ _)
  exact he.symm ▸ hb

theorem width_strategy (e : I ↪ Fin n) (hard : HardWidth I B R w) :
    Nonempty (Strategy (encodedRelation R e) w) := by
  let pre := fun A : Finset (Fin n) => A.preimage e e.injective.injOn
  let bits := fun (x : Fin n → Bool) (j : I) => booleanBit (x (e j))
  let cyl := fun x A => Cylinder.mk (pre A) (bits x) True
  have bound (A : Finset (Fin n)) : (pre A).card ≤ A.card := by
    apply card_le_card_of_injOn e
    · exact fun _ h => mem_preimage.mp h
    · exact e.injective.injOn
  refine ⟨⟨fun x A => ¬ Wins R w (cyl x A),?_,?_,?_⟩⟩
  · refine ⟨fun _ => false,?_⟩
    simp only [cyl,pre,preimage_empty]
    exact root_loses hard _
  · intro x A h hA J hJ
    have ha := (bound A).trans hA
    have hj := (bound J).trans hJ
    have hs : (pre A).card + (pre J).card ≤ w := by omega
    obtain ⟨y,agree,loses⟩ := losing_extension (pre A) (bits x) h (pre J) hs
    obtain ⟨t,ht,ht'⟩ := restore_assignment e A x y agree
    refine ⟨t,?_,ht'⟩
    change ¬ Wins R w (Cylinder.mk (pre J) (fun j => booleanBit (t (e j))) True)
    rw [ht]
    intro wins
    -- A winning tree on J would also cover the smaller cylinder on A ∪ J.
    apply loses
    refine Wins.fork ((card_union_le _ _).trans hs) ?_ wins wins
    exact fun _ hz => Or.inl ⟨trivial,fun j hj => hz.2 j (mem_union_right _ hj)⟩
  · intro x A h hA b
    have ha := (bound A).trans hA
    have witness : ∃ y, (cyl x A).mem y ∧ ¬ R b y := by
      by_contra! hn
      exact h (Wins.leaf (by change (pre A).card ≤ w; omega) b hn)
    obtain ⟨y,hy,good⟩ := witness
    obtain ⟨t,ht,ht'⟩ := restore_assignment e A x y hy.2
    refine ⟨t,?_,ht'⟩
    rwa [encodedRelation,ht]

end DirectedSteiner.Lower

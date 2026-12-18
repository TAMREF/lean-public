import DirectedSteiner.Lifting.Lifting
import DirectedSteiner.Lower.Circuits

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Cslib.Communication.Lifting

set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

def booleanBit (x : Bool) : ZMod 2 := if x then 1 else 0

def Blocks.relation {I : Type} [Fintype I] {p d n : ℕ} (S : Blocks I p d)
    (e : I ↪ Fin n) (x : Fin n → Bool) (i : Fin p) :=
  S.bad i (fun j => booleanBit (x (e j)))

private theorem topological {W : Type} [Fintype W] (h : W → ℕ) :
    ∃ idx : W ≃ Fin (Fintype.card W), ∀ u v, h u < h v → idx u < idx v := by
  let key : W → ℕ ×ₗ Fin (Fintype.card W) := fun w => toLex (h w,Fintype.equivFin W w)
  have inj : Function.Injective key :=
    fun _ _ he => (Fintype.equivFin W).injective (congrArg (fun p => (ofLex p).2) he)
  let _ := LinearOrder.lift' key inj
  let pos := (Fintype.orderIsoFinOfCardEq W rfl).symm
  refine ⟨pos.toEquiv,fun u v huv => pos.strictMono ?_⟩
  change key u < key v
  exact Prod.Lex.lt_iff.mpr (Or.inl huv)

private theorem integer_weights {X Y : Type} [Fintype X] (f : X → ℝ) (g : Y → ℝ) :
    ∃ (a : X → ℤ) (b : Y → ℤ), ∀ x y, a x < b y ↔ f x > g y := by
  let above := fun t : ℝ => univ.filter fun x => t < f x
  have reverse {r t : ℝ} (h : r ≤ t) : above t ⊆ above r :=
    fun x hx => mem_filter.mpr ⟨mem_univ x,h.trans_lt (mem_filter.mp hx).2⟩
  refine ⟨fun x => (above (f x)).card,fun y => (above (g y)).card,fun x y => ?_⟩
  rw [Int.ofNat_lt]
  constructor
  · intro h
    exact lt_of_not_ge fun he => h.not_ge (card_le_card (reverse he))
  · intro h
    apply card_lt_card
    exact (ssubset_iff_of_subset (reverse h.le)).mpr
      ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,fun hx => lt_irrefl _ (mem_filter.mp hx).2⟩

theorem real_triangles {X Y W O : Type} [Fintype X] [Fintype Y] [Fintype W]
    (R : X → Y → O → Prop) (f : W → X → ℝ) (g : W → Y → ℝ)
    (H : Search (X × Y) O W (fun o z => R z.1 z.2 o) (fun w z => f w z.1 > g w z.2)) :
    Nonempty (TriangleDag R (Fintype.card W)) := by
  obtain ⟨idx,hidx⟩ := topological H.height
  choose a b eq using fun w => integer_weights (f w) (g w)
  refine ⟨⟨fun i => a (idx.symm i),fun i => b (idx.symm i),idx H.root,?_,?_⟩⟩
  · intro x y
    rw [idx.symm_apply_apply,eq]
    exact H.full (x,y)
  · intro i
    rcases H.step (idx.symm i) with ⟨o,ho⟩ | ⟨u,v,hu,hv,cover⟩
    · exact Or.inl ⟨o,fun x y h => ho (x,y) ((eq _ x y).mp h)⟩
    · have iu : idx u < i := (hidx _ _ hu).trans_eq (idx.apply_symm_apply i)
      have iv : idx v < i := (hidx _ _ hv).trans_eq (idx.apply_symm_apply i)
      refine Or.inr ⟨⟨_,Fin.lt_def.mp iu⟩,⟨_,Fin.lt_def.mp iv⟩,fun x y h => ?_⟩
      change a (idx.symm (idx u)) x < b (idx.symm (idx u)) y ∨
        a (idx.symm (idx v)) x < b (idx.symm (idx v)) y
      rw [idx.symm_apply_apply,idx.symm_apply_apply,eq,eq]
      exact cover (x,y) ((eq _ x y).mp h)

theorem Blocks.circuit_dag {I W : Type} [Fintype I] [Fintype W] {p d n m N : ℕ}
    (S : Blocks I p d) (e : I ↪ Fin n) (hm : m ≤ N)
    (G : Circuit (S.Tuple N) W) (hp : 0 < p)
    (hP : ∀ x, G.accepts (S.positive x)) (hQ : ∀ y, ¬ G.accepts (S.negative y)) :
    Nonempty (TriangleDag (lift (m := m) (S.relation e)) (Fintype.card W)) := by
  let cast := Fin.castLE hm
  have inj : Function.Injective cast := Fin.castLE_injective hm
  let X := fun (x : Fin n → Fin m) (j : I) => cast (x (e j))
  let Y := fun (y : Fin n → Fin m → Bool) (j : I) =>
    Function.extend cast (fun a => booleanBit (y (e j) a)) 0
  refine real_triangles _ (fun w x => G.val w (S.positive (X x)))
    (fun w y => G.val w (S.negative (Y y)))
    (G.triangles hp (fun x => S.positive (X x)) (fun y => S.negative (Y y))
      (fun _ => hP _) (fun _ => hQ _) _ ?_)
  intro i a x y ha hb
  have eq : a = S.history (X x) i := not_not.mp ha
  subst a
  have bits : readTable (X x) (Y y) = fun j => booleanBit (y (e j) (x (e j))) :=
    funext fun j => inj.extend_apply (fun a => booleanBit (y (e j) a)) 0 (x (e j))
  have bad := (S.selected _ _ _).mp hb
  rw [bits] at bad
  exact bad

end DirectedSteiner.Lower

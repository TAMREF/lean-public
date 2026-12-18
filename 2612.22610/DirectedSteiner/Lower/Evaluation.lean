import DirectedSteiner.Lower.LinearMoments
import DirectedSteiner.Lower.MomentSystem

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

omit [Fintype X] [Fintype T] in
private theorem eval_union (a : Var X T → Bool) (A B : Finset (Var X T)) :
    Eval a (A ∪ B) = Eval a A * Eval a B := by
  simp only [Eval,point,prod_ite_zero,prod_const_one]
  have h : (∀ v ∈ A ∪ B, a v = true) ↔ (∀ v ∈ A, a v = true) ∧ (∀ v ∈ B, a v = true) :=
    ⟨fun f => ⟨fun v hv => f v (mem_union_left _ hv),fun v hv => f v (mem_union_right _ hv)⟩,
      fun h v hv => (mem_union.mp hv).elim (h.1 v) (h.2 v)⟩
  simp only [h]
  split_ifs <;> norm_num <;> tauto

omit [Fintype X] [Fintype T] in
private theorem eval_pos (a : Var X T → Bool) (A : Finset (Var X T)) :
    positive (Eval a) A = Eval a A • point a := by
  funext v
  cases v with
  | none => simp [positive,point]
  | some v =>
    have h : insert v A = {v} ∪ A := by simp
    rw [positive,h,eval_union,Pi.smul_apply,smul_eq_mul,mul_comm]
    simp [Eval]

omit [Fintype X] [Fintype T] in
private theorem eval_literal (a : Var X T → Bool) (A B : Finset (Var X T)) :
    literal (Eval a) A B =
      (Eval a A * ∏ v ∈ B, (1 + -point a (some v))) • point a := by
  funext v
  rw [prod_one_add,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  apply sum_congr rfl
  intro C _
  rw [eval_pos,Pi.smul_apply,smul_eq_mul,eval_union,prod_neg]
  unfold Eval
  ring

omit [Fintype T] in
private theorem affine_scale (c : ℝ) (a : Var X T → Bool) (r : Row X T) :
    affine G (c • point a) r = c * affine G (point a) r := by
  obtain ⟨L,hL⟩ := affine_linear G
  rw [← hL,map_smul,Pi.smul_apply,smul_eq_mul,hL]

omit [Fintype X] [Fintype T] in
private theorem local_psd {n R : Type} [Fintype n] [Fintype R] [DecidableEq R]
    (M : R → Mat n) (h : ∀ r, (M r).PosSemidef) : (blockDiagonal M).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨isHermitian_blockDiagonal_iff.mpr (fun t => (h t).1), fun x => ?_⟩
  have step (i : n) (t : R) :
      (blockDiagonal M *ᵥ x) (i,t) = (M t *ᵥ fun j => x (j,t)) i := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]
  rw [star_trivial,dotProduct,Fintype.sum_prod_type_right]
  apply sum_nonneg
  intro t _
  simp only [step]
  exact Cone.qpos (h t) (fun i => x (i,t))

private theorem lifted_row {d : ℕ} {y : Moments X T} (h : SA G d y ∨ SOS G d y)
    (A : Finset (Var X T)) (ha : A.card ≤ d) (r : Row X T) :
    0 ≤ affine G (positive y A) r := by
  rcases h with h|h
  · have hh := h.2 (r,⟨A,ha⟩,⟨∅,by simp⟩)
    have he : literal y A ∅ = positive y A := by funext v; simp [literal]
    simpa only [sherali,card_empty,add_zero,ite_eq_left ha,he,Pi.zero_apply] using hh
  · let i : Mono (Var X T) d := ⟨A,ha⟩
    have hh := Cone.qpos h.2 (Pi.single (i,r) 1)
    rw [Cone.q,single_one_dotProduct,mulVec_single_one] at hh
    change 0 ≤ lasserre G d y (i,r) (i,r) at hh
    simpa only [lasserre,blockDiagonal_apply_eq,localizer,of_apply,union_self] using hh

theorem evaluation {a : Var X T → Bool} (h : feasible G a) (d : ℕ) :
    SA G d (Eval a) ∧ SOS G d (Eval a) := by
  have unit : Eval a ∅ = 1 := by simp [Eval]
  refine ⟨⟨unit,?_⟩,⟨unit,?_⟩⟩
  · intro i
    change 0 ≤ sherali G d (Eval a) i
    unfold sherali
    split
    · rw [eval_literal,affine_scale]
      apply mul_nonneg _ (h i.1)
      apply mul_nonneg
      · exact prod_nonneg fun v _ => by simp only [point]; split <;> norm_num
      · apply prod_nonneg
        intro v _
        simp only [point]
        split <;> norm_num
    · exact le_rfl
  · unfold lasserre
    let _ : DecidableEq (Bool × Var X T ⊕ T × X × X ⊕ X ⊕ Bool × T × X) :=
      fun _ _ => Classical.propDecidable _
    apply local_psd
    intro r
    let z := fun A : Mono (Var X T) d => Eval a A.val
    have he : localizer G d (Eval a) r = affine G (point a) r • vecMulVec z (star z) := by
      ext A B
      simp only [localizer,of_apply,eval_pos,affine_scale,eval_union,Matrix.smul_apply,
        smul_eq_mul,vecMulVec_apply,star_trivial,z]
      ring
    rw [he]
    exact (posSemidef_vecMulVec_self_star z).smul (h r)

theorem lifted_moments {d : ℕ} (hd : G.height+1 ≤ d)
    {y : Moments X T} (h : SA G d y ∨ SOS G d y)
    (hh : 0 < G.height) (t : T) : Lifted G t (mixed y t) := by
  have unit : y ∅ = 1 := h.elim And.left And.left
  let M := fun A B : Arcs X =>
    (A.image fun e => ((none : Option T),e)) ∪ (B.image fun e => (some t,e))
  let u (A B : Arcs X) := positive y (M A B)
  have yu (A B : Arcs X) : u A B none = mixed y t A B := rfl
  have yx (A B : Arcs X) (e : X × X) :
      u A B (some (none,e)) = mixed y t (insert e A) B := by
    simp only [u,M,positive,mixed,image_insert,insert_union]
  have yf (A B : Arcs X) (e : X × X) :
      u A B (some (some t,e)) = mixed y t A (insert e B) := by
    simp only [u,M,positive,mixed,image_insert,union_insert]
  have row (A B : Arcs X) (hab : A.card + B.card ≤ G.height+1) (r : Row X T) :
      0 ≤ affine G (u A B) r := by
    apply lifted_row h
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      (hab.trans hd))
  have balance (B : Arcs X) (hb : B.card ≤ G.height) (v : X) :
      (∑ e ∈ outgoing G v, mixed y t ∅ (insert e B)) -
      (∑ e ∈ incoming G v, mixed y t ∅ (insert e B)) -
      (if v = G.root then mixed y t ∅ B else 0) +
      (if v = G.term t then mixed y t ∅ B else 0) = 0 := by
    have hlen : (∅ : Arcs X).card+B.card ≤ G.height+1 := by rw [card_empty]; omega
    have hp := row ∅ B hlen (.inr (.inr (.inr (.inr (true,t,v)))))
    have hn := row ∅ B hlen (.inr (.inr (.inr (.inr (false,t,v)))))
    simp only [affine,ite_true,Bool.false_eq_true,ite_false,yf,yu] at hp hn
    exact le_antisymm (neg_nonneg.mp hn) hp
  have hunit : mixed y t ∅ ∅ = 1 := by simp [mixed,unit]
  refine ⟨hunit,?_,?_,?_,?_,?_,?_⟩
  · intro A B hab
    exact row A B hab (.inl ())
  · intro A B hab e _
    have hh' := row A B (by omega) (.inr (.inr (.inl (t,e))))
    simpa only [affine,yx,yf,sub_nonneg] using hh'
  · intro A B hab e _
    have hh' := row A B (by omega) (.inr (.inl (false,none,e)))
    simpa only [affine,Bool.false_eq_true,ite_false,yx,yu,sub_nonneg] using hh'
  · intro A B hab v _
    have hh' := row A B (by omega) (.inr (.inr (.inr (.inl v))))
    simpa only [affine,yx,yu,sub_nonneg] using hh'
  · have no : incoming G G.root = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hv : e.2 = G.root := (mem_filter.mp he).2
      have hup : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp (mem_filter.mp he).1)
      rw [hv,G.start] at hup
      omega
    have ne : G.root ≠ G.term t := by
      intro he
      have h' := G.start
      rw [he,G.finish] at h'
      omega
    simpa [no,ne,hunit,sub_eq_zero] using balance ∅ (by simp) G.root
  · intro B hb v hv ht
    simpa [hv,ht,sub_eq_zero] using balance B hb v

end DirectedSteiner.Lower.Flow

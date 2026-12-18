import DirectedSteiner.Fixed.Triangular
import DirectedSteiner.Fixed.Pivots

/-! The support of a nonzero evaluation contains an independent
family of products. Restriction to any chosen places preserves
the upper bound on the number of zeros. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian

variable {K : Type} [Field K] [Fintype K] {p q e m u : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

omit [Fintype K] in
private theorem support_size {T J : Type} [Fintype T] [Fintype J]
    (v : T → K) (g : J → T → K) (h : LinearIndependent K (fun j => v * g j)) :
    Fintype.card J ≤ (univ.filter fun t => ¬ v t = 0).card := by
  let A := univ.filter fun t => ¬ v t = 0
  let y : J → ↥A → K := fun j t => (v*g j) t.val
  have hy : LinearIndependent K y := by
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro a ha
    apply h
    funext t
    by_cases ht : v t = 0
    · simp [Finset.sum_apply,ht]
    · have hmem : t ∈ A := mem_filter.mpr ⟨mem_univ _,ht⟩
      simpa only [Finset.sum_apply,Pi.smul_apply,y,Pi.zero_apply] using congrFun ha ⟨t,hmem⟩
  have hb := hy.fintype_card_le_finrank
  rwa [Module.finrank_pi,Fintype.card_coe] at hb

theorem divisor [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) {f : Form K q}
    (hf : f ∈ pole K q u) (hn : f ≠ 0) (places : Fin m ↪ Point K q) :
    (zeros (evaluate K q f ∘ places)).card ≤ u := by
  obtain ⟨i,hi,hm⟩ := exists_max_image f.support wt (Finsupp.support_nonempty_iff.mpr hn)
  have hu : wt i ≤ u := (Finsupp.mem_supported K f).mp hf hi
  choose j hj using fun k : ↥(pivots i) => (mem_filter.mp k.property).2
  let x := evaluate K q f
  have hsize := support_size x (fun k => ev (j k)) (triangular hp hq he hK i hi hm _ j hj)
  rw [Fintype.card_coe] at hsize
  have hpart := card_filter_add_card_filter_not (s:=univ) (fun t => x t = 0)
  rw [card_univ,points hp hq he hK] at hpart
  have hzero : (zeros (evaluate K q f ∘ places)).card ≤ (univ.filter fun t => x t = 0).card := by
    exact card_le_card_of_injOn places (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
      places.injective.injOn
  have := pivot_count i
  omega

theorem at_places [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) (places : Fin m ↪ Point K q) :
    ∃ S : Spaces K (q^2) m, ∀ v, ∀ y : Vec K m,
      y ∈ (S.pole v).map S.eval ↔ ∃ f ∈ pole K q v, y = evaluate K q f ∘ places := by
  have hq' : 2 ≤ q := hq.symm ▸ hp.two_le.trans (Nat.le_self_pow he.ne' p)
  let E := (LinearMap.funLeft K K places).comp (evaluate K q)
  let S : Spaces K (q^2) m := {
    F := Form K q
    add := inferInstance
    modK := inferInstance
    pole := pole K q
    finite := finite K q
    rr := dimension K hq'
    eval := E
    constants := by
      obtain ⟨x,hx,ex⟩ := constants (K:=K) hq'
      refine ⟨x,hx,?_⟩
      change evaluate K q x ∘ places = _
      rw [ex]; rfl
    nested := nested K q
    products := by
      rintro u v _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,ez⟩ := products (K:=K) hq' (u:=u) (v:=v)
        (x:=evaluate K q x) (y:=evaluate K q y) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      refine ⟨z,hz,?_⟩
      change evaluate K q z ∘ places = _
      rw [ez]; rfl
    divisor := fun {_ _} hf hn => divisor hp hq he hK hf hn places }
  exact ⟨S,fun _ _ => ⟨fun ⟨x,hx,ex⟩ => ⟨x,hx,ex.symm⟩,fun ⟨x,hx,ex⟩ => ⟨x,hx,ex.symm⟩⟩⟩

theorem base_level [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) (hm : m ≤ (q-1)*q^2) :
    Nonempty (Spaces K (q^2) m) := by
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Point K q) := by
    rw [Fintype.card_fin,points hp hq he hK,pow_succ' q 2]
    exact hm.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  obtain ⟨S,_⟩ := at_places hp hq he hK (Classical.choice (Function.Embedding.nonempty_of_card_le hcard))
  exact ⟨S⟩

theorem product_code [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) {D w : ℕ} (hd : 8*(D+1) ≤ q-1)
    (hw : 0 < w) (hsmall : w ≤ q^2) :
    ∃ m, w ≤ m ∧ m ≤ q^3*w ∧ Nonempty (Code K D w m) := by
  let m := (q-1)*q^2
  obtain ⟨S⟩ := base_level hp hq he hK (m:=m) le_rfl
  refine ⟨m,hsmall.trans (Nat.le_mul_of_pos_left _ (by omega)),?_,⟨S.code hw ?_⟩⟩
  · apply le_trans _ (Nat.le_mul_of_pos_right _ hw)
    rw [pow_succ' q 2]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  · exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (D+1) (show w + q^2 ≤ 2*q^2 by omega))).trans
      ((show 4*((D+1)*(2*q^2)) = 8*(D+1)*q^2 by ring).trans_le (Nat.mul_le_mul_right _ hd))

end DirectedSteiner.Fixed.Hermitian

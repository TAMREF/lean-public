import DirectedSteiner.Lower.FlatSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {A I K : Type} [Field K] {g : I → A → K}

theorem deg_mono (h : m ≤ n) : degSpace g m ≤ degSpace g n := by
  apply Submodule.span_mono
  rintro f ⟨k,hk,t,he⟩
  exact ⟨k,hk.trans h,t,he⟩

theorem deg_const (k : K) : (fun _ : A => k) ∈ degSpace g d := by
  have hone : (fun _ : A => (1:K)) ∈ degSpace g d := by
    apply Submodule.subset_span
    exact ⟨0,Nat.zero_le _,Fin.elim0,by funext x; simp⟩
  have he : (fun _ : A => k) = k • (fun _ : A => (1:K)) := by
    funext x
    simp
  rw [he]
  exact (degSpace g d).smul_mem _ hone

theorem deg_var (i : I) : g i ∈ degSpace g 1 := by
  apply Submodule.subset_span
  exact ⟨1,le_rfl,fun _ => i,by funext x; rw [Fin.prod_univ_one]⟩

theorem deg_mul {f u : A → K} (hf : f ∈ degSpace g m) (hu : u ∈ degSpace g n) :
    (fun x => f x * u x) ∈ degSpace g (m+n) := by
  unfold degSpace at hf hu
  refine Submodule.span_induction₂ (p:=fun f u _ _ => f * u ∈ degSpace g (m+n))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hu
  · rintro f u ⟨j,hj,s,rfl⟩ ⟨k,hk,t,rfl⟩
    apply Submodule.subset_span
    refine ⟨j+k,Nat.add_le_add hj hk,Fin.append s t,?_⟩
    funext x
    rw [Pi.mul_apply,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  · intro y _
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro r x y _ _ h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ h
  · intro r x y _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ h

theorem deg_eval (P : K[X]) {u : A → K} (hu : u ∈ degSpace g 1) :
    (fun x => P.eval (u x)) ∈ degSpace g P.natDegree := by
  have hp (i : ℕ) : (fun x => u x ^ i) ∈ degSpace g i := by
    induction i with
    | zero => simpa only [pow_zero] using deg_const (g:=g) (d:=0) 1
    | succ i ih => simpa only [pow_succ] using deg_mul ih hu
  have he : (fun x => P.eval (u x)) =
      ∑ i ∈ range (P.natDegree + 1), P.coeff i • (fun x => u x ^ i) := by
    funext x
    rw [Finset.sum_apply,eval_eq_sum_range]
    simp only [Pi.smul_apply,smul_eq_mul]
  rw [he]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (deg_mono (Nat.le_of_lt_succ (mem_range.mp hi)) (hp i))

theorem flat_degree {q : ℕ → K[X]} (h : Corrections q) {y : Fin m → A → K}
    (hy : ∀ i, y i ∈ degSpace g 1) (d : ℕ) :
    (fun x => flat q m d (fun i => y i x)) ∈ degSpace g (m+2*d) := by
  induction m generalizing d with
  | zero =>
    simp only [flat]
    exact deg_const _
  | succ m ih =>
    let z (i : Fin m) := y i.succ
    have he : (fun x => flat q (m+1) d (fun i => y i x)) =
        ∑ j ∈ range (d+1), fun x => (q j).eval (y 0 x) * flat q m (d-j) (fun i => z i x) := by
      funext x
      rw [Finset.sum_apply,flat]
    rw [he]
    apply Submodule.sum_mem
    intro j hj
    have hl := mem_range.mp hj
    have hp := deg_eval (q j) (hy 0)
    have ht := ih (y:=z) (fun i => hy i.succ) (d-j)
    exact deg_mono (by have := h.1 j; omega) (deg_mul hp ht)

end DirectedSteiner.Fixed.Odd.Construction

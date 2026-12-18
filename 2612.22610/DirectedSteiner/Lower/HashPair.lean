import DirectedSteiner.Lower.FiberSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable [NeZero m]

private theorem fiber_count {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [AddGroup I] [AddGroup J] (f : I → J)
    (ha : ∀ i k, f (i+k) = f i + f k) (hs : Function.Surjective f) (r : J) :
    (∑ i, if f i = r then (1:ℤ) else 0) * Fintype.card J = Fintype.card I := by
  have eq (t : J) : (∑ i, if f i = r then (1:ℤ) else 0) =
      ∑ i, if f i = t then (1:ℤ) else 0 := by
    obtain ⟨k,hk⟩ := hs (-r + t)
    have ht : r + f k = t := by rw [hk,← add_assoc,add_neg_cancel,zero_add]
    refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => ?_
    have iff : f (i+k) = t ↔ f i = r := by rw [ha,← ht,add_left_inj]
    change _ = if f (i+k) = t then _ else _
    simp only [iff]
  calc
    _ = ∑ _ : J, ∑ i, if f i = r then (1:ℤ) else 0 := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = ∑ t : J, ∑ i, if f i = t then (1:ℤ) else 0 := sum_congr rfl (fun t _ => eq t)
    _ = _ := by rw [sum_comm]; simp

omit [NeZero m] in
private theorem hash_add (x : Cube b) (w v : Key b m) :
    hash (w+v) x = hash w x + hash v x := by
  have he (i : Fin b) : (if x i then w.2 i + v.2 i else 0) =
      (if x i then w.2 i else 0) + (if x i then v.2 i else 0) := by split <;> simp
  simp only [hash,Prod.fst_add,Prod.snd_add,Pi.add_apply,he,sum_add_distrib]
  exact add_add_add_comm ..

omit [NeZero m] in
private theorem hash_coord (x : Cube b) (i : Fin b) (a z : ZMod m) :
    hash (a,Pi.single i z) x = a + (if x i then z else 0) := by
  unfold hash
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

omit [NeZero m] in
private theorem pair_onto {x y : Cube b} (h : x ≠ y) :
    Function.Surjective (fun w : Key b m => (hash w x,hash w y)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rintro ⟨r,t⟩
  cases hx : x i <;> cases hy : y i
  · exact (hi (hx.trans hy.symm)).elim
  · exact ⟨(r,Pi.single i (t-r)),by simp [hash_coord,hx,hy]⟩
  · exact ⟨(t,Pi.single i (r-t)),by simp [hash_coord,hx,hy]⟩
  · exact (hi (hx.trans hy.symm)).elim

theorem hash_single (x : Cube b) (r : ZMod m) :
    (∑ w : Key b m, if hash w x = r then (1:ℤ) else 0) * m = Fintype.card (Key b m) := by
  have hs : Function.Surjective (fun w : Key b m => hash w x) :=
    fun t => ⟨(t,0),by simp [hash]⟩
  simpa only [ZMod.card] using fiber_count _ (hash_add x) hs r

theorem hash_pair {x y : Cube b} (h : x ≠ y) (r t : ZMod m) :
    (∑ w : Key b m, if hash w x = r ∧ hash w y = t then (1:ℤ) else 0) * m^2 =
      Fintype.card (Key b m) := by
  have ha (w v : Key b m) :
      (hash (w+v) x,hash (w+v) y) = (hash w x,hash w y) + (hash v x,hash v y) :=
    Prod.ext (hash_add x w v) (hash_add y w v)
  simpa only [Prod.mk.injEq,Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two] using
    fiber_count (fun w : Key b m => (hash w x,hash w y)) ha (pair_onto h) (r,t)

end DirectedSteiner.Fixed.Odd.Construction

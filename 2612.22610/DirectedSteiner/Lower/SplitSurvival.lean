import DirectedSteiner.Lower.RapidSupply

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Splitting

variable {p : ℕ}

abbrev Lists (V : Fin p → Type) (A : Type) := ∀ i, V i → A

def successful (V : Fin p → Type) [∀ i, Fintype (V i)] (A : Type) [Fintype A]
    [AddCommGroup A] :=
  univ.filter fun Y : Lists V A => ∃ v : ∀ i, V i, ∑ i, Y i (v i) = 0

set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

private theorem count_zero {G H : Type} [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    (∑ x, if f x = 0 then (1:ℕ) else 0) * Fintype.card H = Fintype.card G := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  have hc : Fintype.card f.ker = (univ.filter fun x => f x = 0).card := by
    rw [Fintype.card_subtype]
    congr 1
  rw [hc,card_filter] at h
  exact h

private theorem one_hit (hp : 0 < p) {V : Fin p → Type} [∀ i, Fintype (V i)]
    (A : Type) [Fintype A] [AddCommGroup A] (v : ∀ i, V i) :
    (∑ Y : Lists V A, if (∑ i, Y i (v i)) = 0 then (1:ℕ) else 0) * Fintype.card A =
      Fintype.card (Lists V A) := by
  let f : Lists V A →+ A :=
    { toFun := fun Y => ∑ i, Y i (v i)
      map_zero' := by simp
      map_add' := by intro a b; simp [sum_add_distrib] }
  refine count_zero f ?_
  intro z
  let j : Fin p := ⟨0,hp⟩
  let Y : Lists V A := Pi.single j (fun _ => z)
  refine ⟨Y,?_⟩
  change (∑ i, Y i (v i)) = _
  rw [Fintype.sum_eq_single j]
  · simp [Y]
  · intro i hi
    simp [Y, Pi.single_eq_of_ne hi]

private theorem two_hits {V : Fin p → Type} [∀ i, Fintype (V i)]
    (A : Type) [Fintype A] [AddCommGroup A] (v w : ∀ i, V i) (h : v ≠ w) :
    (∑ Y : Lists V A, (if (∑ i, Y i (v i)) = 0 then (1:ℕ) else 0) *
      (if (∑ i, Y i (w i)) = 0 then 1 else 0)) * (Fintype.card A)^2 =
      Fintype.card (Lists V A) := by
  let f : Lists V A →+ A × A :=
    { toFun := fun Y => (∑ i, Y i (v i),∑ i, Y i (w i))
      map_zero' := by ext <;> simp
      map_add' := by intro a b; ext <;> simp [sum_add_distrib] }
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    let Y : Lists V A := Pi.single j (fun i => if w j = i then b else a)
    refine ⟨Y,Prod.ext ?_ ?_⟩
    · change (∑ i, Y i (v i)) = a
      rw [Fintype.sum_eq_single j]
      · simp [Y,Ne.symm hj]
      · intro i hi
        simp [Y, Pi.single_eq_of_ne hi]
    · change (∑ i, Y i (w i)) = b
      rw [Fintype.sum_eq_single j]
      · simp [Y]
      · intro i hi
        simp [Y, Pi.single_eq_of_ne hi]
  have hc := count_zero f onto
  rw [Fintype.card_prod,← sq] at hc
  refine Eq.trans ?_ hc
  congr 1
  apply sum_congr rfl
  intro Y _
  have he : f Y = 0 ↔ (∑ i, Y i (v i)) = 0 ∧ (∑ i, Y i (w i)) = 0 :=
    ⟨fun eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩, fun ⟨a,b⟩ => Prod.ext a b⟩
  by_cases hv : (∑ i, Y i (v i)) = 0 <;> simp [he,hv]

private theorem pair_count {I D : Type} [Fintype I] [Fintype D] {n : ℕ}
    (Z : D → I → ℕ) (hz : ∀ y i, Z y i * Z y i = Z y i)
    (h₁ : ∀ i, (∑ y, Z y i)*n = Fintype.card D)
    (h₂ : ∀ i j, i ≠ j → (∑ y, Z y i * Z y j)*n^2 = Fintype.card D) :
    (∑ y, (∑ i, Z y i)^2)*n^2 ≤ Fintype.card D * Fintype.card I * (n + Fintype.card I) := by
  have hpair (i j : I) : (∑ y, Z y i * Z y j)*n^2 ≤
      (if i = j then Fintype.card D * n else 0) + Fintype.card D := by
    by_cases h : i = j
    · subst j
      simp only [hz,ite_true,sq,← mul_assoc,h₁]
      exact Nat.le_add_right _ _
    · simp [h,h₂ i j h]
  have hs (i : I) :
      (∑ j, (∑ y, Z y i * Z y j)*n^2) ≤ Fintype.card D * (n + Fintype.card I) := by
    apply (sum_le_sum (s:=univ) (fun j _ => hpair i j)).trans
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i),sum_const,
      card_univ,smul_eq_mul,mul_add,mul_comm (Fintype.card D) (Fintype.card I)]
  have he : (∑ y, (∑ i, Z y i)^2)*n^2 =
      ∑ i, ∑ j, (∑ y, Z y i * Z y j)*n^2 := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by rw [mul_comm (Z y j)]
  rw [he]
  apply (sum_le_sum (s:=univ) (fun i _ => hs i)).trans
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,mul_comm (Fintype.card I)]

theorem survival (hp : 0 < p) (V : Fin p → Type) [∀ i, Fintype (V i)]
    (A : Type) [Fintype A] [AddCommGroup A] :
    let c := Fintype.card (∀ i, V i)
    Fintype.card (Lists V A)*c ≤ (Fintype.card A + c)*(successful V A).card := by
  intro c
  let D := Lists V A
  let n := Fintype.card A
  let Z (Y : D) (v : ∀ i, V i) := if (∑ i, Y i (v i)) = 0 then (1:ℕ) else 0
  let hits (Y : D) := ∑ v, Z Y v
  let K := successful V A
  have hz (Y v) : Z Y v * Z Y v = Z Y v := by
    unfold Z
    split <;> simp
  have h₁ : ∀ v, (∑ Y, Z Y v)*n = Fintype.card D := one_hit hp A
  have h₂ : (∑ Y, hits Y ^ 2)*n^2 ≤ Fintype.card D*c*(n+c) :=
    pair_count Z hz h₁ (two_hits A)
  have cover : ∑ Y ∈ K, hits Y = ∑ Y, hits Y := by
    apply sum_subset (subset_univ _)
    intro Y _ h
    apply sum_eq_zero
    intro v _
    exact ite_eq_right (fun hv => h (mem_filter.mpr ⟨mem_univ _,v,hv⟩))
  have hsum : (∑ Y ∈ K, hits Y)*n = Fintype.card D*c := by
    rw [cover]
    unfold hits
    rw [sum_comm,sum_mul]
    simp only [h₁,sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_comm _ _
  have cs : (∑ Y ∈ K, hits Y)^2 ≤ K.card * ∑ Y, hits Y^2 := by
    have h := sum_mul_sq_le_sq_mul_sq K (fun _ => 1) hits
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at h
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  rcases Nat.eq_zero_or_pos (Fintype.card D*c) with h|h
  · exact h.trans_le (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ h
  change Fintype.card D*c * (Fintype.card D*c) ≤ Fintype.card D*c * ((n+c)*K.card)
  calc
    _ = ((∑ Y ∈ K, hits Y)*n)^2 := by rw [hsum,sq]
    _ = (∑ Y ∈ K, hits Y)^2 * n^2 := mul_pow ..
    _ ≤ (K.card * ∑ Y, hits Y^2) * n^2 := Nat.mul_le_mul_right _ cs
    _ = K.card * ((∑ Y, hits Y^2)*n^2) := Nat.mul_assoc ..
    _ ≤ K.card * (Fintype.card D*c*(n+c)) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

theorem split_xor (hp : 0 < p) {L : ℕ} (hL : 2*p ≤ 2^L)
    (V : Fin p → Type) [∀ i, Fintype (V i)] (hv : ∀ i, 2^L/p ≤ Fintype.card (V i)) :
    let A := Fin (p*L) → ZMod 2
    Fintype.card (Lists V A) ≤ (1+(2*p)^p)*(successful V A).card := by
  intro A
  let c := Fintype.card (∀ i, V i)
  have h₁ : 1 ≤ 2^L/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hc : (2^L/p)^p ≤ c := by
    unfold c
    rw [Fintype.card_pi]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s:=univ) (f:=fun _ : Fin p => 2^L/p)
        (g:=fun i => Fintype.card (V i)) fun i _ => hv i)
  have hc' : 0 < c := lt_of_lt_of_le (pow_pos h₁ p) hc
  have ht : 2^L ≤ (2^L/p)*(2*p) := by
    have h := Nat.lt_mul_div_succ (2^L) hp
    apply h.le.trans
    rw [mul_comm (2^L/p), mul_assoc, mul_comm 2, mul_assoc]
    apply Nat.mul_le_mul_left
    omega
  have hA : Fintype.card A ≤ c*(2*p)^p := by
    have he : Fintype.card A = (2^L)^p := by
      unfold A
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,Nat.mul_comm p]
    rw [he]
    apply (Nat.pow_le_pow_left ht p).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hc
  apply Nat.le_of_mul_le_mul_right _ hc'
  calc
    _ ≤ (Fintype.card A + c)*(successful V A).card := survival hp V A
    _ ≤ (c*(2*p)^p + c)*(successful V A).card := Nat.mul_le_mul_right _ (Nat.add_le_add_right hA _)
    _ = _ := by ring

end DirectedSteiner.Fixed.Splitting

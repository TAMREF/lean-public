import DirectedSteiner.Fixed.Residues
import DirectedSteiner.Fixed.Ball

noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset
open scoped Classical WithZero

variable {K A B I : Type} [Field K] [Fintype K] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] [Fintype I] {q m g : ℕ}

set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

omit [Fintype K] [IsDomain A] in
private theorem res_mul {U : Subalgebra K A} {a b : A} {n l : ℕ}
    (ha : residues U a n) (hb : residues U b l) :
    residues U (a*b) (n+l) := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  refine ⟨Fin.append v (fun i => a*w i),fun x hx => ?_⟩
  obtain ⟨c,y,hy,he⟩ := hv x hx
  obtain ⟨d,z,hz,hf⟩ := hw y hy
  refine ⟨Fin.append c d,z,hz,?_⟩
  rw [he,hf,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,← mul_smul_comm,← mul_sum]
  ring

omit [Fintype K] [IsDomain A] in
private theorem res_pow {U : Subalgebra K A} {a : A} {n : ℕ}
    (ha : residues U a n) (k : ℕ) : residues U (a^k) (k*n) := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul]
    exact residues_unit U
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact res_mul ih ha

omit [Fintype K] [IsDomain A] in
private theorem res_tags {U : Subalgebra K A} {a : A} {n : ℕ}
    (ha : residues U a n) :
    ∃ f : A → Fin n → K, ∀ x ∈ U, ∀ y ∈ U, f x = f y → ∃ z ∈ U, x-y = a*z := by
  obtain ⟨v,hv⟩ := ha
  have h : ∀ x : A, ∃ c : Fin n → K, x ∈ U → ∃ y ∈ U, x = (∑ i, c i • v i) + a*y := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨c,hc⟩ := hv x hx
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun e => (hx e).elim⟩
  choose f hf using h
  refine ⟨f,fun x hx y hy he => ?_⟩
  obtain ⟨z,hz,ez⟩ := hf x hx
  obtain ⟨w,hw,ew⟩ := hf y hy
  rw [he] at ez
  exact ⟨z-w,U.sub_mem hz hw,by rw [ew,ez,add_sub_add_left_eq_sub,mul_sub]⟩


omit [Fintype K] [IsDomain A] [IsDomain B] [Algebra K B] [IsScalarTower K A B] in
private theorem translate_sum {U : Subalgebra K A} {a : A} (ha : a ∈ U)
    (r : B) {x : Fin q → A} (hx : ∀ i, x i ∈ U) :
    ∃ y : Fin q → A, (∀ i, y i ∈ U) ∧
      (∑ i, algebraMap A B (x i) * (r + algebraMap A B a)^i.val) =
      ∑ i, algebraMap A B (y i) * r^i.val := by
  let h (i : Fin q) (k : ℕ) : A := x i * a^(i.val-k) * (i.val.choose k : A)
  have hterm (i : Fin q) :
      algebraMap A B (x i) * (r + algebraMap A B a)^i.val =
      ∑ k : Fin q, algebraMap A B (h i k.val) * r^k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => algebraMap A B (h i k) * r^k) q,
      add_pow,Finset.mul_sum]
    have hn : range (i.val+1) ⊆ range q := range_mono i.isLt
    refine Eq.trans ?_ (sum_subset (f := fun k => algebraMap A B (h i k) * r^k) hn ?_)
    · refine sum_congr rfl fun k _ => ?_
      simp only [h,map_mul,map_pow,map_natCast]
      ring
    · intro k _ hk
      simp [h,Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega : i.val < k)]
  refine ⟨fun k => ∑ i, h i k.val,fun k => U.sum_mem (fun i _ => ?_),?_⟩
  · exact U.mul_mem (U.mul_mem (hx i) (U.pow_mem ha _)) (U.natCast_mem _)
  simp only [hterm,map_sum,Finset.sum_mul]
  exact sum_comm

omit [Fintype K] [IsDomain A] [IsDomain B] [Algebra K B] [IsScalarTower K A B] in
private theorem local_test {T : Type} {U : Subalgebra K A} {a s c : A} {τ ρ : ℕ}
    (ha : IsUnit a) (hc : a*c ∈ U) (hta : residues U a τ) (hs : residues U s ρ)
    (r : B) (x : T → Fin q → A) (hx : ∀ t i, x t i ∈ U)
    (z : T → B) (hz : ∀ t, (algebraMap A B a)^q * z t =
      ∑ i, algebraMap A B (x t i) * (algebraMap A B a * r)^i.val) :
    ∃ f : T → (i : Fin q) → Fin ((q-i.val)*τ + if i.val = 0 then 0 else ρ) → K,
      ∀ t u, f t = f u → integralBlock q U s (r - algebraMap A B c) (z t - z u) := by
  let b := algebraMap A B a
  let y := r - algebraMap A B c
  have hh (t : T) := translate_sum hc (b*y) (hx t)
  choose Y hy he using hh
  have he' (t : T) : b^q*z t = ∑ i, algebraMap A B (Y t i) * (b*y)^i.val := by
    have h : b*y + algebraMap A B (a*c) = b*r := by
      rw [map_mul]; unfold b y; ring
    rw [h] at he
    exact (hz t).trans (he t)
  have labels (i : Fin q) :
      residues U (a^(q-i.val)*twist s i.val) ((q-i.val)*τ + if i.val = 0 then 0 else ρ) := by
    apply res_mul (res_pow hta _)
    unfold twist
    split
    · exact residues_unit U
    · exact hs
  choose label hl using fun i => res_tags (labels i)
  refine ⟨fun t i => label i (Y t i),fun t u hu => ?_⟩
  choose v hv hdiff using fun i =>
    hl i _ (hy t i) _ (hy u i) (congrFun hu i)
  refine ⟨v,hv,?_⟩
  apply ((ha.map (algebraMap A B)).pow q).mul_right_inj.mp
  change b^q*(z t-z u) = b^q*_
  rw [mul_sub,he',he',← Finset.sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul,← map_sub,hdiff,map_mul,map_mul,map_pow,mul_pow]
  have e : b^(q-i.val)*b^i.val = b^q := by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
  change (b^(q-i.val)*_)*_*(b^i.val*y^i.val) = b^q*(_*y^i.val)
  rw [← e,map_mul]
  ring

omit [IsDomain A] [IsDomain B] [IsScalarTower K A B] [Algebra K A] [Algebra A B] in
private theorem quotient_count {T D : Type} [Fintype T] [Fintype D]
    (z : T → B) (hz : Function.Injective z) (f : T → D)
    (V : Submodule K B) [Module.Finite K V]
    (h : ∀ x y, f x = f y → z x - z y ∈ V) :
    Fintype.card T ≤ Fintype.card D * Fintype.card K ^ Module.finrank K V := by
  have hrep (d : D) : ∃ y : B, ∀ x, f x = d → z x - y ∈ V := by
    by_cases he : ∃ t, f t = d
    · obtain ⟨t,rfl⟩ := he
      exact ⟨z t,fun x => h x t⟩
    · exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩
  choose rep hr using hrep
  let H (x : T) : D × V := (f x,⟨z x - rep (f x),hr _ x rfl⟩)
  have hi : Function.Injective H := by
    intro x y e
    have he : f x = f y := congrArg Prod.fst e
    have h' : z x - rep (f x) = z y - rep (f y) := congrArg (fun p : D × V => p.2.val) e
    rw [he] at h'
    exact hz (sub_left_inj.mp h')
  have : Finite V := Module.finite_of_finite K
  let _ : Fintype V := Fintype.ofFinite _
  have hc := Fintype.card_le_of_injective H hi
  rwa [Fintype.card_prod,Module.card_eq_pow_finrank (K:=K) (V:=V)] at hc

omit [Fintype K] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B] [IsScalarTower K A B] in
private theorem scaled_injective {T : Type} {a : A} (ha : IsUnit a)
    (r : B) (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val)
    (x : T → Fin q → A) (hx : Function.Injective x)
    (z : T → B) (hz : ∀ t, (algebraMap A B a)^q * z t =
      ∑ i, algebraMap A B (x t i) * (algebraMap A B a * r)^i.val) :
    Function.Injective z := by
  obtain ⟨b,hb⟩ := hb
  intro t u he
  have hs : ∑ i : Fin q, ((x t i - x u i)*a^i.val) • b i = 0 := by
    simp only [hb,Algebra.smul_def,map_mul,map_sub,map_pow,mul_assoc,← mul_pow,sub_mul,
      sum_sub_distrib,← hz,he,sub_self]
  apply hx
  funext i
  have hv := Fintype.linearIndependent_iff.mp b.linearIndependent _ hs i
  apply sub_eq_zero.mp
  apply (ha.pow i.val).mul_left_inj.mp
  rw [zero_mul]
  exact hv

private theorem indices (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) (u : ℕ) :
    ∃ e : Fin q → ℕ, (∀ i, q*e i + i.val ≤ u + q*((q-i.val)*n)) ∧
      ∑ i, (e i + 1) = (∑ i : Fin q, (q-i.val)*n) + (u+1) := by
  let l := (u+1) / q
  let r := (u+1) % q
  have hr : r < q := Nat.mod_lt _ (by omega)
  have hl : q*l+r = u+1 := Nat.div_add_mod ..
  let b (i : Fin q) := if i.val < r then 1 else 0
  let e (i : Fin q) := (q-i.val)*n + (l + b i) - 1
  have he (i) : e i + 1 = (q-i.val)*n + (l + b i) := by
    have : 0 < (q-i.val)*n := Nat.mul_pos (by omega) hn
    exact Nat.sub_add_cancel (this.trans_le (Nat.le_add_right ..))
  refine ⟨e,fun i => ?_,?_⟩
  · have h := congrArg (q * ·) (he i)
    simp only [Nat.mul_add,mul_one] at h
    unfold b at h
    split at h <;> simp only [mul_one,mul_zero] at h <;> omega
  · have hsum : ∑ i, b i = r := by
      unfold b
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then 1 else 0) q,sum_boole]
      have hs : (range q).filter (· < r) = range r := by
        ext x; simp only [mem_filter,mem_range]; omega
      rw [hs,card_range,Nat.cast_id]
    simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hsum,hl]

private theorem sum_penalty (hq : 2 ≤ q) (ρ : ℕ) :
    (∑ i : Fin q, if i.val = 0 then 0 else ρ) = (q-1)*ρ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 0 else ρ) q]
  have hq' : q = (q-1)+1 := by omega
  conv_lhs => rw [hq',sum_range_succ']
  simp

omit [Fintype K] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B] [IsScalarTower K A B] in
private theorem small_value {n u : ℕ} (v : Valuation A ℤᵐ⁰) (w : Valuation B ℤᵐ⁰)
    {a : A} (ha : v a = WithZero.exp (n:ℤ)) (r : B)
    (hmap : ∀ x, w (algebraMap A B x) = (v x)^q) (hr : w r = WithZero.exp 1)
    {x : Fin q → A} {e : Fin q → ℕ} (he : ∀ i, q*e i + i.val ≤ u + q*((q-i.val)*n))
    (hx : ∀ i, v (x i) ≤ WithZero.exp (e i:ℤ))
    {z : B} (hz : (algebraMap A B a)^q * z =
      ∑ i, algebraMap A B (x i) * (algebraMap A B a * r)^i.val) :
    w z ≤ WithZero.exp (u:ℤ) := by
  have hh : 0 < w (algebraMap A B a ^ q) := by
    rw [map_pow,hmap,ha]
    exact pow_pos (pow_pos WithZero.exp_pos _) _
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [← map_mul,hz]
  apply w.map_sum_le
  intro i _
  rw [map_mul,map_pow,map_mul,map_pow,hmap,hmap,ha,hr]
  apply (mul_le_mul_left (pow_le_pow_left₀ zero_le (hx i) q) _).trans
  simp only [← WithZero.exp_nsmul,← WithZero.exp_add,nsmul_eq_mul,WithZero.exp_le_exp]
  have h := he i
  rw [Nat.sub_mul] at h
  have h' : i.val*n ≤ q*n := Nat.mul_le_mul_right _ i.isLt.le
  rw [Nat.mul_sub] at h
  have : q*e i + i.val + q*(i.val*n) ≤ u + q*(q*n) := by
    have := Nat.mul_le_mul_left q h'
    omega
  have hcast := Int.ofNat_le.mpr this
  push_cast at hcast
  linarith only [hcast]

private theorem bookkeep (hq : 2 ≤ q) (τ ρ : I → ℕ) (hm : ∑ j, τ j ≤ m)
    (N u k : ℕ) (e dim : Fin q → ℕ)
    (he : ∑ i, (e i+1) = (∑ i : Fin q, (q-i.val)*(N*m)) + (u+1))
    (hd : ∀ i, e i+1 ≤ dim i + g)
    (hk : (∑ i, dim i) ≤ (∑ j, ∑ i : Fin q, ((q-i.val)*(N*τ j) +
        if i.val = 0 then 0 else ρ j)) + k) :
    u+1 ≤ k + (q*g + (q-1)*∑ j, ρ j) := by
  have hu : (∑ i, (e i+1)) ≤ (∑ i, dim i) + q*g := by
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s:=univ) (fun i _ => hd i))
  have hv : ∑ j, ∑ i : Fin q, (q-i.val)*(N*τ j) ≤ ∑ i : Fin q, (q-i.val)*(N*m) := by
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
  simp only [sum_add_distrib,sum_penalty hq,← Finset.mul_sum] at hk
  omega

omit [Fintype K] [IsDomain A] in
private theorem clear_shifts (t : A) (P : Subalgebra K A) (htP : t ∈ P)
    (hclear : ∀ x, ∃ n : ℕ, t^n * x ∈ P) (c : I → A) :
    ∃ N : ℕ, 0 < N ∧ ∀ j, t^N * c j ∈ P := by
  choose n hn using fun j => hclear (c j)
  refine ⟨univ.sup n + 1,by omega,fun j => ?_⟩
  have h : n j ≤ univ.sup n + 1 := (le_sup (f:=n) (mem_univ j)).trans (Nat.le_succ _)
  have hr := P.mul_mem (P.pow_mem htP (univ.sup n + 1 - n j)) (hn j)
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel h] at hr

omit [IsDomain A] [IsDomain B] [Algebra K B] [Algebra A B] [IsScalarTower K A B] in
private theorem count_input {D V : Type} [Fintype D] [AddCommGroup V] [Module K V]
    (F : Fin q → Submodule K A) [∀ i, Module.Finite K (F i)]
    [∀ i, Fintype (F i)] (L : I → Fin q → ℕ) [Module.Finite K V]
    (hh : Fintype.card D = Fintype.card ((j : I) → (i : Fin q) → Fin (L j i) → K))
    (h : Fintype.card ((i : Fin q) → ↥(F i)) ≤
      Fintype.card D * Fintype.card K ^ Module.finrank K V) :
    (∑ i, Module.finrank K (F i)) ≤ (∑ j, ∑ i, L j i) + Module.finrank K V := by
  have hin : Fintype.card ((i : Fin q) → ↥(F i)) =
      Fintype.card K ^ ∑ i, Module.finrank K (F i) := by
    rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => Module.card_eq_pow_finrank (K:=K)
  have ho : Fintype.card D = Fintype.card K ^ ∑ j, ∑ i, L j i := by
    rw [hh,Fintype.card_pi,← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun j _ => ?_
    rw [Fintype.card_pi,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by rw [Fintype.card_fun,Fintype.card_fin]
  rw [hin,ho,← pow_add] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

-- Retain the uniform hypotheses of the frozen extension step.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem next_dimension (hq : 2 ≤ q) (v : Valuation A ℤᵐ⁰) (w : Valuation B ℤᵐ⁰)
    (U : I → Subalgebra K A) (P : Subalgebra K A) (W : Subalgebra K B)
    (r : B) (s c : I → A) (t : A) (τ ρ : I → ℕ)
    (ht : IsUnit t) (hmpos : 0 < m) (hv : v t = WithZero.exp (m : ℤ))
    (hmap : ∀ x, w (algebraMap A B x) = (v x)^q) (hr : w r = WithZero.exp 1)
    (hb : ∃ b : Module.Basis (Fin q) A B, ∀ i, b i = r^i.val)
    (hP : ∀ x, x ∈ P ↔ ∀ j, x ∈ U j)
    (hW : ∀ z, z ∈ W ↔ ∀ j, integralBlock q (U j) (s j) (r-algebraMap A B (c j)) z)
    (htP : t ∈ P) (hclear : ∀ x, ∃ n : ℕ, t^n * x ∈ P)
    (hs : ∀ j, s j ∈ U j) (htau : ∀ j, residues (U j) t (τ j))
    (hrho : ∀ j, residues (U j) (s j) (ρ j)) (hm : ∑ j, τ j ≤ m)
    (hp : ∀ u, Module.Finite K (ball P v (bounded_constants v) u))
    (hw : ∀ u, Module.Finite K (ball W w (bounded_constants w) u))
    (hd : ∀ u, u+1 ≤ Module.finrank K (ball P v (bounded_constants v) u) + g) :
    ∀ u, u+1 ≤ Module.finrank K (ball W w (bounded_constants w) u) +
      (q * g + (q-1) * ∑ j, ρ j) := by
  intro u
  obtain ⟨N,hN,hc⟩ := clear_shifts t P htP hclear c
  let a := t^N
  have ha : IsUnit a := ht.pow _
  have hva : v a = WithZero.exp ((N*m:ℕ):ℤ) := by
    rw [show a = t^N from rfl,map_pow,hv,← WithZero.exp_nsmul,nsmul_eq_mul,Nat.cast_mul]
  obtain ⟨e,he,hse⟩ := indices hq (Nat.mul_pos hN hmpos) u
  let F := fun i => ball P v (bounded_constants v) (e i)
  let V := ball W w (bounded_constants w) u
  have hfin (i) : Module.Finite K (F i) := hp _
  have hfin' : Module.Finite K V := hw u
  let _ (i) : Fintype (F i) := @Fintype.ofFinite _ (Module.finite_of_finite K)
  let T := (i : Fin q) → ↥(F i)
  let x (p : T) (i : Fin q) : A := (p i).val
  have hi : Function.Injective x := fun p p' h => funext fun i => Subtype.ext (congrFun h i)
  let b := algebraMap A B a
  have hbq : IsUnit (b^q) := (ha.map (algebraMap A B)).pow _
  obtain ⟨d,hd'⟩ := isUnit_iff_exists_inv.mp hbq
  let z (p : T) := d * ∑ i, algebraMap A B (x p i) * (b*r)^i.val
  have hz (p) : b^q * z p = ∑ i, algebraMap A B (x p i) * (b*r)^i.val := by
    unfold z
    rw [← mul_assoc,hd',one_mul]
  have hvz (p : T) : w (z p) ≤ WithZero.exp (u:ℤ) :=
    small_value v w hva r hmap hr he (fun i => (p i).property.2) (hz p)
  have hi' := scaled_injective ha r hb x hi z hz
  have ht' (j) : residues (U j) a (N*τ j) := res_pow (htau j) _
  choose f hf using fun j =>
    local_test ha ((hP _).mp (hc j) j) (ht' j) (hrho j) r x
      (fun p i => (hP _).mp (p i).property.1 j) z hz
  let tag := fun p j => f j p
  have hh := quotient_count z hi' tag V (fun p p' h =>
    ⟨(hW _).mpr fun j => hf j p p' (congrFun h j), w.map_sub_le (hvz p) (hvz p')⟩)
  let L := fun j (i : Fin q) => (q-i.val)*(N*τ j) + if i.val = 0 then 0 else ρ j
  exact bookkeep hq τ ρ hm N u (Module.finrank K V) e (fun i => Module.finrank K (F i))
    hse (fun i => hd _) (count_input (V:=V) F L rfl hh)

end DirectedSteiner.Fixed.Split

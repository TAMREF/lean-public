import DirectedSteiner.Fixed.Fibres

/-! All split affine fibres of the Garcia–Stichtenoth recursion.
Start outside the trace-zero locus and use the prescribed rational
function at every step. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Split

open Hermitian

variable {K : Type} [Field K] [Fintype K] {p q e : ℕ}

def nextValue (q : ℕ) (x : K) := x^q / (x^(q-1) + 1)

abbrev paths (q : ℕ) (K : Type) [Field K] (d : ℕ) :=
  {x : Fin (d+1) → K // (∀ i, (x i)^q + x i ≠ 0) ∧
    ∀ i : Fin d, (x i.succ)^q + x i.succ = nextValue q (x i.castSucc)}

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem initial_count (K : Type) [Field K] [Fintype K] (q : ℕ) :
    Fintype.card (paths q K 0) = Fintype.card K - (fibre q (0 : K)).card := by
  let e : paths q K 0 ≃ {x : K // ¬(x^q + x = 0)} :=
    { toFun := fun x => ⟨x.val 0,x.property.1 0⟩
      invFun := fun y => ⟨fun _ => y.val,fun _ => y.property,fun i => Fin.elim0 i⟩
      left_inv := fun x => Subtype.ext (funext fun i => congrArg x.val (show 0 = i by omega))
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_subtype_compl,Fintype.card_subtype]
  rfl

private theorem extensions (d : ℕ) (hn : ∀ x : K, x^q+x ≠ 0 → nextValue q x ≠ 0) :
    Fintype.card (paths q K (d+1)) =
      ∑ x : paths q K d, (fibre q (nextValue q (x.val (Fin.last d)))).card := by
  let initial (y : paths q K (d+1)) : paths q K d :=
    ⟨fun i => y.val i.castSucc,fun i => y.property.1 i.castSucc,fun i => by
      simpa only [Fin.succ_castSucc] using y.property.2 i.castSucc⟩
  rw [← card_univ,card_eq_sum_card_fiberwise (f:=initial) (t:=univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  apply card_bij (fun y _ => y.val (Fin.last (d+1)))
  · intro y hy
    have he := (mem_filter.mp hy).2
    rw [← he]
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa only [Fin.succ_last] using y.property.2 (Fin.last d)⟩
  · intro y hy z hz he
    have hinit := ((mem_filter.mp hy).2).trans (mem_filter.mp hz).2.symm
    apply Subtype.ext
    funext i
    refine Fin.lastCases he (fun j => ?_) i
    exact congrArg (fun t : paths q K d => t.val j) hinit
  · intro b hb
    have htrace := (mem_filter.mp hb).2
    have hb₀ : b^q+b ≠ 0 := htrace ▸ hn _ (x.property.1 (Fin.last d))
    let y : paths q K (d+1) := ⟨Fin.snoc (α:=fun _ => K) x.val b,by
      constructor
      · intro i
        induction i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hb₀
        | cast j => simpa only [Fin.snoc_castSucc] using x.property.1 j
      · intro i
        induction i using Fin.lastCases with
        | last => simpa only [Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc] using htrace
        | cast j => simpa only [Fin.succ_castSucc,Fin.snoc_castSucc] using x.property.2 j⟩
    have hinit : initial y = x :=
      Subtype.ext (funext fun i => Fin.snoc_castSucc (α:=fun _ => K) b x.val i)
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hinit⟩,Fin.snoc_last (α:=fun _ => K) b x.val⟩

theorem recursion (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    {x : K} (hx : x^q + x ≠ 0) :
    (nextValue q x)^q = nextValue q x ∧ nextValue q x ≠ 0 := by
  obtain ⟨p,hchar,n,hp,hcard⟩ := FiniteField.card' K
  have hdiv : q ∣ p^(n:ℕ) := by
    rw [← hcard,hK]
    exact dvd_pow_self _ (by decide)
  obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have : Fact p.Prime := ⟨hp⟩
  have ht : (x^q+x)^q = x^q+x := by
    have hpow : (x^q)^q = x := by rw [← pow_mul,← sq,← hK,FiniteField.pow_card]
    have hadd : (x^q+x)^q = (x^q)^q + x^q := by
      rw [he]
      exact add_pow_char_pow _ _ p k
    rw [hadd,hpow,add_comm]
  have hx₀ : x ≠ 0 := by
    intro heq
    exact hx (by rw [heq,zero_pow (by omega : q ≠ 0),add_zero])
  have hval : nextValue q x = x^(q+1)/(x^q+x) := by
    rw [nextValue,← mul_div_mul_right _ _ hx₀,add_mul,one_mul,← pow_succ,
      ← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [hval,div_pow,norm_fixed hK,ht]
  exact ⟨rfl,div_ne_zero (pow_ne_zero _ hx₀) hx⟩

theorem split_count [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) (d : ℕ) :
    Fintype.card (paths q K d) = (q-1)*q^(d+1) := by
  have hq' : 2 ≤ q := by rw [hq]; exact Nat.one_lt_pow he.ne' hp.one_lt
  induction d with
  | zero =>
    rw [initial_count,trace_count hp hq he hK _ (zero_pow (by omega : q ≠ 0)),hK,
      pow_one,Nat.sub_mul,one_mul,sq]
  | succ d ih =>
    have hcount (x : paths q K d) :
        (fibre q (nextValue q (x.val (Fin.last d)))).card = q :=
      trace_count hp hq he hK _ (recursion hq' hK (x.property.1 _)).1
    rw [extensions d (fun _ h => (recursion hq' hK h).2)]
    simp only [hcount,sum_const,card_univ,smul_eq_mul,ih]
    rw [mul_assoc,← pow_succ]

end DirectedSteiner.Fixed.Split

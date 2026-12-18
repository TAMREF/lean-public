import DirectedSteiner.Fixed.Poles

/-! Independence of the rectangle of reduced monomials on the full
Hermitian evaluation set. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian

variable {K : Type} [Field K] [Fintype K] {p q e : ℕ}

abbrev Box (q : ℕ) := Fin (q^2) × Fin q
def coord (j : Box q) : Key q := (j.1.val,j.2)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

omit [Fintype K] in
private theorem vanishing {n : ℕ} (s : Finset K) (hs : s.card = n) (c : Fin n → K)
    (h : ∀ x ∈ s, ∑ i, c i * x^i.val = 0) : ∀ i, c i = 0 := by
  let f : Polynomial K := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X^i.val
  have hd : f.degree < (n : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le i.val (c i)).trans_lt
      (WithBot.coe_lt_coe.mpr i.isLt)
  have hz : f = 0 := by
    by_contra hn
    have hr : s ⊆ f.roots.toFinset := by
      intro x hx
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hn).mpr
      change Polynomial.eval x f = 0
      simpa only [f,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,Polynomial.eval_X] using h x hx
    have hl : n ≤ f.roots.card :=
      hs.symm.trans_le ((card_le_card hr).trans (Multiset.toFinset_card_le _))
    exact hd.not_ge ((WithBot.coe_le_coe.mpr hl).trans (Polynomial.card_roots hn))
  intro i
  have he := congrArg (fun g : Polynomial K => g.coeff i.val) hz
  simpa [f,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using he

theorem independent [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) :
    LinearIndependent K (fun j : Box q => (ev (coord j) : Point K q → K)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have hc (x : K) : ∀ j : Fin q, ∑ i : Fin (q^2), c (i,j) * x^i.val = 0 := by
    apply vanishing (fibre q (x^(q+1))) (trace_count hp hq he hK _ (norm_fixed hK x))
    intro y hy
    have hz := congrFun h (⟨(x,y),(mem_filter.mp hy).2⟩ : Point K q)
    rw [Finset.sum_apply,Fintype.sum_prod_type_right] at hz
    simpa only [sum_mul,Pi.smul_apply,smul_eq_mul,ev,coord,Pi.zero_apply,mul_assoc] using hz
  rintro ⟨i,j⟩
  exact vanishing univ ((card_univ (α:=K)).trans hK) (fun a => c (a,j))
    (fun x _ => hc x j) i

end DirectedSteiner.Fixed.Hermitian

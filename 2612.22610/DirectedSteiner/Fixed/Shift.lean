import DirectedSteiner.Fixed.Rectangle

/-! Monomial products have a unique highest weight on the curve.
A power above the finite-field range can only decrease its weight. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian
variable {K : Type} [Field K] [Fintype K] {q : ℕ}

def below (K : Type) [Field K] (q w : ℕ) : Submodule K (Point K q → K) :=
  Submodule.span K ((fun j : Box q => ev (coord j)) '' {j | wt (coord j) < w})

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem reduced (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (a : ℕ) (b : Fin q) {w : ℕ} (h : wt (q:=q) (a,b) < w) :
    ev (a,b) ∈ below K q w := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha : a < q^2
    · exact Submodule.subset_span ⟨(⟨a,ha⟩,b),h,rfl⟩
    let u := a-q^2
    have he : u+q^2 = a := Nat.sub_add_cancel (le_of_not_gt ha)
    have hq' : 2 ≤ q^2 := hq.trans (Nat.le_self_pow (by decide) q)
    have hu : u+1 < a := by omega
    have hval : (ev (a,b) : Point K q → K) = ev (u+1,b) := by
      funext z
      change z.val.1^a * z.val.2^b.val = z.val.1^(u+1) * z.val.2^b.val
      rw [← he,pow_add,← hK,FiniteField.pow_card,pow_succ]
    rw [hval]
    exact ih _ hu (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left q hu.le) _) h)

private theorem product_term (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (i j : Key q) :
    ∃ k : Key q, wt i + wt j = wt k ∧ ev i * ev j - ev k ∈ below K q (wt k) := by
  let a := i.1+j.1
  let b := i.2.val+j.2.val
  have hweight : wt i + wt j = q*a + (q+1)*b := by unfold wt a b; ring
  have hmul (z : Point K q) :
      (ev i * ev j : Point K q → K) z = z.val.1^a * z.val.2^b := by
    simp only [Pi.mul_apply,ev,a,b,pow_add]
    ring
  by_cases hb : b < q
  · let k : Key q := (a,⟨b,hb⟩)
    have hval : (ev i * ev j : Point K q → K) = ev k := funext hmul
    refine ⟨k,hweight,?_⟩
    rw [hval,sub_self]
    exact Submodule.zero_mem _
  let r := b-q
  have he : r+q = b := Nat.sub_add_cancel (le_of_not_gt hb)
  have hr : r+1 < q := by unfold b at he; omega
  let k : Key q := (a+(q+1),⟨r,by omega⟩)
  let l : Key q := (a,⟨r+1,hr⟩)
  have hl : wt l < wt k := by
    change q*a + (q+1)*(r+1) < q*(a+(q+1)) + (q+1)*r
    rw [Nat.mul_add q a,Nat.mul_add (q+1) r,mul_one]
    have hlt : q+1 < q*(q+1) := by
      have := Nat.mul_le_mul_right (q+1) hq
      omega
    omega
  refine ⟨k,?_,?_⟩
  · rw [hweight,← he]
    change q*a+(q+1)*(r+q) = q*(a+(q+1))+(q+1)*r
    ring
  · have hval : (ev i * ev j - ev k : Point K q → K) = - ev l := by
      funext z
      rw [Pi.sub_apply,hmul,Pi.neg_apply]
      change z.val.1^a * z.val.2^b - z.val.1^(a+(q+1)) * z.val.2^r =
        -(z.val.1^a * z.val.2^(r+1))
      rw [← he,pow_add z.val.2 r q,pow_add z.val.1 a,pow_succ z.val.2 r,
        eq_sub_of_add_eq z.property]
      ring
    rw [hval]
    exact Submodule.neg_mem _ (reduced hq hK a ⟨r+1,hr⟩ hl)

theorem bounded_product (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (i j : Key q) {w : ℕ} (h : wt i + wt j < w) :
    ev i * ev j ∈ below K q w := by
  obtain ⟨k,hk,ht⟩ := product_term hq hK i j
  have hkw := hk.symm.trans_lt h
  have hle : below K q (wt k) ≤ below K q w :=
    Submodule.span_mono (Set.image_mono fun _ hm => lt_trans hm hkw)
  have hsum := (below K q w).add_mem (hle ht) (reduced hq hK k.1 k.2 hkw)
  rwa [sub_add_cancel] at hsum

theorem top_product (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    (i j : Key q) (k : Box q) (h : wt i + wt j = wt (coord k)) :
    ev i * ev j - ev (coord k) ∈ below K q (wt (coord k)) := by
  obtain ⟨l,hl,ht⟩ := product_term hq hK i j
  have hwt := hl.symm.trans h
  have rem (u : Key q) : wt u % q = u.2.val := by
    rw [wt,Nat.mul_add_mod,Nat.add_mul,one_mul,Nat.mul_add_mod,Nat.mod_eq_of_lt u.2.isLt]
  have hb : l.2 = (coord k).2 := Fin.ext (by rw [← rem l,hwt,rem])
  have ha : l.1 = (coord k).1 := by
    rw [wt,wt,hb] at hwt
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_right_cancel hwt)
  rw [Prod.ext ha hb] at ht
  exact ht

end DirectedSteiner.Fixed.Hermitian

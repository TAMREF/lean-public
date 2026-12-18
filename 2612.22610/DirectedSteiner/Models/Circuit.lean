import DirectedSteiner.Models.Vanishing

/-! A binary formula is a special case of a fan-in-two monotone real
circuit. We count every occurrence of a shared input separately. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Simplex

variable {E : Type} {F : Finset (Finset E)} {m d n : ℕ} {Γ : ℝ} {w : E → ℝ}

def bit (x : E → Bool) (e : E) := if x e then (1:ℝ) else 0

/-- Upper bounds on formula size, with unary and binary monotone gates. -/
inductive Formula (E : Type) : ℕ → ((E → Bool) → ℝ) → Prop
  | const (c : ℝ) : Formula E 1 (fun _ => c)
  | input (e : E) : Formula E 1 (fun x => bit x e)
  | unary {k f} (g : ℝ → ℝ) (hg : Monotone g) (hf : Formula E k f) :
      Formula E (k+1) (fun x => g (f x))
  | plus {k j f g} (hf : Formula E k f) (hg : Formula E j g) :
      Formula E (k+j+1) (fun x => f x + g x)
  | weaken {k j f} (hf : Formula E k f) (h : k ≤ j) : Formula E j f

theorem formula_sum {I : Type} (S : Finset I) (f : I → (E → Bool) → ℝ) {k : ℕ}
    (hf : ∀ i ∈ S, Formula E k (f i)) :
    Formula E (1+S.card*(k+1)) (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using Formula.const (E:=E) 0
  | @insert i S hi ih =>
    simp only [card_insert_of_notMem hi,sum_insert hi]
    apply Formula.weaken (Formula.plus (hf i (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj))))
    rw [Nat.succ_mul]
    omega

def discount (Γ : ℝ) (x : E → Bool) (e : E) := Γ - (Γ-1)*bit x e

theorem discount_bounded (hΓ : 1 ≤ Γ) (x : E → Bool) : Bounded (discount Γ x) Γ := by
  intro e
  unfold discount bit
  split <;> constructor <;> linarith

theorem vertex_formula (hΓ : 1 ≤ Γ) (K : ℝ) (j : Pair E) (d : ℕ) :
    Formula E (1+j.1.card*2+1)
      (fun x => if vertex d (discount Γ x) j ≤ K then 1 else 0) := by
  let threshold (u : ℝ) := if (j.2:ℝ)/d * ((j.1.card:ℝ)*Γ - (Γ-1)*u) ≤ K
    then (1:ℝ) else 0
  have ht : Monotone threshold := by
    intro x y h
    have hm : (j.2:ℝ)/d * ((j.1.card:ℝ)*Γ - (Γ-1)*y) ≤
        (j.2:ℝ)/d * ((j.1.card:ℝ)*Γ - (Γ-1)*x) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_left h (by linarith)) _) (by positivity)
    unfold threshold
    split <;> split <;> linarith
  have he : (fun x => if vertex d (discount Γ x) j ≤ K then (1:ℝ) else 0) =
      (fun x => threshold (∑ e ∈ j.1, bit x e)) := by
    funext x
    simp only [vertex,value,threshold,discount,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sum]
  rw [he]
  exact Formula.unary threshold ht (formula_sum j.1 (fun e x => bit x e)
    (fun e _ => Formula.input e))

def accept (F : Finset (Finset E)) (d : ℕ) (Γ K : ℝ) (x : E → Bool) :=
  if ∃ j ∈ pairs F d, vertex d (discount Γ x) j ≤ K then (1:ℝ) else 0

theorem formula (hΓ : 1 ≤ Γ) (F : Finset (Finset E)) (d : ℕ) (K : ℝ) :
    Formula E (1+(pairs F d).card*(1+d*2+1+1)+1) (accept F d Γ K) := by
  let f (j : Pair E) (x : E → Bool) :=
    if vertex d (discount Γ x) j ≤ K then (1:ℝ) else 0
  let gate (u : ℝ) := if 0 < u then (1:ℝ) else 0
  have hgate : Monotone gate := by
    intro a b hab
    unfold gate
    split <;> split <;> linarith
  have eq : accept F d Γ K = (fun x => gate (∑ j ∈ pairs F d, f j x)) := by
    funext x
    simp only [accept,gate,f,sum_boole,Nat.cast_pos,card_pos,Finset.Nonempty,mem_filter]
  rw [eq]
  apply Formula.unary gate hgate
  apply formula_sum
  intro j hj
  obtain ⟨_,_,_,he,_⟩ := mem_pairs.mp hj
  rw [← he]
  exact vertex_formula hΓ K j _

theorem affordable_vertex {T : Finset E} (hT : T ∈ F) (hd : 0 < d) (hdt : d ≤ T.card)
    (w : E → ℝ) : ∃ j ∈ pairs F d, vertex d w j ≤ value w T := by
  obtain ⟨J,hJ⟩ := powersetCard_nonempty.mpr hdt
  have hs : (pairs F d).Nonempty :=
    ⟨(J,T.card),mem_pairs.mpr ⟨T,hT,(mem_powersetCard.mp hJ).1,(mem_powersetCard.mp hJ).2,rfl⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (pairs F d) (vertex d w) hs
  have hf := represent_feasible hT hdt
  refine ⟨j,hj,?_⟩
  calc
    _ = ∑ i ∈ pairs F d, represent d T i * vertex d w j := by rw [← sum_mul,hf.2,one_mul]
    _ ≤ objective F d w (represent d T) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (hf.1 i hi)
    _ = _ := represent_exact hT hd hdt w

/-- Proposition 'vanishing', circuit part. The circuit works for every
assignment of the discount bits, including the constant-cost case. -/
theorem vanishing_circuit [Fintype E] (hF : Minimum F m) (hn : ∀ T ∈ F, T.card < n)
    (he : Fintype.card E ≤ n^2) (hΓ : 1 ≤ Γ) (hd : 1 ≤ d) (hm : d ≤ m) (K : ℝ) :
    Formula E (1+n^(2*d+1)*(1+d*2+1+1)+1) (accept F d Γ K) ∧
    ∀ x, ((∃ T ∈ F, value (discount Γ x) T ≤ K) → accept F d Γ K x = 1) ∧
      ((∀ T ∈ F, ratio Γ m d * K < value (discount Γ x) T) → accept F d Γ K x = 0) := by
  refine ⟨Formula.weaken (formula hΓ F d K) (by have := polynomial_size d hn he; gcongr),?_⟩
  intro x
  constructor
  · rintro ⟨T,hT,hv⟩
    obtain ⟨j,hj,hj'⟩ := affordable_vertex hT hd (hm.trans (hF.2 T hT)) (discount Γ x)
    exact ite_eq_left ⟨j,hj,hj'.trans hv⟩
  · intro hgap
    apply ite_eq_right
    rintro ⟨j,hj,hv⟩
    obtain ⟨M,hM,_⟩ := hF.1
    obtain ⟨T,hT,hmin⟩ := exists_min_image F (value (discount Γ x)) ⟨M,hM⟩
    have hopt := vertex_sound hF hΓ (hd.trans hm) hd (discount_bounded hΓ x) hmin hj
    exact (hgap T hT).not_ge (hopt.trans
      (mul_le_mul_of_nonneg_left hv (ratio_pos hΓ (hd.trans hm) d).le))

end DirectedSteiner.Models.Simplex

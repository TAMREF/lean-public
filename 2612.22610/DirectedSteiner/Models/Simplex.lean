import DirectedSteiner.Counting.Graph
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Section 16. The formulation works for any finite family of feasible
sets. In the application these are the inclusion-minimal trees. Its only
inequalities are the nonnegativities indexed by the stored pairs. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Simplex

variable {E : Type} {F : Finset (Finset E)} {T : Finset E} {m d n : ℕ}

abbrev Pair (E : Type) := Finset E × ℕ

def face (d : ℕ) (T : Finset E) :=
  (T.powersetCard d).image fun J => (J,T.card)

def pairs (F : Finset (Finset E)) (d : ℕ) := F.biUnion (face d)

def value (w : E → ℝ) (T : Finset E) := ∑ e ∈ T, w e

def vertex (d : ℕ) (w : E → ℝ) (p : Pair E) :=
  (p.2:ℝ) / d * value w p.1

def feasible (F : Finset (Finset E)) (d : ℕ) (x : Pair E → ℝ) :=
  (∀ j ∈ pairs F d, 0 ≤ x j) ∧ (∑ j ∈ pairs F d, x j) = 1

def objective (F : Finset (Finset E)) (d : ℕ) (w : E → ℝ) (x : Pair E → ℝ) :=
  ∑ j ∈ pairs F d, x j * vertex d w j

def represent (d : ℕ) (T : Finset E) (j : Pair E) :=
  if j ∈ face d T then (1:ℝ) / T.card.choose d else 0

theorem mem_pairs {j : Pair E} : j ∈ pairs F d ↔
    ∃ T ∈ F, j.1 ⊆ T ∧ j.1.card = d ∧ T.card = j.2 := by
  constructor
  · intro hj
    obtain ⟨T,hT,hj⟩ := mem_biUnion.mp hj
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hj
    exact ⟨T,hT,(mem_powersetCard.mp hJ).1,(mem_powersetCard.mp hJ).2,rfl⟩
  · rintro ⟨T,hT,hj,hd,hs⟩
    exact mem_biUnion.mpr ⟨T,hT,mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨hj,hd⟩,
      Prod.ext rfl hs⟩⟩

theorem size [Fintype E] (d : ℕ) (hn : ∀ T ∈ F, T.card < n) :
    (pairs F d).card ≤ (Fintype.card E).choose d * n := by
  have hsub : pairs F d ⊆ (univ.powersetCard d) ×ˢ range n := by
    intro j hj
    obtain ⟨T,hT,_,hd,hs⟩ := mem_pairs.mp hj
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hd⟩,
      mem_range.mpr (hs ▸ hn T hT)⟩
  simpa only [card_product,card_powersetCard,card_univ,card_range] using card_le_card hsub

theorem polynomial_size [Fintype E] (d : ℕ) (hn : ∀ T ∈ F, T.card < n)
    (he : Fintype.card E ≤ n^2) : (pairs F d).card ≤ n^(2*d+1) := by
  rw [pow_succ,pow_mul]
  exact (size d hn).trans (Nat.mul_le_mul_right n
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left he d)))

theorem sum_represent (hT : T ∈ F) (f : Pair E → ℝ) :
    (∑ j ∈ pairs F d, represent d T j * f j) =
      (1:ℝ) / T.card.choose d * ∑ J ∈ T.powersetCard d, f (J,T.card) := by
  have hsub : face d T ⊆ pairs F d := fun _ hj => mem_biUnion.mpr ⟨_,hT,hj⟩
  rw [← sum_subset hsub (show ∀ j ∈ pairs F d, j ∉ face d T →
      represent d T j * f j = 0 by intro j _ hj; simp [represent,hj])]
  have hinj : Function.Injective (fun J : Finset E => (J,T.card)) :=
    fun _ _ he => (Prod.mk.inj he).1
  rw [face,sum_image hinj.injOn,mul_sum]
  exact sum_congr rfl fun J hJ => by
    rw [represent,ite_eq_left (show (J,T.card) ∈ face d T from mem_image.mpr ⟨J,hJ,rfl⟩)]

theorem represent_feasible (hT : T ∈ F) (hd : d ≤ T.card) :
    feasible F d (represent d T) := by
  constructor
  · intro j _
    unfold represent
    split <;> positivity
  · have h := sum_represent (d:=d) hT (fun _ => 1)
    rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_one,one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne')] at h
    simpa only [mul_one] using h

/-- Count the d-subsets containing each arc. -/
theorem subset_total (w : E → ℝ) (hd : 0 < d) (T : Finset E) :
    (∑ J ∈ T.powersetCard d, value w J) =
      ((T.card-1).choose (d-1):ℝ) * value w T := by
  calc
    _ = ∑ J ∈ T.powersetCard d, ∑ e ∈ T, if e ∈ J then w e else 0 := by
      apply sum_congr rfl
      intro J hJ
      rw [sum_ite_mem,inter_eq_right.mpr (mem_powersetCard.mp hJ).1]
      rfl
    _ = _ := by
      rw [sum_comm,value,mul_sum]
      apply sum_congr rfl
      intro e he
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have h := card_filter_powersetCard_subset {e} T d (singleton_subset_iff.mpr he)
        (by rw [card_singleton]; omega)
      simp only [card_singleton,singleton_subset_iff] at h
      rw [h]

/-- One fixed distribution gives the exact incidence vector, tested
against *all* linear cost vectors simultaneously. -/
theorem represent_exact (hT : T ∈ F) (hd : 0 < d) (hdt : d ≤ T.card)
    (w : E → ℝ) : objective F d w (represent d T) = value w T := by
  rw [objective,sum_represent hT]
  simp only [vertex,← mul_sum,subset_total w hd]
  have he := Nat.choose_mul (n:=T.card) (s:=1) hd
  rw [Nat.choose_one_right,Nat.choose_one_right] at he
  have hn : (T.card.choose d:ℝ) * d =
      (T.card:ℝ) * (T.card - 1).choose (d-1) := by exact_mod_cast he
  have hp : 0 < (T.card.choose d:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdt)
  field_simp
  nlinarith only [congrArg (· * value w T) hn]

end DirectedSteiner.Models.Simplex

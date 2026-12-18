import ATSP.LaminarPaths

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype A] (G : Network V A)

/-- Increasing a region's own dual weight preserves the supported primal
solution, the laminar family, and all connectivity and tightness witnesses. -/
def StronglyLaminar.increaseRegionWeight (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) : G.StronglyLaminar :=
  { D with
    weight := fun J => if J = W then D.weight J + t else D.weight J
    positive := by
      intro J hJ
      split
      · exact add_pos_of_pos_of_nonneg (D.positive J hJ) ht
      · exact D.positive J hJ }

@[simp] theorem StronglyLaminar.increaseRegionWeight_family (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    (D.increaseRegionWeight G W t ht).family = D.family := rfl

@[simp] theorem StronglyLaminar.increaseRegionWeight_x (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    (D.increaseRegionWeight G W t ht).x = D.x := rfl

@[simp] theorem StronglyLaminar.increaseRegionWeight_weight (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (J : Finset V) :
    (D.increaseRegionWeight G W t ht).weight J =
      if J = W then D.weight J + t else D.weight J := rfl

theorem StronglyLaminar.increaseRegionWeight_arcCost_nonneg (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (a : A) :
    0 ≤ (D.increaseRegionWeight G W t ht).arcCost G a :=
  (D.increaseRegionWeight G W t ht).arcCost_nonneg G a

theorem StronglyLaminar.increaseRegionWeight_arcCost_mono (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (a : A) :
    D.arcCost G a ≤ (D.increaseRegionWeight G W t ht).arcCost G a := by
  apply Finset.sum_le_sum
  intro J _
  dsimp only [StronglyLaminar.increaseRegionWeight]
  split_ifs <;> linarith

/-- Only arcs crossing the modified region's boundary can change cost. -/
theorem StronglyLaminar.increaseRegionWeight_arcCost_eq_of_not_crossing
    (D : G.StronglyLaminar) (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (a : A)
    (ha : ¬ (G.enters (↑W : Set V) a ∨ G.enters (↑W : Set V)ᶜ a)) :
    (D.increaseRegionWeight G W t ht).arcCost G a = D.arcCost G a := by
  apply Finset.sum_congr rfl
  intro J _
  by_cases hJ : J = W
  · subst J
    simp [ha]
  · simp [StronglyLaminar.increaseRegionWeight, hJ]

theorem StronglyLaminar.increaseRegionWeight_arcCost_internal (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (a : A)
    (htail : G.tail a ∈ W) (hhead : G.head a ∈ W) :
    (D.increaseRegionWeight G W t ht).arcCost G a = D.arcCost G a := by
  apply D.increaseRegionWeight_arcCost_eq_of_not_crossing G W t ht a
  simp [enters, htail, hhead]

/-- Each boundary crossing pays the entire increased weight of the region. -/
theorem StronglyLaminar.increaseRegionWeight_arcCost_crossing (D : G.StronglyLaminar)
    (W : Finset V) (hW : W ∈ D.family) (t : ℝ) (ht : 0 ≤ t) (a : A)
    (ha : G.enters (↑W : Set V) a ∨ G.enters (↑W : Set V)ᶜ a) :
    D.weight W + t ≤ (D.increaseRegionWeight G W t ht).arcCost G a := by
  let D' := D.increaseRegionWeight G W t ht
  have hsingle := Finset.single_le_sum
    (s := D'.family)
    (f := fun J : Finset V => if G.enters (↑J : Set V) a ∨ G.enters (↑J : Set V)ᶜ a
      then D'.weight J else 0)
    (fun J hJ => by split <;> first | exact (D'.positive J hJ).le | exact le_rfl)
    (show W ∈ D'.family from hW)
  simpa [D', StronglyLaminar.increaseRegionWeight, StronglyLaminar.arcCost, ha] using hsingle

theorem StronglyLaminar.increaseRegionWeight_multisetCost_mono (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (F : A → ℕ) :
    multisetCost (D.arcCost G) F ≤
      multisetCost ((D.increaseRegionWeight G W t ht).arcCost G) F := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right
    (D.increaseRegionWeight_arcCost_mono G W t ht a) (Nat.cast_nonneg _)

theorem StronglyLaminar.increaseRegionWeight_multisetCost_eq_of_inside
    (D : G.StronglyLaminar) (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (F : A → ℕ)
    (hF : G.inside F (↑W : Set V)) :
    multisetCost ((D.increaseRegionWeight G W t ht).arcCost G) F =
      multisetCost (D.arcCost G) F := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : 0 < F a
  · rw [D.increaseRegionWeight_arcCost_internal G W t ht a (hF a ha).1 (hF a ha).2]
  · have hz : F a = 0 := Nat.eq_zero_of_not_pos ha
    simp [hz]

@[simp] theorem StronglyLaminar.increaseRegionWeight_regionVolume (D : G.StronglyLaminar)
    (W : Finset V) (t : ℝ) (ht : 0 ≤ t) :
    (D.increaseRegionWeight G W t ht).regionVolume G W = D.regionVolume G W := by
  apply Finset.sum_congr rfl
  intro J hJ
  have hne : J ≠ W := ne_of_lt (Finset.mem_filter.mp hJ).2
  simp [StronglyLaminar.increaseRegionWeight, hne]

@[simp] theorem StronglyLaminar.increaseRegionWeight_regionCoverage
    (D : G.StronglyLaminar) (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (B : G.Backbone) :
    (D.increaseRegionWeight G W t ht).regionCoverage G W B =
      D.regionCoverage G W B := by
  apply Finset.sum_congr rfl
  intro J hJ
  have hne : J ≠ W := ne_of_lt (Finset.mem_filter.mp hJ).2
  simp [StronglyLaminar.increaseRegionWeight, hne]

@[simp] theorem StronglyLaminar.increaseRegionWeight_endpointWeight
    (D : G.StronglyLaminar) (W : Finset V) (t : ℝ) (ht : 0 ≤ t) (u : V) :
    (D.increaseRegionWeight G W t ht).endpointWeight G W u =
      D.endpointWeight G W u := by
  apply Finset.sum_congr rfl
  intro J hJ
  have hne : J ≠ W := ne_of_lt (Finset.mem_filter.mp hJ).2
  simp [StronglyLaminar.increaseRegionWeight, hne]

/-- The same canonical paths remain admissible because their family is unchanged.
Their augmented costs inside the modified region also remain unchanged. -/
@[simp] theorem LaminarPaths.augmentedCost_increaseRegionWeight [Fintype V]
    (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
    (W : {W : Finset V // W ∈ D.family ∨ W = Finset.univ})
    (t : ℝ) (ht : 0 ≤ t) (u v : ↥(W.1 : Set V)) :
    P.augmentedCost G (D.increaseRegionWeight G W.1 t ht) W u v =
      P.augmentedCost G D W u v := by
  unfold LaminarPaths.augmentedCost
  rw [D.increaseRegionWeight_endpointWeight, D.increaseRegionWeight_endpointWeight,
    D.increaseRegionWeight_multisetCost_eq_of_inside G W.1 t ht _
      ((P.path W u v).inside (P.inside W u v))]

/-- An integral multiset whose total cost is below the new boundary price
cannot use an arc crossing that boundary. -/
theorem StronglyLaminar.increaseRegionWeight_no_crossing_of_cost_lt
    (D : G.StronglyLaminar) (W : Finset V) (hW : W ∈ D.family)
    (t : ℝ) (ht : 0 ≤ t) (F : A → ℕ) (R : ℝ)
    (hcost : multisetCost ((D.increaseRegionWeight G W t ht).arcCost G) F ≤ R)
    (hR : R < D.weight W + t) :
    ∀ a, 0 < F a → ¬ (G.enters (↑W : Set V) a ∨ G.enters (↑W : Set V)ᶜ a) := by
  intro a ha hcross
  let D' := D.increaseRegionWeight G W t ht
  have hcount : (1 : ℝ) ≤ F a := by exact_mod_cast ha
  have hterm : D'.arcCost G a * F a ≤ multisetCost (D'.arcCost G) F :=
    Finset.single_le_sum (fun b _ => mul_nonneg (D'.arcCost_nonneg G b) (Nat.cast_nonneg _))
      (Finset.mem_univ a)
  have hunit : D'.arcCost G a ≤ D'.arcCost G a * F a := by
    simpa using mul_le_mul_of_nonneg_left hcount (D'.arcCost_nonneg G a)
  have hboundary := D.increaseRegionWeight_arcCost_crossing G W hW t ht a hcross
  exact (not_lt_of_ge (hboundary.trans (hunit.trans (hterm.trans hcost)))) hR

/-- Adding one more than the nonnegative output budget rules out all
positive-multiplicity boundary arcs. -/
theorem StronglyLaminar.increaseRegionWeight_no_crossing
    (D : G.StronglyLaminar) (W : Finset V) (hW : W ∈ D.family)
    (R : ℝ) (hR : 0 ≤ R) (F : A → ℕ)
    (hcost : multisetCost
      ((D.increaseRegionWeight G W (R + 1) (by linarith)).arcCost G) F ≤ R) :
    ∀ a, 0 < F a → ¬ (G.enters (↑W : Set V) a ∨ G.enters (↑W : Set V)ᶜ a) := by
  apply D.increaseRegionWeight_no_crossing_of_cost_lt G W hW (R + 1)
    (by linarith) F R hcost
  linarith [D.positive W hW]

end
end ATSP.Network

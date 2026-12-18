import DirectedSteiner.Rounding.Flow

/-! It suffices to test one scalar equation per vertex. The projected
arc expenditure pays for the entire list of fractional step costs. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Net
variable {V I : Type} [Fintype V] (G : Net V)

def unit (t x : V) : ℝ := if x = t then 1 else 0

theorem expand (f : V → ℝ) (x : V) : (∑ t, f t * unit t x) = f x := by
  simp [unit]

theorem linear (y : Vector V) (f : V → ℝ) :
    G.changeAt y f = ∑ t : V, f t * G.changeAt y (unit t) := by
  simp only [changeAt,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl ?_
  intro e _
  simp only [shift,mul_left_comm (f _ ) (y e),← mul_sum,mul_sub,sum_sub_distrib,expand]

theorem equations (u v : V) (z : ℝ) (y : Vector V) :
    G.Flow u v z y ↔ (∀ e ∈ G.arcs, 0 ≤ y e) ∧
    ∀ t, G.changeAt y (unit t) = z*(unit t v - unit t u) := by
  refine ⟨fun h => ⟨h.pos,fun t => h.balance _⟩,fun h => ⟨h.1,fun f => ?_⟩⟩
  rw [G.linear]
  simp only [h.2,mul_left_comm (f _) z,← mul_sum,mul_sub,sum_sub_distrib,expand]

omit [Fintype V] in
theorem charge {x : Vector V} (c : Cost V) {s : Finset I} (a b : I → V) (u : I → ℝ)
    (y : I → Vector V) (ρ : ℝ) (hf : ∀ i ∈ s, G.Flow (a i) (b i) (u i) (y i))
    (hc : ∀ e ∈ G.arcs, ∑ i ∈ s, y i e ≤ ρ*x e) :
    ∑ i ∈ s, u i * G.dist c (a i) (b i) ≤ ρ*c.value x G.arcs := by
  apply (sum_le_sum (fun i hi => (hf i hi).cost c)).trans
  unfold Cost.value
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e he
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc e he) (c.pos _)

omit [Fintype V] in
theorem objective (c : Cost V) {S : Arcs V} (hs : S ⊆ G.arcs) :
    c.value (incidence S) G.arcs = c.bill S := by
  have he : G.arcs.filter (fun e => e ∈ S) = S := by
    ext e
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hs h))
  simp only [Cost.value,incidence,mul_ite,mul_one,mul_zero,← sum_filter,he,Cost.bill]

end Net
end DirectedSteiner.Rounding

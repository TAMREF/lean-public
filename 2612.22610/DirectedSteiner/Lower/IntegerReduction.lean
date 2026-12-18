import DirectedSteiner.Lower.IntegerGraphs

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Compact
open Filter Lower Transfer
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

-- HELPERS
theorem integer_reduction {a b : ℕ} (hr : (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 9)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
    ∃ hp : 2 ≤ p,
    let G := rapidLoss C p
    1 ≤ G ∧ G ≤ p ∧ ∃ P : IntegerKit a b p G,
    Fraction P.B a b ∧
    letI : Fact P.q.Prime := ⟨P.prime⟩
    ∀ᶠ N : ℕ in atTop,
      let w := width p G N
      0 < w ∧ 2^(p*w*G) ≤ N ∧
      ∃ (m : ℕ) (A : Code P.K (dim p*2) w m)
        (hslots : digits p N ≤ 2^dim p*w),
        m ≤ factor p * w ∧
        ∀ {V : Fin p → Type} [∀ i, Fintype (V i)], (∀ i, Fintype.card (V i) ≤ N) →
        ∀ (x : ∀ i, V i → ℤ) (t : ℤ), (∀ i v, |x i v| ≤ (N:ℤ)^p) →
          |t| ≤ (p:ℤ)*N^p →
          let X := fun (j : Integer.Trial p (digits p N)) (i : Fin p) (v : V i) =>
            pad P.f hslots (Integer.vector (p^40) P.q (by omega : 0 < p)
              (t + (p:ℤ)*N^p).toNat j i (x i v + (N:ℤ)^p).toNat)
          let Q := fun j => A.game (X j) P.E P.B.R
          (∀ j, Fintype.card (Q j).UnitNode ≤ N^402 ∧
            Fintype.card (Terminal p (Bundle m (fieldBits P.q) P.B.W) (Query P.K (dim p) w)) ≤ N ∧
            (∀ v, (Q j).unitGraph.degree v ≤ 3) ∧ (Q j).unitGraph.Spans (Q j).unitGraph.arcs) ∧
          ∀ ρ : ℝ, 0 ≤ ρ → 3*((p:ℝ)+1)*ρ < 2^w →
            ∀ D : (j : Integer.Trial p (digits p N)) → Finset (Q j).UnitEdge,
              (∀ j, (Q j).unitGraph.Approx ρ (D j)) →
              ((∃ j, ((Q j).inspect ((Q j).denormalize (D j))).Nonempty) ↔
                ∃ v : History V, (∑ i, x i (v i)) = t) := by
  have src : Source a b := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact binary_source
    · exact odd_source
  obtain ⟨C,hC,batches⟩ := integer_batch src
  refine ⟨C,hC,?_⟩
  filter_upwards [batches] with p h
  obtain ⟨hp,hg,hg',⟨P⟩⟩ := h
  exact ⟨hp,hg,hg',P,P.fraction,carry_graphs P hp hg hg'⟩

end DirectedSteiner.Fixed.Compact

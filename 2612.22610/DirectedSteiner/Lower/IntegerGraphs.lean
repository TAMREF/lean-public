import DirectedSteiner.Lower.IntegerBatch

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Compact
open Filter Transfer
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {a b p G : ℕ}

theorem carry_graphs (P : IntegerKit a b p G) (hp : 2 ≤ p) (hg : 1 ≤ G) (hg' : G ≤ p) :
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
  let r := 804*p*G+6
  have hr : 6 ≤ r := by unfold r; omega
  have hgap : 804*(p:ℝ)*G < (r:ℝ)^(1+(1:ℝ)) := by
    rw [show (1:ℝ)+1=2 by norm_num,Real.rpow_two]
    exact_mod_cast ((show 804*p*G < r by unfold r; omega).trans_le
      (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) r))
  let k := (P.q-1)*P.q^2+1
  filter_upwards [fit hp hg hg' hr zero_lt_one hgap,
    eventually_ge_atTop (2^(k*(p*G)) : ℕ)] with N hfit hlarge
  intro w
  obtain ⟨hw,hsize,hdig,_,_⟩ := hfit
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hlarge
  have hkw : k ≤ w := (Nat.le_div_iff_mul_le (show 0 < p*G by positivity)).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge)
  have hu : (P.q-1)*P.q^2 < 8*(dim p*2+1)*w :=
    lt_of_lt_of_le (show (P.q-1)*P.q^2 < w from hkw)
      (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨m,_,hm,⟨A⟩⟩ := shortened P.tower P.fieldSize hw hu
  have hslots : digits p N ≤ 2^dim p*w := fits P.fit hdig
  have hq : 2*(dim p*2) ≤ Fintype.card P.K := by
    rw [P.tower.order]
    exact (show 2*(dim p*2) ≤ P.q by have := P.fieldSize; omega).trans
      (Nat.le_self_pow (by decide) _)
  refine ⟨hw,hsize,m,A,hslots,hm,?_⟩
  intro V inst hv x t hx ht X Q
  constructor
  · intro j
    have hcost : 2^(p*w*loss (dim p) (fieldBits P.q) (factor p) P.B.z) ≤ N :=
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ P.cost)).trans hsize
    obtain ⟨hterm,hcard⟩ := A.sizes (X j) P.E P.B.R hp P.positive hq hN hv
      (show m ≤ factor p * w from hm) P.B.length
    refine ⟨?_,hterm.trans hcost,Ports.degree _,(Q j).unit_feasible⟩
    apply ((le_max_left ..).trans hcard).trans
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left N hcost) 201).trans_eq
    rw [← sq,← pow_mul,show 2*201 = (402:ℕ) by decide]
  intro ρ hρ hρ'
  let _ : Fact P.q.Prime := ⟨P.prime⟩
  have hM : 2*p*N^p < (p^40)^(digits p N) :=
    Nat.le_pow_clog (Nat.one_lt_pow (by decide : (40:ℕ) ≠ 0) hp) (2*p*N^p+1)
  have h := integer_gap A P.E P.B.R (by omega) P.positive hq hρ hρ' P.f hslots
    (by positivity : 0 < p^40) P.large (N^p) hM x t
    (by simpa only [Nat.cast_pow] using hx) (by simpa only [Nat.cast_pow] using ht)
  simp only [Nat.cast_pow] at h
  exact h

end DirectedSteiner.Fixed.Compact

import ATSP.RegionRestoration

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)
variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
variable {L : Finset V} {hL : L ∈ D.family} (T : G.ProperTransport D P L hL)

local instance regionSeedsFintype {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

namespace ProperTransport

variable {G D P}

theorem R_nonneg : 0 ≤ T.R := by
  apply Finset.sum_nonneg
  intro v _
  apply Finset.sum_nonneg
  intro u _
  exact mul_nonneg (T.reverse.nonneg v u)
    (Finset.sum_nonneg fun e _ => mul_nonneg (D.arcCost_nonneg G e) (by positivity))

theorem μ_nonneg : 0 ≤ T.μ := by
  unfold μ
  rw [← T.forward.endpointValue_eq]
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (T.forward.nonneg u v)
    (add_nonneg (D.endpointWeight_nonneg G L u.1) (D.endpointWeight_nonneg G L v.1))

theorem values_zero (h : T.diameter = 0) : T.F = 0 ∧ T.R = 0 ∧ T.μ = 0 := by
  have hF : T.F + T.μ ≤ T.diameter := T.forwardBound
  have hR : T.R + T.μ ≤ T.diameter := T.reverseBound
  have h1 := T.F_nonneg
  have h2 := T.R_nonneg
  have h3 := T.μ_nonneg
  exact ⟨by linarith, by linarith, by linarith⟩

def childPrices (a : ℝ) : ChildPrices where
  boundary := 2 * D.weight L
  volume := D.regionVolume G L
  diameter := T.diameter
  t := a / T.diameter
  f := T.F / T.diameter
  z := T.R / T.diameter
  u := T.μ / T.diameter
  boundary_nonneg := mul_nonneg (by norm_num) (D.positive L hL).le
  diameter_nonneg := T.diameterNonneg
  forward_nonneg := div_nonneg T.F_nonneg T.diameterNonneg
  endpoint_nonneg := div_nonneg T.μ_nonneg T.diameterNonneg
  reverse_range := by
    rw [← add_div]
    rcases T.diameterNonneg.eq_or_lt with hzero | hpos
    · rw [← hzero, div_zero]
      norm_num
    · exact (div_le_one hpos).mpr T.reverseBound

theorem normalized_forward (a : ℝ) : T.diameter * (T.childPrices a).f = T.F := by
  rcases T.diameterNonneg.eq_or_lt with hzero | hpos
  · simp [← hzero, (T.values_zero hzero.symm).1]
  · exact mul_div_cancel₀ T.F hpos.ne'

theorem regionExterior_eq : P.regionExterior G D ⟨L, Or.inl hL⟩ = T.R - T.μ := by
    unfold LaminarPaths.regionExterior
    rw [if_pos hL]
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨T.reverse, ?_⟩
      unfold μ endpointValue
      change T.R - (_ + _) = _
      ring
    · rintro y ⟨Q, hQ⟩
      rw [← hQ]
      have h := T.reverseOptimal Q
      unfold μ endpointValue
      change T.R - (_ + _) ≤ _
      change T.R ≤ transportCost Q.mass _ at h
      linarith

theorem child_exterior (a : ℝ) :
    (T.childPrices a).exterior = P.regionExterior G D ⟨L, Or.inl hL⟩ := by
  rw [T.regionExterior_eq]
  unfold ChildPrices.exterior childPrices
  dsimp only
  rcases T.diameterNonneg.eq_or_lt with hzero | hpos
  · obtain ⟨-, hR, hμ⟩ := T.values_zero hzero.symm
    simp [← hzero, hR, hμ]
  · rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

end ProperTransport

/-- The selected passage is measured in one actual component of the
retained multiset. Each of the three seed choices then supplies actual
arcs and the manuscript's certified score. -/
theorem choose_region_child_seed (p : Parameters) (hp : p.Valid)
    (F : A → ℕ) (hF : G.Balanced F)
    (ports : Finset (↥(L : Set V) × ↥(L : Set V))) (hne : ports.Nonempty)
    (hkeep : ∀ uv ∈ ports,
      (P.path ⟨L, Or.inl hL⟩ uv.1 uv.2).vertices ⊆ (G.componentBackbone hF uv.1.1).vertices) :
    ∃ a : ℝ, ∃ seed : G.ChildSeed (↑L : Set V) F,
      seed.score (D.arcCost G) p.q (D.regionCoverage G L) ≤ (T.childPrices a).seedScore p ∧
      ∀ uv ∈ ports, P.augmentedCost G D ⟨L, Or.inl hL⟩ uv.1 uv.2 ≤
        T.diameter * min ((T.childPrices a).t) 1 := by
  let U := (⟨L, Or.inl hL⟩ : G.LaminarRegion D)
  let aug (uv : ↥(L : Set V) × ↥(L : Set V)) := P.augmentedCost G D U uv.1 uv.2
  obtain ⟨uv, hmem, hmax⟩ := Finset.exists_max_image ports aug hne
  let C := G.componentBackbone hF uv.1.1
  let a := D.regionCoverage G L C
  have hcov : aug uv ≤ a := by
    unfold aug LaminarPaths.augmentedCost
    rw [P.coverage_identity G D U uv.1 uv.2]
    have hs := hkeep uv hmem
    unfold a StronglyLaminar.regionCoverage
    apply Finset.sum_le_sum
    intro M hM
    by_cases hm : ((↑M : Set V) ∩ (P.path U uv.1 uv.2).vertices).Nonempty
    · obtain ⟨x, hx, hp'⟩ := hm
      have hx' : ((↑M : Set V) ∩ C.vertices).Nonempty := ⟨x, hx, hs hp'⟩
      rw [if_pos ⟨x, hx, hp'⟩, if_pos hx']
    · rw [if_neg hm]
      split
      · exact mul_nonneg (by norm_num) (D.positive M (Finset.mem_filter.mp hM).1).le
      · exact le_rfl
  let reuse : G.ChildSeed (↑L : Set V) F :=
    ⟨C, 0, ⟨uv.1.1, uv.1.2, Or.inl rfl⟩, by simp [Balanced, indegree, outdegree],
      by simp [inside], fun e => by
        change G.componentArcs F uv.1.1 e ≤ F e + 0
        rw [add_zero]
        exact G.componentArcs_le F uv.1.1 e⟩
  have hreuse : reuse.score (D.arcCost G) p.q (D.regionCoverage G L) ≤ -p.q * a := by
    simp [ChildSeed.score, reuse, a, multisetCost, cost]
  have ha (uv' : ↥(L : Set V) × ↥(L : Set V)) (huv' : uv' ∈ ports) : aug uv' ≤ a :=
    (hmax uv' huv').trans hcov
  rcases T.diameterNonneg.eq_or_lt with hzero | hpos
  · refine ⟨a, reuse, ?_, ?_⟩
    · have ha0 : 0 ≤ a := Finset.sum_nonneg fun M hM => by
        split
        · exact mul_nonneg (by norm_num) (D.positive M (Finset.mem_filter.mp hM).1).le
        · exact le_rfl
      have hq : 0 ≤ p.q := by linarith [hp.q_gt_one]
      apply hreuse.trans
      simp [ChildPrices.seedScore, ProperTransport.childPrices, ← hzero]
      exact mul_nonneg hq ha0
    · intro uv' _
      simpa [ProperTransport.childPrices, ← hzero] using T.upper uv'.1 uv'.2
  · have hq : 1 ≤ p.q := hp.q_gt_one.le
    let maximum : G.ChildSeed (↑L : Set V) F :=
      ⟨T.seed, T.seed.arcs, ⟨T.seed.root, T.seedInside (Or.inl rfl), Or.inl rfl⟩, T.seed.balanced,
        fun e he => ⟨T.seedInside (Or.inr ⟨e, he, Or.inl rfl⟩),
          T.seedInside (Or.inr ⟨e, he, Or.inr rfl⟩)⟩, fun e => Nat.le_add_left ..⟩
    have hmaxScore : maximum.score (D.arcCost G) p.q (D.regionCoverage G L) ≤ (2 - p.q) * T.diameter := by
      unfold ChildSeed.score
      dsimp [maximum]
      have h := mul_le_mul_of_nonneg_left T.seedCoverage (show 0 ≤ p.q by linarith)
      linarith [T.seedCost]
    obtain ⟨Btr, hroot, hi, htr⟩ := P.transport_seed G D U p.q hq T.forward T.reverse hL T.reverseOptimal
    let transport : G.ChildSeed (↑L : Set V) F :=
      ⟨Btr, Btr.arcs, ⟨Btr.root, hroot, Or.inl rfl⟩, Btr.balanced, hi, fun e => Nat.le_add_left ..⟩
    have htrScore : transport.score (D.arcCost G) p.q (D.regionCoverage G L) ≤
        T.F - (p.q - 1) * T.R - p.q * T.μ := htr
    obtain ⟨best, hbest⟩ := ChildSeed.choose_three reuse maximum transport (D.arcCost G) p.q
      (D.regionCoverage G L) hreuse hmaxScore htrScore
    refine ⟨a, best, hbest.trans_eq ?_, ?_⟩
    · unfold ChildPrices.seedScore ProperTransport.childPrices
      dsimp only
      rw [mul_min_of_nonneg _ _ hpos.le, mul_min_of_nonneg _ _ hpos.le]
      congr 1
      · field_simp
      · congr 1
        · ring
        · field_simp
    · intro uv' huv'
      unfold ProperTransport.childPrices
      dsimp only
      rw [mul_min_of_nonneg _ _ hpos.le, mul_div_cancel₀ _ hpos.ne', mul_one]
      exact le_min (ha uv' huv') (T.upper uv'.1 uv'.2)

end
end ATSP.Network

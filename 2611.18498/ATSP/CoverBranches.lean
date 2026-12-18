import ATSP.CoverCappedPaths
import ATSP.CoverNormalize
import ATSP.CoverPrice

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

/-- The only changes in this split circulation are the upper arc
values. The switches still represent the same lower divergence. -/
noncomputable def splitWithUpper (x f p : A → ℚ) : (A × Bool) ⊕ (V × Bool) → ℚ
  | .inl (a, true) => p a
  | e => G.coverSplitFlow x f e

theorem splitWithUpper_balanced (x f p : A → ℚ) (hx : G.Balanced x)
    (hd : ∀ v, G.divergence (fun a => (p a : ℝ)) v =
      G.divergence (fun a => (↑(x a - f a) : ℝ)) v) :
    G.coverSplit.Balanced (G.splitWithUpper x f p) := by
  rintro ⟨v, b⟩
  have h := G.coverSplitFlow_balanced (f := f) hx (v, b)
  rw [G.coverSplit_indegree, G.coverSplit_outdegree] at h ⊢
  cases b
  · exact h
  · have he := hd v
    rw [G.rational_divergence, G.rational_divergence] at he
    have he' : G.outdegree p v - G.indegree p v =
        G.outdegree (fun a => x a - f a) v - G.indegree (fun a => x a - f a) v := by exact_mod_cast he
    change G.indegree p v + G.coverSplitFlow x f (.inr (v, false)) =
      G.outdegree p v + G.coverSplitFlow x f (.inr (v, true))
    change G.indegree (fun a => x a - f a) v + G.coverSplitFlow x f (.inr (v, false)) =
      G.outdegree (fun a => x a - f a) v + G.coverSplitFlow x f (.inr (v, true)) at h
    linarith

omit [Fintype V] in
theorem splitWithUpper_nonneg (x f p : A → ℚ)
    (hf : ∀ a, 0 ≤ f a) (hp : ∀ a, 0 ≤ p a) :
    ∀ e, 0 ≤ G.splitWithUpper x f p e := by
  rintro (⟨a, b⟩ | ⟨v, b⟩)
  · cases b
    · exact hf a
    · exact hp a
  · cases b <;> exact le_max_right ..

omit [Fintype V] in
theorem coverSplit_no_up (x f : A → ℚ) (rank : V → ℕ) (B : Set V)
    (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (v : V) (hv : v ∉ B) : G.coverSplitFlow x f (.inr (v, false)) = 0 := by
  have h := hf.divergence_nonneg v hv
  rw [G.rational_divergence] at h
  have hh : (0 : ℚ) ≤ G.outdegree f v - G.indegree f v := by exact_mod_cast h
  exact max_eq_right (by linarith)

theorem cover_upper_no_sources (x f : A → ℚ) (rank : V → ℕ) (B : Set V)
    (hx : G.Balanced x) (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (v : V) (hv : v ∉ B) :
    G.outdegree (fun a => (↑(x a - f a) : ℝ)) v ≤
      G.indegree (fun a => (↑(x a - f a) : ℝ)) v := by
  have hb := G.coverSplitFlow_balanced (f := f) hx (v, true)
  rw [G.coverSplit_indegree, G.coverSplit_outdegree] at hb
  change G.indegree (fun a => x a - f a) v + G.coverSplitFlow x f (.inr (v, false)) =
    G.outdegree (fun a => x a - f a) v + G.coverSplitFlow x f (.inr (v, true)) at hb
  rw [G.coverSplit_no_up x f rank B hf v hv, add_zero] at hb
  have h : G.outdegree (fun a => x a - f a) v ≤ G.indegree (fun a => x a - f a) v := by
    rw [hb]
    exact le_add_of_nonneg_right (le_max_right ..)
  have he : G.divergence (fun a => (↑(x a - f a) : ℝ)) v ≤ 0 := by
    rw [G.rational_divergence]
    exact_mod_cast sub_nonpos.mpr h
  exact sub_nonpos.mp he

/-- The small-atom reoptimization supplies the concrete selected paths
and pays for all port pairs from the removed paths alone. -/
theorem small_atom_cover_paths (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (x f : A → ℚ) (c : A → ℝ) (rank : V → ℕ) (B W : Set V) (hub : V)
    (hW : W ⊆ Bᶜ) (hhub : hub ∈ W) (hx : G.Balanced x)
    (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (hsmall : G.incoming (fun a => (↑(x a - f a) : ℝ)) W < 1 / 2)
    (hcut : ∀ S : Set V, S.Nonempty → S ⊆ W → 1 ≤ G.incoming (fun a => (x a : ℝ)) S)
    (hcost : ∀ a, G.tail a ∈ W → G.head a ∈ W → 0 ≤ c a) :
    ∃ p : A → ℚ,
      (∀ a, 0 ≤ p a ∧ p a ≤ x a) ∧
      (∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p a = x a - f a) ∧
      (∀ v, G.divergence (fun a => (p a : ℝ)) v =
        G.divergence (fun a => (↑(x a - f a) : ℝ)) v) ∧
      G.CoverAcyclic p W ∧
      let z := G.coverSplitFlow x (fun a => x a - p a)
      ∃ (F : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W)) (a b : V → ℝ),
        (∀ e, F.removed e + F.incoming e + F.outgoing e ≤ z e) ∧
        (∀ j, (G.coverSplit.tail (F.routes j).exit).2 = false) ∧
        (∑ j, (a (G.coverSplit.head (F.routes j).entry).1 +
          b (G.coverSplit.tail (F.routes j).exit).1)) / (2 * (F.scale : ℝ)) ≤
          cost (coverSplitCost c) (fun e => (F.removed e : ℝ)) ∧
        ∀ i j, ∃ R : G.Walk (G.coverSplit.head (F.routes i).entry).1
            (G.coverSplit.tail (F.routes j).exit).1,
          R.vertices ⊆ W ∧ R.vertexList.Nodup ∧
          multisetCost c R.counts ≤ a (G.coverSplit.head (F.routes i).entry).1 +
            b (G.coverSplit.tail (F.routes j).exit).1 := by
  let g (a : A) := x a - f a
  have hbox (a : A) : 0 ≤ g a ∧ g a ≤ x a := by
    have h₁ : 0 ≤ f a := by exact_mod_cast hf.nonneg a
    have h₂ : f a ≤ x a := by exact_mod_cast hf.le_flow a
    exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩
  obtain ⟨p, hp, hb, hd, hac, hlower⟩ := G.cover_small_atom lp x g W ⟨hub, hhub⟩ hbox
    (fun v hv => G.cover_upper_no_sources x f rank B hx hf v (hW hv)) hsmall hcut
  let low (a : A) := x a - p a
  let z := G.coverSplitFlow x low
  have hLowDiv (v : V) : G.outdegree low v - G.indegree low v =
      G.outdegree f v - G.indegree f v := by
    have h₁ : (fun a => (low a : ℝ)) = fun a => (x a : ℝ) - (p a : ℝ) :=
      funext fun a => Rat.cast_sub ..
    have h₂ : (fun a => (g a : ℝ)) = fun a => (x a : ℝ) - (f a : ℝ) :=
      funext fun a => Rat.cast_sub ..
    have he : G.divergence (fun a => (low a : ℝ)) v =
        G.divergence (fun a => (f a : ℝ)) v := by
      rw [h₁, G.divergence_sub, hd, h₂, G.divergence_sub]
      ring
    rw [G.rational_divergence, G.rational_divergence] at he
    exact_mod_cast he
  have hn (e) : 0 ≤ z e := by
    rcases e with ⟨a, b⟩ | ⟨v, b⟩
    · cases b
      · exact sub_nonneg.mpr (hp a).2
      · change 0 ≤ x a - (x a - p a)
        linarith [(hp a).1]
    · cases b <;> exact le_max_right ..
  have hup (v : V) (hv : v ∈ W) : z (.inr (v, false)) = 0 := by
    have h := G.coverSplit_no_up x f rank B hf v (hW hv)
    change max (G.indegree low v - G.outdegree low v) 0 = 0
    have he : G.indegree low v - G.outdegree low v = G.indegree f v - G.outdegree f v := by
      linarith [hLowDiv v]
    rw [he]
    exact h
  obtain ⟨F, huse, hF⟩ := G.small_upper_crossings maxflow z (G.coverSplitFlow_balanced hx) hn
    W hub hhub hup hlower
  obtain ⟨a, b, hprice, hRepair⟩ := G.cover_crossing_prices c hcost F (fun _ => (hub, false))
    (fun _ => .nil hub) (fun _ => .nil hub) (fun j => (hF j).1)
    (fun _ => Set.singleton_subset_iff.mpr hhub) (fun _ => Set.singleton_subset_iff.mpr hhub)
    (fun _ => 0) (by simp) (by simp [Walk.counts, Walk.arcs])
  refine ⟨p, hp, hb, hd, hac, F, a, b, huse, fun j => (hF j).2, ?_, hRepair⟩
  simpa [cost] using hprice

/-- The capped optimization supplies an actual upper-entering
family. The separate internal circulation is used for prices and
removed from the base split circulation. -/
theorem capped_cover_paths (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (x f p₀ : A → ℚ) (c : A → ℝ) (rank : V → ℕ) (B W capped : Set V) (hub : V)
    (hW : W ⊆ Bᶜ) (hhub : hub ∈ W) (hx : G.Balanced x)
    (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (hbox : ∀ a, 0 ≤ p₀ a ∧ p₀ a ≤ x a - f a)
    (hboundary : ∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p₀ a = x a - f a)
    (hdiv : ∀ v, G.divergence (fun a => (↑(x a - f a) : ℝ)) v =
      G.divergence (fun a => (p₀ a : ℝ)) v)
    (hcap : ∀ v ∈ capped, G.indegree (fun a => (p₀ a : ℝ)) v ≤ 1 / 2)
    (hcut : ∀ S : Set V, S.Nonempty → S ⊆ W →
      1 / 2 ≤ G.incoming (fun a => (↑(x a - f a) : ℝ)) S)
    (hcost : ∀ a, G.tail a ∈ W → G.head a ∈ W → 0 ≤ c a) :
    ∃ p : A → ℚ,
      (∀ a, 0 ≤ p a ∧ p a ≤ x a - f a) ∧
      (∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p a = x a - f a) ∧
      (∀ v, G.divergence (fun a => (p a : ℝ)) v =
        G.divergence (fun a => (↑(x a - f a) : ℝ)) v) ∧
      (∀ v ∈ capped, G.indegree (fun a => (p a : ℝ)) v ≤ 1 / 2) ∧
      let k (a : A) := x a - f a - p a
      let z := G.splitWithUpper x f p
      ∃ (F : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W)) (a b : V → ℝ),
        (∀ e, F.removed e + F.incoming e + F.outgoing e ≤ z e) ∧
        (∀ j, (G.coverSplit.head (F.routes j).entry).2 = true) ∧
        (∑ j, (a (G.coverSplit.head (F.routes j).entry).1 +
          b (G.coverSplit.tail (F.routes j).exit).1)) / (2 * (F.scale : ℝ)) ≤
          cost (coverSplitCost c) (fun e => (F.removed e : ℝ)) + cost c (fun a => (k a : ℝ)) ∧
        ∀ i j, ∃ R : G.Walk (G.coverSplit.head (F.routes i).entry).1
            (G.coverSplit.tail (F.routes j).exit).1,
          R.vertices ⊆ W ∧ R.vertexList.Nodup ∧
          multisetCost c R.counts ≤ a (G.coverSplit.head (F.routes i).entry).1 +
            b (G.coverSplit.tail (F.routes j).exit).1 := by
  let g (a : A) := x a - f a
  have hflow (v : V) (hv : v ∈ W) :
      G.outdegree (fun a => (p₀ a : ℝ)) v ≤ G.indegree (fun a => (p₀ a : ℝ)) v := by
    have h := G.cover_upper_no_sources x f rank B hx hf v (hW hv)
    have he := hdiv v
    unfold divergence at he
    linarith
  obtain ⟨p, hp⟩ := G.capped_connector_rational lp g p₀ W capped hub hhub hbox hcap hflow hdiv hcut
  have hp0 (a : A) : 0 ≤ p a := by exact_mod_cast ConnectorFace.nonneg G hp a
  have hpLe (a : A) : p a ≤ g a := by exact_mod_cast ConnectorFace.le_capacity G hp a
  have hd (v : V) : G.divergence (fun a => (p a : ℝ)) v = G.divergence (fun a => (g a : ℝ)) v :=
    (hp.same_divergence v).trans (hdiv v).symm
  have hb (a : A) (ha : ¬(G.tail a ∈ W ∧ G.head a ∈ W)) : p a = g a := by
    have h : p a = p₀ a := by exact_mod_cast hp.same_boundary a ha
    exact h.trans (hboundary a ha)
  let k (a : A) := g a - p a
  let z := G.splitWithUpper x f p
  have hk (a : A) : 0 ≤ k a := sub_nonneg.mpr (hpLe a)
  have hkBal : G.Balanced k := by
    intro v
    have h : G.divergence (fun a => (k a : ℝ)) v = 0 := by
      rw [show (fun a => (k a : ℝ)) = (fun a => (g a : ℝ) - (p a : ℝ)) from
        funext fun a => Rat.cast_sub .., G.divergence_sub, hd, sub_self]
    rw [G.rational_divergence] at h
    have he : G.outdegree k v - G.indegree k v = 0 := by exact_mod_cast h
    exact (sub_eq_zero.mp he).symm
  have hkInt (a : A) (ha : 0 < k a) : G.tail a ∈ W ∧ G.head a ∈ W := by
    by_contra hn
    have he : k a = 0 := sub_eq_zero.mpr (hb a hn).symm
    exact (ne_of_gt ha) he
  have hz : ∀ e, 0 ≤ z e := G.splitWithUpper_nonneg x f p (fun a => by exact_mod_cast hf.nonneg a) hp0
  have hup (v : V) (hv : v ∈ W) : z (.inr (v, false)) = 0 :=
    G.coverSplit_no_up x f rank B hf v (hW hv)
  have hCuts (S T : Set V) (hs : hub ∈ S) (hST : S ⊆ T) (hTW : T ⊆ W) :
      1 / 2 ≤ G.incoming k S + G.incoming (fun a => z (.inl (a, true))) T := by
    have he := ConnectorFace.cut G hp S T hs hST hTW
    change (1 / 2 : ℝ) ≤ G.incoming (fun a => (g a : ℝ) - (p a : ℝ)) S +
      G.incoming (fun a => (p a : ℝ)) T at he
    rw [show (fun a => (g a : ℝ) - (p a : ℝ)) = (fun a => (k a : ℝ)) from
      funext fun a => (Rat.cast_sub ..).symm, G.rational_incoming, G.rational_incoming] at he
    have hHalf : (↑(1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [← hHalf, ← Rat.cast_add] at he
    exact_mod_cast he
  obtain ⟨F, switch, toHub, fromHub, huse, hF, hdetour⟩ :=
    G.capped_crossings maxflow z k W hub hhub hz hk (G.splitWithUpper_balanced x f p hx hd) hkBal
      hkInt hup hCuts
  obtain ⟨a, b, hprice, hRepair⟩ := G.cover_crossing_prices c hcost F (fun j => (switch j, true))
    toHub fromHub (fun j => (hF j).1) (fun j => (hF j).2.2.1) (fun j => (hF j).2.2.2) k hkInt hdetour
  exact ⟨p, fun a => ⟨hp0 a, hpLe a⟩, hb, hd, ConnectorFace.cap G hp, F, a, b,
    huse, fun j => (hF j).2.1, hprice, hRepair⟩

end ATSP.Network

namespace ATSP.Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)

/-- The selected boundary walks and their repair prices for a part
that needs an auxiliary. -/
structure PricedCoverPaths (W : Set V) (z : L → ℚ) (c : A → ℝ) (credit : ℝ) where
  paths : G.coverSplit.CoverPathFamily (Prod.fst ⁻¹' W)
  capacity : ∀ e, paths.removed e + paths.incoming e + paths.outgoing e ≤ z e
  enterPrice : V → ℝ
  exitPrice : V → ℝ
  price : (∑ j, (enterPrice (G.coverSplit.head (paths.routes j).entry).1 +
      exitPrice (G.coverSplit.tail (paths.routes j).exit).1)) / (2 * (paths.scale : ℝ)) ≤
      cost (coverSplitCost c) (fun e => (paths.removed e : ℝ)) + credit
  repair : ∀ i j, ∃ R : G.Walk (G.coverSplit.head (paths.routes i).entry).1
      (G.coverSplit.tail (paths.routes j).exit).1,
    R.vertices ⊆ W ∧ R.vertexList.Nodup ∧
    multisetCost c R.counts ≤ enterPrice (G.coverSplit.head (paths.routes i).entry).1 +
      exitPrice (G.coverSplit.tail (paths.routes j).exit).1

omit [Fintype V] in
private theorem cancel_divergence (x p : A → ℚ) (h : G.Balanced (fun a => x a - p a)) (v : V) :
    G.divergence (fun a => (x a : ℝ)) v = G.divergence (fun a => (p a : ℝ)) v := by
  have hb : G.divergence (fun a => (↑(x a - p a) : ℝ)) v = 0 := by
    rw [G.rational_divergence]
    have he := h v
    rw [he, sub_self, Rat.cast_zero]
  rw [show (fun a => (↑(x a - p a) : ℝ)) = fun a => (x a : ℝ) - (p a : ℝ) from
    funext fun a => Rat.cast_sub .., G.divergence_sub] at hb
  linarith

/-- Choose the manuscript's branch by probing the acyclic upper
flow. Each case retains the actual flows and ports it constructs. -/
theorem cover_part_branches (lp : CoverLinearProgramming) (maxflow : CoverMaxFlow)
    (x f : A → ℚ) (c : A → ℝ) (rank : V → ℕ) (B Z W atom : Set V)
    (hx : G.Balanced x) (hf : G.Witness rank B (fun a => (x a : ℝ)) (fun a => (f a : ℝ)))
    (hW : W.Nonempty) (hWB : W ⊆ Bᶜ)
    (hAtom : atom.Nonempty) (hAtomW : atom ⊆ W)
    (hMin : ∀ S : Set V, S.Nonempty → S ⊆ W →
      G.incoming (fun a => (↑(x a - f a) : ℝ)) atom ≤
        G.incoming (fun a => (↑(x a - f a) : ℝ)) S)
    (hCut : ∀ S : Set V, S.Nonempty → S ⊆ W → 1 ≤ G.incoming (fun a => (x a : ℝ)) S)
    (hCost : ∀ a, G.tail a ∈ W → G.head a ∈ W → 0 ≤ c a) :
    let g (a : A) := x a - f a
    (∃ p : A → ℚ,
      (∀ a, 0 ≤ p a ∧ p a ≤ g a) ∧
      (∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p a = g a) ∧
      (∀ v, G.divergence (fun a => (p a : ℝ)) v = G.divergence (fun a => (g a : ℝ)) v) ∧
      G.CoverAcyclic p W ∧
      ∃ v : V × Bool, v.1 ∈ W ∧ 1 / 2 ≤ G.coverSplit.indegree (G.splitWithUpper x f p) v) ∨
    (∃ p : A → ℚ,
      (∀ a, 0 ≤ p a ∧ p a ≤ x a) ∧
      (∀ a, ¬(G.tail a ∈ atom ∧ G.head a ∈ atom) → p a = g a) ∧
      (∀ v, G.divergence (fun a => (p a : ℝ)) v = G.divergence (fun a => (g a : ℝ)) v) ∧
      G.CoverAcyclic p atom ∧ G.incoming (fun a => (↑(g a) : ℝ)) atom < 1 / 2 ∧
      (∀ v ∈ W, G.coverSplit.indegree (G.splitWithUpper x f g) (v, false) < 1 / 2) ∧
      ∃ data : G.PricedCoverPaths atom (G.coverSplitFlow x (fun a => x a - p a)) c 0,
        ∀ j, (G.coverSplit.tail (data.paths.routes j).exit).2 = false) ∨
    (∃ p : A → ℚ,
      (∀ a, 0 ≤ p a ∧ p a ≤ g a) ∧
      (∀ a, ¬(G.tail a ∈ W ∧ G.head a ∈ W) → p a = g a) ∧
      (∀ v, G.divergence (fun a => (p a : ℝ)) v = G.divergence (fun a => (g a : ℝ)) v) ∧
      (∀ v ∈ Z ∩ W, G.indegree (fun a => (p a : ℝ)) v ≤ 1 / 2) ∧
      (∀ v ∈ W, G.coverSplit.indegree (G.splitWithUpper x f g) (v, false) < 1 / 2) ∧
      ∃ data : G.PricedCoverPaths W (G.splitWithUpper x f p) c
        (cost c (fun a => (↑(g a - p a) : ℝ))),
        ∀ j, (G.coverSplit.head (data.paths.routes j).entry).2 = true) := by
  let g (a : A) := x a - f a
  change _ ∨ _ ∨ _
  have hg (a : A) : 0 ≤ g a := sub_nonneg.mpr (by exact_mod_cast hf.le_flow a)
  obtain ⟨p₀, hp₀, hb, hk, hac⟩ := G.cover_cancel_cycles g hg W
  have hd := G.cancel_divergence g p₀ hk
  let probe := G.splitWithUpper x f p₀
  by_cases hForce : ∃ v : V × Bool, v.1 ∈ W ∧ 1 / 2 ≤ G.coverSplit.indegree probe v
  · exact Or.inl ⟨p₀, hp₀, hb, fun v => (hd v).symm, hac, hForce⟩
  have hLower (v : V) (hv : v ∈ W) :
      G.coverSplit.indegree (G.splitWithUpper x f g) (v, false) < 1 / 2 := by
    have h := lt_of_not_ge (fun hh => hForce ⟨(v, false), hv, hh⟩)
    rw [G.coverSplit_indegree] at h ⊢
    exact h
  by_cases hSmall : G.incoming (fun a => (g a : ℝ)) atom < 1 / 2
  · obtain ⟨hub, hhub⟩ := hAtom
    obtain ⟨p, hp, hb, hd, hac, F, a, b, hUse, hExit, hPrice, hRep⟩ :=
      G.small_atom_cover_paths lp maxflow x f c rank B atom hub (hAtomW.trans hWB) hhub hx hf hSmall
        (fun S hS hSA => hCut S hS (hSA.trans hAtomW))
        (fun e ht hh => hCost e (hAtomW ht) (hAtomW hh))
    exact Or.inr (Or.inl ⟨p, hp, hb, hd, hac, hSmall, hLower,
      ⟨F, hUse, a, b, by simpa only [add_zero] using hPrice, hRep⟩, hExit⟩)
  · obtain ⟨hub, hhub⟩ := hW
    have hCap (v : V) (hv : v ∈ Z ∩ W) :
        G.indegree (fun a => (p₀ a : ℝ)) v ≤ 1 / 2 := by
      have h := lt_of_not_ge (fun hh => hForce ⟨(v, true), hv.2, hh⟩)
      rw [G.coverSplit_indegree] at h
      change G.indegree p₀ v + G.coverSplitFlow x f (.inr (v, false)) < 1 / 2 at h
      rw [G.coverSplit_no_up x f rank B hf v (hWB hv.2), add_zero] at h
      have he : G.indegree (fun a => (p₀ a : ℝ)) v = (↑(G.indegree p₀ v) : ℝ) := by
        unfold indegree
        simp only [← Rat.coe_castHom, map_sum]
        exact Finset.sum_congr rfl fun a _ => by split <;> simp_all
      rw [he]
      have hhalf : (↑(1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      rw [← hhalf]
      exact_mod_cast h.le
    obtain ⟨p, hp, hb, hd, hcap, F, a, b, hUse, hEnter, hPrice, hRep⟩ :=
      G.capped_cover_paths lp maxflow x f p₀ c rank B W (Z ∩ W) hub hWB hhub hx hf hp₀ hb hd hCap
        (fun S hS hSW => (le_of_not_gt hSmall).trans (hMin S hS hSW)) hCost
    exact Or.inr (Or.inr ⟨p, hp, hb, hd, hcap, hLower, ⟨F, hUse, a, b, hPrice, hRep⟩, hEnter⟩)

end ATSP.Network

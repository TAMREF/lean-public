import ATSP.LaminarPaths

open scoped BigOperators
open Classical

namespace ATSP

/-- Rational linear programming for the transportation constraints, in
primal-dual form. The feasible polytope has rational marginals, so a
linear objective attains its minimum at a rational coupling. -/
def TransportationLP : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] (p : U → ℚ) (r : V → ℚ) (C : U → V → ℝ),
    (Nonempty (Coupling (fun u => (p u : ℝ)) (fun v => (r v : ℝ)))) →
    ∃ (q : U → V → ℚ) (Q : Coupling (fun u => (p u : ℝ)) (fun v => (r v : ℝ))),
      (∀ u v, Q.mass u v = (q u v : ℝ)) ∧
      ∃ a b, (∀ u v, a u + b v ≤ C u v) ∧
        endpointValue (fun u => (p u : ℝ)) (fun v => (r v : ℝ)) a b = transportCost Q.mass C

namespace Network

variable {V A : Type} [Fintype V] [Fintype A] (G : Network V A)

noncomputable section

def StronglyLaminar.entryMass (D : G.StronglyLaminar) (W : Finset V) (v : ↥(W : Set V)) : ℚ :=
  ∑ a, if G.enters (↑W : Set V) a ∧ G.head a = v.1 then D.x a else 0

def StronglyLaminar.exitMass (D : G.StronglyLaminar) (W : Finset V) (v : ↥(W : Set V)) : ℚ :=
  ∑ a, if G.enters (↑W : Set V)ᶜ a ∧ G.tail a = v.1 then D.x a else 0

omit [Fintype V] in
private theorem sum_boundary_ports (W : Finset V) (S : Set V)
    (endpoint : A → V) (h : ∀ a, G.enters S a → endpoint a ∈ W) (x : A → ℚ) :
    (∑ v : ↥(W : Set V), ∑ a, if G.enters S a ∧ endpoint a = v.1 then x a else 0) =
      G.incoming x S := by
  rw [Finset.sum_comm]
  unfold incoming
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : G.enters S a
  · rw [if_pos ha, Finset.sum_eq_single ⟨endpoint a, h a ha⟩]
    · simp [ha]
    · intro v _ hv
      have hne : endpoint a ≠ v.1 := fun he => hv (Subtype.ext he.symm)
      simp [ha, hne]
    · simp
  · simp [ha]

omit [Fintype V] in
theorem StronglyLaminar.entryMass_total (D : G.StronglyLaminar)
    (W : Finset V) (hW : W ∈ D.family) : ∑ v, D.entryMass G W v = 1 := by
  exact (G.sum_boundary_ports W (↑W : Set V) G.head (fun _ h => h.2) D.x).trans (D.tight W hW)

theorem StronglyLaminar.exitMass_total (D : G.StronglyLaminar)
    (W : Finset V) (hW : W ∈ D.family) : ∑ v, D.exitMass G W v = 1 := by
  have hcut (S : Set V) : (↑(G.incoming D.x S : ℚ) : ℝ) = G.incoming (fun a => (D.x a : ℝ)) S := by
    unfold incoming
    change (Rat.castHom ℝ) (∑ a, if G.enters S a then D.x a else 0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split <;> simp
  have hb := G.cut_balance D.feasible.2.1 (↑W : Set V)
  rw [← hcut, ← hcut, D.tight W hW, Rat.cast_one] at hb
  have ho : G.incoming D.x (↑W : Set V)ᶜ = 1 := by exact_mod_cast hb.symm
  exact (G.sum_boundary_ports W (↑W : Set V)ᶜ G.tail (fun _ h => by
    simpa using h.1) D.x).trans ho

/-- Solve both transportation problems on the canonical paths of a proper
region. Zero-marginal ports may be included, and the bounded forward dual
covers all of them. The reverse coupling is rational for the exterior. -/
theorem LaminarPaths.transport_values (lp : TransportationLP)
    (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
    (W : Finset V) (hW : W ∈ D.family) (d : ℝ)
    (hdiameter : ∀ u v, P.augmentedCost G D ⟨W, Or.inl hW⟩ u v ≤ d) :
    let p := fun u => (D.entryMass G W u : ℝ)
    let r := fun v => (D.exitMass G W v : ℝ)
    let c (u v : ↥(W : Set V)) := multisetCost (D.arcCost G) (P.path ⟨W, Or.inl hW⟩ u v).counts
    let h := fun u : ↥(W : Set V) => D.endpointWeight G W u.1
    ∃ (Qf : Coupling p r) (Qr : Coupling r p) (reverse : ↥(W : Set V) → ↥(W : Set V) → ℚ)
      (a b : ↥(W : Set V) → ℝ),
      (∀ v u, Qr.mass v u = (reverse v u : ℝ)) ∧
      (∀ u, -(d / 2) ≤ a u ∧ a u ≤ d / 2) ∧
      (∀ v, -(d / 2) ≤ b v ∧ b v ≤ d / 2) ∧
      (∀ u v, a u + b v ≤ c u v) ∧
      endpointValue p r a b = transportCost Qf.mass c ∧
      (∀ Q : Coupling r p, transportCost Qr.mass c ≤ transportCost Q.mass c) ∧
      transportCost Qf.mass c + endpointValue p r h h ≤ d ∧
      transportCost Qr.mass c + endpointValue p r h h ≤ d := by
  let T := ↥(W : Set V)
  obtain ⟨v, hv⟩ := D.laminar.1 W hW
  letI : Nonempty T := ⟨⟨v, hv⟩⟩
  let p := fun u => (D.entryMass G W u : ℝ)
  let r := fun v => (D.exitMass G W v : ℝ)
  let c (u v : T) := multisetCost (D.arcCost G) (P.path ⟨W, Or.inl hW⟩ u v).counts
  let h (u : T) := D.endpointWeight G W u.1
  have hp : ∑ u, p u = 1 := by
    have he := congrArg (Rat.castHom ℝ) (D.entryMass_total G W hW)
    rw [map_sum, map_one] at he
    exact he
  have hr : ∑ v, r v = 1 := by
    have he := congrArg (Rat.castHom ℝ) (D.exitMass_total G W hW)
    rw [map_sum, map_one] at he
    exact he
  have hpn (u : T) : 0 ≤ p u := by
    apply Rat.cast_nonneg.mpr
    unfold StronglyLaminar.entryMass
    apply Finset.sum_nonneg
    intro a _
    split
    · exact (D.support a).le
    · exact le_rfl
  have hrn (v : T) : 0 ≤ r v := by
    apply Rat.cast_nonneg.mpr
    unfold StronglyLaminar.exitMass
    apply Finset.sum_nonneg
    intro a _
    split
    · exact (D.support a).le
    · exact le_rfl
  let P0 : Coupling p r := {
    mass := fun u v => p u * r v
    nonneg := fun u v => mul_nonneg (hpn u) (hrn v)
    row := by intro u; rw [← Finset.mul_sum, hr, mul_one]
    col := by intro v; rw [← Finset.sum_mul, hp, one_mul] }
  let R0 : Coupling r p := {
    mass := fun v u => P0.mass u v
    nonneg := fun v u => P0.nonneg u v
    row := P0.col
    col := P0.row }
  obtain ⟨-, Qf, -, a, b, hab, hdual⟩ := lp (D.entryMass G W) (D.exitMass G W) c ⟨P0⟩
  obtain ⟨rev, Qr, hrev, a', b', hab', hd'⟩ := lp (D.exitMass G W) (D.entryMass G W) c ⟨R0⟩
  have haug (u v : T) : c u v + (h u + h v) ≤ d := by
    have he := hdiameter u v
    unfold LaminarPaths.augmentedCost at he
    dsimp [c, h]
    linarith
  have hc (u v : T) : 0 ≤ c u v ∧ c u v ≤ d := by
    refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg (D.arcCost_nonneg G a) (by positivity), ?_⟩
    linarith [haug u v, D.endpointWeight_nonneg G W u.1, D.endpointWeight_nonneg G W v.1]
  obtain ⟨a0, b0, ha0, hb0, hf0, hd0⟩ := bounded_endpoint_prices Qf hc hab hdual
  refine ⟨Qf, Qr, rev, a0, b0, hrev, ha0, hb0, hf0, hd0,
    fun Q => hd' ▸ Q.weak_duality hab', Qf.transport_range hp haug, ?_⟩
  have hsym : endpointValue p r h h = endpointValue r p h h := add_comm ..
  rw [hsym]
  exact Qr.transport_range hr haug

/-- A private vertex is introduced only for a positive entry of the
rational reverse coupling. The label keeps both original ports. -/
abbrev ReturnLabel {T : Type} (mass : T → T → ℚ) :=
  {p : T × T // 0 < mass p.1 p.2}

instance {T : Type} [Fintype T] (mass : T → T → ℚ) : Fintype (ReturnLabel mass) :=
  Fintype.ofFinite _

private theorem sum_return_labels {T : Type} [Fintype T] (q : T → T → ℚ)
    (h : ∀ u v, 0 ≤ q u v) (s : T × T → Prop) [DecidablePred s] :
    (∑ p : ReturnLabel q, if s p.1 then q p.1.1 p.1.2 else 0) =
      ∑ p : T × T, if s p then q p.1 p.2 else 0 := by
  let f (p : T × T) := if s p then q p.1 p.2 else 0
  let t : Finset (T × T) := Finset.univ.filter (fun p => 0 < q p.1 p.2)
  change (∑ p : ReturnLabel q, f p.1) = ∑ p : T × T, f p
  rw [← Finset.sum_subtype t (fun p => by simp [t]) f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : 0 < q p.1 p.2
  · exact if_pos hp
  · have hz : q p.1 p.2 = 0 := le_antisymm (le_of_not_gt hp) (h p.1 p.2)
    simp [f, hz]

/-- Restricting to positive private labels preserves both original
marginals, including the equations at zero-marginal ports. -/
theorem reverse_label_marginals {T : Type} [Fintype T] [DecidableEq T] (p r : T → ℚ)
    (Q : Coupling (fun v => (r v : ℝ)) (fun u => (p u : ℝ)))
    (q : T → T → ℚ) (hq : ∀ v u, Q.mass v u = (q v u : ℝ)) :
    (∀ u, (∑ j : ReturnLabel q, if j.1.2 = u then q j.1.1 j.1.2 else 0) = p u) ∧
    (∀ v, (∑ j : ReturnLabel q, if j.1.1 = v then q j.1.1 j.1.2 else 0) = r v) := by
  classical
  have hnon (v u : T) : 0 ≤ q v u := Rat.cast_nonneg.mp (hq v u ▸ Q.nonneg v u)
  have hrow (v : T) : ∑ u, q v u = r v := by
    apply Rat.cast_injective (α := ℝ)
    change Rat.castHom ℝ (∑ u, q v u) = (r v : ℝ)
    rw [map_sum]
    simpa only [Rat.coe_castHom, ← hq] using Q.row v
  have hcol (u : T) : ∑ v, q v u = p u := by
    apply Rat.cast_injective (α := ℝ)
    change Rat.castHom ℝ (∑ v, q v u) = (p u : ℝ)
    rw [map_sum]
    simpa only [Rat.coe_castHom, ← hq] using Q.col u
  constructor
  · intro u
    rw [sum_return_labels q hnon (fun p => p.2 = u), Fintype.sum_prod_type, ← hcol u]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp
  · intro v
    rw [sum_return_labels q hnon (fun p => p.1 = v), Fintype.sum_prod_type, ← hrow v]
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ hu
      simp [hu]
    · simp


end

end Network
end ATSP

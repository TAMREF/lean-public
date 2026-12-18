import DirectedSteiner.Counting.Coverage

/-! Normalized coverage and recovery for every choice of retained parents. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

private theorem combine {m k r d p s a c l : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hm : 0 ≤ m) (he : k = m*s)
    (ha : a ≤ l) (hl : 1/k ≤ l) (hr : r ≤ m*a*d + p) (hc : d+p*s ≤ c) :
    r/k ≤ l * (c/s) := by
  have h₁ := (div_le_iff₀ hk).mp hl
  have hl' : 0 ≤ l := (by positivity : 0 ≤ 1/k).trans hl
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ m*a*d + p := hr
    _ ≤ m*l*d + p*(l*k) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hm) hd)
        (le_mul_of_one_le_right hp h₁)
    _ = m*l*(d+p*s) := by rw [he]; ring
    _ ≤ m*l*c := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [he]; field_simp

variable [Fintype W] [Fintype C] [Nonempty C] [Fintype Z] [∀ i, Fintype (V i)]
    {P : Protocol V Z W C B} {A R : Finset (Edge V Z W C)} {η₀ η₁ : ℝ}

def normalized (P : Protocol V Z W C B) (A : Finset (Edge V Z W C)) : ℝ :=
  (P.graph.cost A : ℝ) / normalizer h W

theorem coverage_bound (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) (hu : UniqueParents A)
    (hn : ¬ Found ok) :
    P.graph.fraction A ≤ threshold h W C η₀ η₁ * P.normalized A := by
  refine combine (Nat.cast_pos.mpr H.terminals) (Nat.cast_pos.mpr H.positive)
    (Nat.cast_nonneg (ordinary A)) (Nat.cast_nonneg (backups A).card)
    (show (0:ℝ) ≤ Fintype.card C * (Fintype.card W:ℝ) by positivity)
    ?_ (le_max_right _ (η₀+η₁)) (le_max_left ..) (raw_count H ok hu hn) ?_
  · rw [count_terminals,H.expand,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  · exact_mod_cast charged H A

def Pruning (P : Protocol V Z W C B) (A R : Finset (Edge V Z W C)) :=
  R ⊆ A ∧ P.graph.Tree R ∧ ∀ v, Reach origin R v ↔ Reach origin A v

/-- Test the unique history of each reached final state of any pruning.
In particular, the recovery criterion does not test terminal responses. -/
theorem recovery (H : P.Laws η₀ η₁) (hp : P.Pruning A R)
    (hf : threshold h W C η₀ η₁ * P.normalized A < P.graph.fraction A) :
    Found hp.2.1.1 := by
  by_contra hn
  have he : P.graph.reached R = P.graph.reached A := by
    ext t
    rw [Layered.mem_reached,Layered.mem_reached]
    exact hp.2.2 _
  have hf' := coverage_bound H hp.2.1.1 hp.2.1.2.1 hn
  rw [Layered.fraction,he] at hf'
  exact hf.not_ge (hf'.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (P.graph.monotone hp.1)) (by positivity))
    H.threshold_pos.le))

theorem sound (H : P.Laws η₀ η₁) (ok : P.graph.Valid A)
    (hf : threshold h W C η₀ η₁ * P.normalized A < P.graph.fraction A) :
    ∃ z v, P.Path A z v ∧ P.witness v := by
  obtain ⟨R,hs,ht,he⟩ := P.graph.prune ok
  obtain ⟨z,v,q,hv⟩ := found_path ht.1 (recovery H ⟨hs,ht,he⟩ hf)
  exact ⟨z,v,fun i => ⟨(q i).1,hs (q i).2.1,hs (q i).2.2⟩,hv⟩

end DirectedSteiner.Protocol

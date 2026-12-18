import DirectedSteiner.Counting.Complete

/-! Section 15. Decisions, private paths, and all continuation arcs live in the
same graph as in Section 8. Input predicates only change the price paid
for a decision (or remove it in the availability version). -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models
open Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

/-- A predicate for each stage, true on invalid choices. -/
abbrev Invalid (V : Fin h → Type) := (i : Fin h) → V i → Prop

def violations (bad : Invalid V) (v : History V) :=
  univ.filter fun i => bad i (v i)

variable [Fintype Z] [∀ i, Fintype (V i)]

def penalized (bad : Invalid V) (A : Finset (Edge V Z W C)) :=
  (decisions A).filter fun d => bad d.1 d.2.2

def available (bad : Invalid V) (A : Finset (Edge V Z W C)) :=
  penalized bad A = ∅

variable [Fintype W]

def penalty (bad : Invalid V) (A : Finset (Edge V Z W C)) :=
  ∑ d ∈ penalized bad A, fee W d.1

def cost (P : Protocol V Z W C B) (bad : Invalid V) (Γ : ℝ)
    (A : Finset (Edge V Z W C)) :=
  ((P.graph.cost A : ℝ) + (Γ-1)*(penalty bad A : ℝ)) / normalizer h W

variable {P : Protocol V Z W C B} {A R : Finset (Edge V Z W C)}
  {bad : Invalid V} {Γ : ℝ}

theorem penalty_le (bad : Invalid V) (A : Finset (Edge V Z W C)) :
    penalty bad A ≤ ordinary A :=
  sum_le_sum_of_subset (filter_subset _ _)

omit [Fintype W] in
theorem penalized_mono (bad : Invalid V) (hsub : R ⊆ A) :
    penalized bad R ⊆ penalized bad A := by
  intro d hd
  obtain ⟨hf,hb⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_decisions.mpr (hsub (mem_decisions.mp hf)),hb⟩

theorem cost_mono (P : Protocol V Z W C B) (bad : Invalid V)
    (hΓ : 1 ≤ Γ) (hsub : R ⊆ A) : cost P bad Γ R ≤ cost P bad Γ A := by
  have hp : penalty bad R ≤ penalty bad A := sum_le_sum_of_subset (penalized_mono bad hsub)
  unfold cost
  exact div_le_div_of_nonneg_right (add_le_add (Nat.cast_le.mpr (P.graph.monotone hsub))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (sub_nonneg.mpr hΓ))) (by positivity)

variable [Fintype C] {v : History V} {b : C → B} {η₀ η₁ : ℝ}

theorem planted_eq (H : P.Laws η₀ η₁) (v : History V) (b : C → B) :
    decisions (P.realize v b) = P.planted v := by
  ext d
  rw [mem_decisions,paid,mem_realize,planted_iff H]
  constructor
  · rintro ⟨z,hz,⟨i,_,he⟩ | ⟨_,he,_⟩ | ⟨_,_,he⟩⟩
    · exact ⟨z,hz,i,(Sum.inl.inj (Sum.inr.inj he)).symm⟩
    · cases he
    · cases he
  · rintro ⟨z,hz,i,rfl⟩
    exact ⟨z,hz,Or.inl ⟨i,rfl,rfl⟩⟩

theorem planted_penalized (H : P.Laws η₀ η₁) (v : History V) (b : C → B) (bad : Invalid V) :
    penalized bad (P.realize v b) = (violations bad v).biUnion (P.layerChoices v) := by
  rw [penalized,planted_eq H,planted]
  ext d
  simp only [mem_filter,mem_biUnion,mem_univ,true_and,violations]
  constructor
  · rintro ⟨⟨i,hi⟩,hd⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨i,hd,mem_image.mpr ⟨x,hx,rfl⟩⟩
  · rintro ⟨i,hi,hd⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact ⟨⟨i,mem_image.mpr ⟨x,hx,rfl⟩⟩,hi⟩

theorem planted_penalty (H : P.Laws η₀ η₁) (v : History V) (b : C → B) (bad : Invalid V) :
    penalty bad (P.realize v b) = (violations bad v).card * normalizer h W := by
  rw [penalty,planted_penalized H,sum_biUnion]
  · simp only [layer_price H,sum_const,smul_eq_mul]
  · intro i _ j _ hij
    exact P.planted_disjoint v (mem_univ i) (mem_univ j) hij

/-- If a subtree reaches a vertex, it retains the unique incoming arc. -/
private theorem forceArc {X T : Type} {G : Layered X T} {U D : Finset (X × X)} {x y : X}
    (ht : G.Tree U) (hs : D ⊆ U) (he : (x,y) ∈ U) (hr : Reach G.root D y) :
    Reach G.root D x ∧ (x,y) ∈ D := by
  have ne : y ≠ G.root := by
    have hu := G.up (ht.1 he)
    intro eq
    rw [eq,G.start] at hu
    omega
  obtain ⟨u,hu,hd⟩ := hr.last ne
  obtain rfl := ht.2.1 (hs hd) he
  exact ⟨hu,hd⟩

variable [Nonempty C]

theorem realize_minimal (hb : P.Honest v b)
    (hsub : A ⊆ P.realize v b) (hs : P.graph.Spans A) : A = P.realize v b := by
  have ht := realize_tree hb
  refine Subset.antisymm hsub ?_
  rintro ⟨x,y⟩ he
  obtain ⟨z,hz,hxy⟩ := mem_realize.mp he
  have last (c : C) := forceArc ht hsub
    (mem_realize.mpr (show P.Follows v b (finalAt z) (target (c,P.output c (b c) z))
      from ⟨z,hz,Or.inr (Or.inr ⟨c,rfl,rfl⟩)⟩)) (hs _)
  have q := realize_path hz b
  have reached (j : ℕ) (hj : j ≤ h) :
      Reach P.graph.root A (row z j hj) := by
    refine Nat.decreasingInduction (motive := fun j hj => Reach P.graph.root A (row z j hj))
      ?_ (last (Classical.arbitrary C)).1 hj
    intro j hj ih
    let i : Fin h := ⟨j,hj⟩
    exact (forceArc ht hsub (q i).2.1 (forceArc ht hsub (q i).2.2 ih).1).1
  rcases hxy with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · exact (forceArc ht hsub (q i).2.1 (forceArc ht hsub (q i).2.2
      (reached _ i.isLt)).1).2
  · rw [advance]
    exact (forceArc ht hsub (q i).2.2 (reached _ i.isLt)).2
  · exact (last c).2

/-- Proposition 'tree'. The tree is fixed before the invalidity predicates
and price are chosen. All its arcs are indispensable, including free arcs. -/
theorem tree (H : P.Laws η₀ η₁) (hv : P.witness v) :
    ∃ A, P.graph.Tree A ∧ P.graph.Spans A ∧
      (∀ R ⊆ A, P.graph.Spans R → R = A) ∧
      (∀ bad Γ, cost P bad Γ A = h + (Γ-1)*(violations bad v).card) ∧
      (∀ bad, violations bad v = ∅ → available bad A ∧ P.normalized A = h) := by
  choose b hb hc using H.truthful v hv
  have good : P.Honest v b := fun c => ⟨hb c,hc c⟩
  refine ⟨_,realize_tree good,realize_spans good,fun _ => realize_minimal good,?_,?_⟩
  · intro bad Γ
    rw [cost,realize_bill H,planted_penalty H,Nat.cast_mul,Nat.cast_mul,
      div_eq_iff (Nat.cast_ne_zero.mpr H.positive.ne')]
    ring
  · intro bad hv
    constructor
    · simp [available,planted_penalized H,hv]
    · rw [normalized,realize_bill H,Nat.cast_mul,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr H.positive.ne')]

end DirectedSteiner.Models

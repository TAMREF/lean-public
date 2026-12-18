import DirectedSteiner.Lower.FullRange
import DirectedSteiner.Lower.Separation

/-! The input gives one Boolean value per arc. Extra coordinates outside
the arc set are immaterial to the two graph predicates. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

structure ArcCircuit (X W : Type) where
  root : W
  level : W → ℕ
  val : W → (X × X → Bool) → ℝ
  cut : ℝ
  gate : ∀ w,
    (∃ c, ∀ x, val w x = c) ∨
    (∃ e, ∀ x, val w x = if x e then 1 else 0) ∨
    ∃ a b, level a < level w ∧ level b < level w ∧
      ∃ f : ℝ → ℝ → ℝ, (∀ {x y z t}, x ≤ z → y ≤ t → f x y ≤ f z t) ∧
        ∀ x, val w x = f (val a x) (val b x)

variable {X T W : Type}

def ArcCircuit.accepts (D : ArcCircuit X W) (x : X × X → Bool) :=
  D.cut < D.val D.root x

def DiscountGap (G : Layered X T) (D : ArcCircuit X W) (K : ℕ) (Γ ρ : ℝ) :=
  ∀ x : X × X → Bool, let cost := fun A : Finset (X × X) => ∑ e ∈ A, if x e then 1 else Γ
    ((∃ A, G.Valid A ∧ G.Spans A ∧ cost A ≤ K) → D.accepts x) ∧
    ((∀ A, G.Valid A → G.Spans A → ρ*K < cost A) → ¬ D.accepts x)

def Enabled (O : Finset (X × X)) (x : X × X → Bool) (A : Finset (X × X)) :=
  ∀ e ∈ A, e ∈ O → x e = true

def OptionalGap (G : Layered X T) (O : Finset (X × X)) (D : ArcCircuit X W) (K : ℕ) (ρ : ℝ) :=
  ∀ x : X × X → Bool,
    ((∃ A, G.Valid A ∧ G.Spans A ∧ Enabled O x A ∧ A.card ≤ K) → D.accepts x) ∧
    ((∀ A, G.Valid A → G.Spans A → Enabled O x A → ρ*K < A.card) → ¬ D.accepts x)

def Wired {p : ℕ} {V : Fin p → Type} (map : Invalid V → X × X → Bool) :=
  ∀ e, (∀ bad, map bad e = true) ∨
    ∃ (i : Fin p) (a : V i), ∀ bad, map bad e = if bad i a then false else true

theorem wired_circuit {p : ℕ} {V : Fin p → Type} (D : ArcCircuit X W)
    {map : Invalid V → X × X → Bool} (hm : Wired map) :
    ∃ G : Circuit V W, ∀ bad, G.accepts bad ↔ D.accepts (map bad) := by
  refine ⟨⟨D.root, D.level, fun w bad => D.val w (map bad), D.cut, ?_⟩,
    fun _ => Iff.rfl⟩
  intro w
  rcases D.gate w with ⟨c,hc⟩ | ⟨e,he⟩ | ⟨a,b,ha,hb,f,hf,h⟩
  · exact Or.inl ⟨c,fun bad => hc (map bad)⟩
  · rcases hm e with hu | ⟨i,v,hv⟩
    · refine Or.inl ⟨1,fun bad => ?_⟩
      rw [he,hu]
      rfl
    · refine Or.inr (Or.inl ⟨i,v,fun bad => ?_⟩)
      rw [he,hv]
      by_cases h : bad i v <;> simp [h]
  · exact Or.inr (Or.inr ⟨a,b,ha,hb,f,hf,fun bad => h (map bad)⟩)

end DirectedSteiner.Lower

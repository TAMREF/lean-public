import DirectedSteiner.Lower.Communication
import DirectedSteiner.Lower.SharedCircuit

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

/-- All predicates of success are allowed. The leaf constraints need hold only on these rows. -/
def Thin {X T : Type} {N : ℕ} (G : Layered X T)
    (w : Strings N → X × X → ℝ) (ρ z R : ℝ) :=
  ∀ (b : ℕ) (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E]
    (ok : (X × X → ℝ) → Prop), Selects G ok ρ b r E →
    (↑(2^b*(Fintype.card r+1):ℕ):ℝ) ≤ z →
    ((univ.filter fun y => ok (w y)).card:ℝ) ≤ two R

variable {I X T : Type} [Fintype I] {p d L : ℕ}

def Blocks.Rare (S : Blocks I p d) (f : Invalid (S.Tuple (2^L)) → X × X → Bool)
    (z R : ℝ) :=
  ∀ (W : Type) [Fintype W] (D : ArcCircuit X W),
    (Fintype.card W:ℝ) ≤ z → (∀ x, D.accepts (f (S.positive x))) →
    ((univ.filter fun y : Strings (2^L) =>
      ¬ D.accepts (f (S.negative (fun _ => y)))).card:ℝ) ≤ two R

def Blocks.prices (S : Blocks I p d) (f : Invalid (S.Tuple (2^L)) → X × X → Bool)
    (Γ : ℝ) (y : Strings (2^L)) (e : X × X) : ℝ :=
  if f (S.negative (fun _ => y)) e then 1 else Γ

/-- Both kinds of samples must witness actual cheap trees or expensive spanning subgraphs. -/
def Blocks.Samples (S : Blocks I p d) (G : Layered X T) (K : ℕ) (O : Finset (X × X))
    (f v : Invalid (S.Tuple (2^L)) → X × X → Bool)
    (ξ z R : ℝ) (allowed : ℝ → Prop) :=
  Wired f ∧ Wired v ∧ S.Rare f z R ∧ S.Rare v z R ∧
  (∀ Γ : ℕ, 2 ≤ Γ → allowed Γ →
    (∀ x, ∃ A, G.Valid A ∧ G.Spans A ∧
      (∑ e ∈ A, if f (S.positive x) e then (1:ℝ) else Γ) ≤ K) ∧
    (∀ y A, G.Valid A → G.Spans A →
      (1-ξ)*Γ*K < ∑ e ∈ A, if f (S.negative y) e then (1:ℝ) else Γ) ∧
    Thin G (S.prices f Γ) ((1-ξ)*Γ) (2*z) R) ∧
  (∀ x, ∃ A, G.Valid A ∧ G.Spans A ∧ Enabled O (v (S.positive x)) A ∧ A.card ≤ K) ∧
  (∀ ρ : ℝ, 1 ≤ ρ → allowed ρ → ∀ y A, G.Valid A → G.Spans A →
    Enabled O (v (S.negative y)) A → ρ*K < A.card)

def SharedInputs (ξ u c : ℝ) (p L C g : ℕ) :=
  ∃ (I X T : Type) (fi : Fintype I) (fx : Fintype X) (ft : Fintype T)
    (d : ℕ),
    letI : Fintype I := fi
    letI : Fintype X := fx
    letI : Fintype T := ft
    ∃ (S : Blocks I p d) (G : Layered X T)
    (K : ℕ) (O : Finset (X × X)) (f v : Invalid (S.Tuple (2^L)) → X × X → Bool),
    2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧
    (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧ 0 < K ∧
    O ⊆ G.arcs ∧ G.Spans (G.arcs \ O) ∧
    S.Samples G K O f v ξ (two (c*u*p*lg (Fintype.card X))) (two (u*L))
      (fun r => r^(C*p*g) ≤ Fintype.card X)

end DirectedSteiner.Lower

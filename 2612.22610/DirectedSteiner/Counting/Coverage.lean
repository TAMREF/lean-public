import DirectedSteiner.Counting.Cylinder
import Mathlib.Tactic.Ring

/-! Unflagged responses are counted over all tests for one fixed history
at each final state. Flagged ones are charged to the first bad decision. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable [Fintype W] {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)}
    {η₀ η₁ : ℝ} [Fintype Z]

def reading (ok : P.graph.Valid A) (z : finals A) : History V :=
  (extract ok (mem_finals.mp z.property)).choose

theorem reading_path (ok : P.graph.Valid A) (z : finals A) :
    P.Path A z.val (reading ok z) :=
  (extract ok (mem_finals.mp z.property)).choose_spec

def Found (ok : P.graph.Valid A) := ∃ z : finals A, P.witness (reading ok z)

theorem found_path (ok : P.graph.Valid A) (h : Found ok) :
    ∃ z v, P.Path A z v ∧ P.witness v := by
  obtain ⟨z,hz⟩ := h
  exact ⟨_,_,reading_path ok z,hz⟩

variable [Fintype C]

def clearAt (ok : P.graph.Valid A) (z : finals A) : Finset (Terminal h W C) :=
  univ.biUnion fun c => (P.clear (reading ok z) c).image fun b => (c,P.output c b z.val)

def unflaggedSet (ok : P.graph.Valid A) := univ.biUnion (clearAt ok)

theorem clearAt_bound (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) (hn : ¬ Found ok)
    (z : finals A) : ((clearAt ok z).card:ℝ) ≤ (Fintype.card C:ℝ) * η₀ := by
  refine (union_bound univ (fun c => (P.clear (reading ok z) c).image
    (fun b => (c,P.output c b z.val)))).trans ?_
  exact (sum_le_sum (fun _ _ => Nat.cast_le.mpr card_image_le)).trans
    (H.unflagged (reading ok z) (fun h => hn ⟨z,h⟩))

variable [∀ i, Fintype (V i)]

def flaggedSet (P : Protocol V Z W C B) (A : Finset (Edge V Z W C)) :=
  (decisions A).biUnion (P.flaggedAt A)

theorem flagged_count (H : P.Laws η₀ η₁) (A : Finset (Edge V Z W C)) :
    ((P.flaggedSet A).card:ℝ) ≤ Fintype.card C * (Fintype.card W:ℝ) * η₁ * ordinary A := by
  refine (union_bound (decisions A) (P.flaggedAt A)).trans ?_
  rw [ordinary,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro d _
  exact (flaggedAt_bound H A d).trans_eq (by ring)

theorem unflagged_count (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) (hn : ¬ Found ok) :
    ((unflaggedSet ok).card:ℝ) ≤ Fintype.card C * (Fintype.card W:ℝ) * η₀ * ordinary A := by
  refine (union_bound univ (clearAt ok)).trans ?_
  calc
    _ ≤ ∑ _ : finals A, (Fintype.card C:ℝ) * η₀ := sum_le_sum fun z _ => clearAt_bound H ok hn z
    _ = (finals A).card * ((Fintype.card C:ℝ) * η₀) := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ (Fintype.card W:ℝ) * ordinary A * ((Fintype.card C:ℝ) * η₀) := by
      have := H.nonnegative₀
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast final_bound H ok) (by positivity)
    _ = _ := by ring

theorem covered (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) (hu : UniqueParents A) :
    P.graph.reached A ⊆ unflaggedSet ok ∪ P.flaggedSet A ∪ backups A := by
  rintro ⟨c,w⟩ ht
  have hr : Reach origin A (target (c,w)) := P.graph.mem_reached.mp ht
  rcases terminal_source ok hr with hp|⟨z,b,hz,hb,he⟩
  · exact mem_union_right _ (mem_backups.mpr hp)
  change w = P.output c b z at he
  subst w
  apply mem_union_left
  let x : finals A := ⟨z,mem_finals.mpr hz⟩
  have q := reading_path ok x
  cases hf : P.flag c b (reading ok x) with
  | none =>
    apply mem_union_left
    refine mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨c,mem_univ _,?_⟩⟩
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hf⟩,rfl⟩
  | some i =>
    apply mem_union_right
    exact mem_biUnion.mpr ⟨_,mem_decisions.mpr (q i).2.1, flaggedAt_mem H hu q hb hf⟩

theorem raw_count (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) (hu : UniqueParents A)
    (hn : ¬ Found ok) :
    ((P.graph.reached A).card:ℝ) ≤
      Fintype.card C * (Fintype.card W:ℝ) * (η₀+η₁) * ordinary A + (backups A).card := by
  have ub := (card_le_card (covered H ok hu)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have he := Nat.cast_le (α:=ℝ) |>.mpr ub
  rw [Nat.cast_add,Nat.cast_add] at he
  apply he.trans
  apply add_le_add_left
  calc
    _ ≤ _ := add_le_add (unflagged_count H ok hn) (flagged_count H A)
    _ = _ := by ring

end DirectedSteiner.Protocol

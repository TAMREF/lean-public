import GroupSteiner.EntropyExchange.Pay
import GroupSteiner.EntropyExchange.Score
import GroupSteiner.EntropyExchange.Stop

/-! A deterministic pass through all tests and a deterministic integer scan
of the common choices. Ties keep the earliest candidate. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

theorem ratio_le_exact {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a:ℝ) / b ≤ (c:ℝ) / d ↔ a * d ≤ c * b := by
  rw [div_le_div_iff₀ (by positivity : 0 < (b:ℝ)) (by positivity : 0 < (d:ℝ))]
  norm_cast

theorem rank_exact {a b n : ℕ} (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (j : Fin n) :
    drawRank hn ((a:ℝ) / b) = j ↔
      j.val * b < a * n ∧ a * n ≤ (j.val + 1) * b := by
  have hb := ha.trans_le hab
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [drawRank_iff hn (by positivity)
    ((div_le_iff₀ hb').mpr (by rw [one_mul]; exact_mod_cast hab)) j,
    div_lt_div_iff₀ (by positivity : 0 < (n:ℝ)) hb',ratio_le_exact hb hn]
  norm_cast

variable {ι α : Type*} {t : ℕ} [Fintype ι]

namespace Block
variable (b : Block ι α t)

/-- The comparison for J_δ inside the y-fiber, using integer arithmetic. -/
theorem selected_exact {i : ι} (hi : b.Y i = b.y) {a c : ℕ} (hc : 0 < c) :
    i ∈ b.selected ((a:ℝ)/c) ↔
    (b.part (b.Z i)).card * c ≤ a * (b.pool (b.Z i)).card := by
  have hsp : 0 < (b.pool (b.Z i)).card :=
    card_pos.mpr ⟨i,b.mem_pool.mpr ⟨b.xy hi,rfl⟩⟩
  rw [mem_selected, rare, and_iff_right hi, and_iff_right (b.rate_at hi)]
  exact ratio_le_exact hsp hc

def check (j : ι) : Bool :=
  let a := (b.part (b.Z j)).card
  let c := (b.pool (b.Z j)).card
  decide (0 < a ∧ a < c ∧ 256 * a * (fiber b.Y b.y).card ≤
      (b.selected (b.rate (b.Z j))).card * c)

theorem check_iff (j : ι) : b.check j = true ↔ b.Fires (b.rate (b.Z j)) := by
  let a := (b.part (b.Z j)).card
  let c := (b.pool (b.Z j)).card
  have hac : a ≤ c := card_le_card (b.part_sub _)
  simp only [check,decide_eq_true_eq]
  by_cases hc : 0 < c
  · have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
    have he : b.rate (b.Z j) = (a:ℝ)/c := rfl
    have h1 : 0 < b.rate (b.Z j) ↔ 0 < a := by
      rw [he,lt_div_iff₀ hc',zero_mul]; norm_cast
    have h2 : b.rate (b.Z j) < 1 ↔ a < c := by
      rw [he,div_lt_iff₀ hc',one_mul]; norm_cast
    have h3 : 256 * b.rate (b.Z j) ≤ b.beta (b.rate (b.Z j)) ↔
        256 * a * (fiber b.Y b.y).card ≤ (b.selected (b.rate (b.Z j))).card * c := by
      rw [he, beta,portion,← mul_div_assoc,div_le_div_iff₀ hc' b.y_pos]
      norm_cast
    exact ⟨fun h => ⟨h1.mpr h.1,h2.mpr h.2.1,h3.mpr h.2.2⟩,
      fun h => ⟨h1.mp h.pos,h2.mp h.lt,h3.mp h.trigger⟩⟩
  · have h0 : b.rate (b.Z j) = 0 := by
      change (a:ℝ) / c = 0
      rw [Nat.eq_zero_of_not_pos hc,Nat.cast_zero,div_zero]
    constructor
    · intro h
      exact (hc (lt_trans h.1 h.2.1)).elim
    · intro h
      exact (h.pos.ne h0.symm).elim

end Block

/-- An ordered scan using only the integer comparator. -/
def best (W : ι → Word α t) (c : ι → Word α t) :
    List (ι → Word α t) → (ι → Word α t)
  | [] => c
  | v :: vs => best W
    (if numerator c * denominator W v < numerator v * denominator W c then v else c) vs

theorem best_mem (W c : ι → Word α t) (vs : List (ι → Word α t)) :
    best W c vs ∈ c :: vs := by
  induction vs generalizing c with
  | nil => simp [best]
  | cons v vs ih =>
    rw [best]
    split
    · exact List.mem_cons_of_mem c (ih v)
    · rcases List.mem_cons.mp (ih c) with h|h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

variable [Nonempty ι]

theorem best_le (W c : ι → Word α t) (vs : List (ι → Word α t)) :
    ∀ v ∈ c :: vs, potential (best W c vs) + meanCost W (best W c vs) ≤
      potential v + meanCost W v := by
  induction vs generalizing c with
  | nil => simp [best]
  | cons u vs ih =>
    intro v hv
    simp only [List.mem_cons] at hv
    rw [best]
    split
    next h =>
      rcases hv with rfl|h'
      · exact (ih u u (by simp)).trans ((compare_exact W u v).mp h.le)
      · exact ih u v (List.mem_cons.mpr h')
    next h =>
      rcases hv with h'|rfl|h'
      · exact ih c v (List.mem_cons.mpr (Or.inl h'))
      · exact (ih c c (by simp)).trans ((compare_exact W c v).mp (le_of_not_gt h))
      · exact ih c v (List.mem_cons.mpr (Or.inr h'))

def outcomes (m : ℕ) : List Sample :=
  (grid m).sort (· ≤ ·) ×ˢ (grid m).sort (· ≤ ·)

theorem outcomes_bound (m : ℕ) : (outcomes m).length ≤ (m+1)^4 := by
  rw [outcomes,List.length_product,length_sort,show 4=2+2 by decide,pow_add]
  exact Nat.mul_le_mul (grid_card m) (grid_card m)

theorem mem_outcomes {ω : Sample} (ι : Type*) [Fintype ι] [Nonempty ι] :
    ω ∈ outcomes (Fintype.card ι) ↔ ω ∈ (coins ι).support := by
  rcases ω with ⟨u,v⟩
  simp [outcomes,coins,Law.prod,draw]

variable [LinearOrder ι]

namespace Block

def choose (b : Block ι α t) (δ : ℝ) : ι → Word α t :=
  best b.W (b.after δ (1,1)) ((outcomes (Fintype.card ι)).map (b.after δ))

variable {b : Block ι α t} {δ : ℝ}

theorem choose_mem (b : Block ι α t) (δ : ℝ) :
    ∃ ω ∈ (coins ι).support, b.choose δ = b.after δ ω := by
  have hs : (1,1) ∈ (coins ι).support :=
    mem_product.mpr ⟨one_mem_grid Fintype.card_pos, one_mem_grid Fintype.card_pos⟩
  have h : b.choose δ ∈ b.after δ (1,1) ::
      (outcomes (Fintype.card ι)).map (b.after δ) := best_mem ..
  rcases List.mem_cons.mp h with h|h
  · exact ⟨_,hs,h⟩
  obtain ⟨ω,hw,he⟩ := List.mem_map.mp h
  exact ⟨ω,(mem_outcomes ι).mp hw,he.symm⟩

theorem Fires.choose_pay (h : b.Fires δ) (hgrid : δ ∈ grid (Fintype.card ι)) :
    GroupSteiner.potential (b.choose δ) + meanCost b.W (b.choose δ) < GroupSteiner.potential b.W := by
  obtain ⟨ω,hω,hp⟩ := h.exists_improving hgrid
  refine lt_of_le_of_lt ?_ hp
  exact best_le b.W (b.after δ (1,1)) ((outcomes (Fintype.card ι)).map (b.after δ))
    (b.after δ ω) (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨ω,(mem_outcomes ι).mpr hω,rfl⟩))

end Block
end GroupSteiner

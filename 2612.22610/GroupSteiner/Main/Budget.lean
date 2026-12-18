import GroupSteiner.CompressedTour.Zero

/-! Doubling through the first budget reaching the total price. The
fallback of one is unused when no positive edge exists. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network

variable {V E G : Type} [Fintype E] (N : Network V E G)

def prices := (univ.image N.price).filter (0 < ·)

def low : ℕ := if h : N.prices.Nonempty then N.prices.min' h else 1

theorem low_pos : 0 < N.low := by
  unfold low
  split
  · rename_i h
    exact (mem_filter.mp (min'_mem N.prices h)).2
  · decide

theorem low_le {e : E} (he : 0 < N.price e) : N.low ≤ N.price e := by
  have hp : N.price e ∈ N.prices := mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ e),he⟩
  rw [low,dite_eq_left (show N.prices.Nonempty from ⟨_,hp⟩)]
  exact min'_le _ _ hp

omit [Fintype E] in
theorem edge_le_bill {e : E} {S : Finset E} (h : e ∈ S) : N.price e ≤ N.bill S :=
  single_le_sum (f:=N.price) (fun _ _ => Nat.zero_le _) h

theorem bill_free {S : Finset E} (h : N.bill S < N.low) : S ⊆ N.free := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! hp
  exact h.not_ge ((N.low_le (Nat.pos_of_ne_zero hp)).trans (N.edge_le_bill he))

def budget (j : ℕ) := N.low * 2^j

def levels := (range (Nat.clog 2 (N.bill univ)+1)).filter
  (fun j => j = 0 ∨ N.budget (j-1) < N.bill univ)

theorem levels_bound : N.levels.card ≤ Nat.clog 2 (N.bill univ)+1 :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem budget_pos (j : ℕ) : 0 < N.budget j := Nat.mul_pos N.low_pos (pow_pos (by decide) _)

theorem budget_next (j : ℕ) : N.budget (j+1) = N.budget j * 2 := by
  rw [budget,budget,pow_succ,mul_assoc]

theorem level_for {S : Finset E} (hs : N.low ≤ N.bill S) :
    ∃ j ∈ N.levels, N.bill S ≤ N.budget j ∧ N.budget j ≤ 2*N.bill S := by
  have hb := N.bill_mono (subset_univ S)
  have hi : N.bill S ≤ N.budget (Nat.clog 2 (N.bill univ)) :=
    hb.trans ((Nat.le_pow_clog (by decide) _).trans (Nat.le_mul_of_pos_left _ N.low_pos))
  have ex : ∃ j, N.bill S ≤ N.budget j := ⟨_,hi⟩
  let j := Nat.find ex
  have h0 : j < Nat.clog 2 (N.bill univ)+1 := Nat.lt_succ_of_le (Nat.find_min' ex hi)
  have h1 : j ≠ 0 → N.budget (j-1) < N.bill S :=
    fun hj => lt_of_not_ge (Nat.find_min ex (show j-1 < j by omega))
  refine ⟨j,mem_filter.mpr ⟨mem_range.mpr h0,or_iff_not_imp_left.mpr
    (fun hj => (h1 hj).trans_le hb)⟩,Nat.find_spec ex,?_⟩
  by_cases hz : j = 0
  · rw [hz,budget,pow_zero,mul_one]; omega
  · have ht := N.budget_next (j-1)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] at ht
    have := h1 hz
    omega

theorem budget_bound (j : ℕ) (hj : j ∈ N.levels) : N.budget j ≤ 2*(N.bill univ+1) := by
  rcases (mem_filter.mp hj).2 with hj|hj
  · subst j
    rw [budget,pow_zero,mul_one]
    unfold low
    split
    · rename_i h
      obtain ⟨e,he,he'⟩ := mem_image.mp (mem_filter.mp (min'_mem N.prices h)).1
      rw [← he']
      have := N.edge_le_bill he
      omega
    · omega
  · cases j with
    | zero =>
      rw [Nat.zero_sub] at hj
      omega
    | succ j =>
      rw [N.budget_next]
      rw [Nat.add_sub_cancel] at hj
      omega

end GroupSteiner.Network

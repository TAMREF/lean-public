import GroupSteiner.RecursiveSearch.Halving

/-! The local algorithm for either size of graph. The use of a base-two
integer quotient in the exponent avoids rounding real powers at each call. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {P : Params} {h k x : ℕ}

def width (P : Params) (k : ℕ) := Nat.log 2 k / P.b

theorem grid_factor (P : Params) (k : ℕ) : Nat.log 2 k + 1 ≤ 2^(width P k) * P.b :=
  (Nat.div_lt_iff_lt_mul P.b_pos).mp (Nat.lt_two_pow_self (n:=width P k))

theorem guess_work (hh : P.p ≤ h) {n : ℕ} (hn : n ≤ k) :
    (guesses P n).card * (passes P * P.r) ≤ 2^(32*h + width P k) := by
  have hp := P.hp
  have hb : P.b ≤ 2^(2*h) := P.b_pow.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : 2 * P.L ≤ 2^(17*h) := by
    rw [P.L_pow,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : passes P ≤ 2^(7+2*h) := by
    rw [pow_add]
    have := P.b_pos
    unfold passes
    omega
  have hg := (Nat.add_le_add_right (Nat.log_mono_right (b:=2) hn) 1).trans (grid_factor P k)
  calc
    _ ≤ 2^(17*h) * (2^width P k * 2^(2*h)) * (2^(7+2*h) * 2^(2*h)) :=
      Nat.mul_le_mul ((guesses_count P n).trans
        (Nat.mul_le_mul hl (hg.trans (Nat.mul_le_mul_left _ hb))))
        (Nat.mul_le_mul ht (P.r_le_b.trans hb))
    _ ≤ _ := by
      repeat rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {V E G : Type*} [Fintype E] [DecidableEq G] {F : E → Family G}
  (D : DAG V E) (O : Oracle P x h F) (active : Finset G)

def attempt (u : ℕ) := eliminate O active u (passes P) (records P D)

def smallGraph : Output E G :=
  let g := guesses P active.card
  ⟨bestSet (g.image fun u => (attempt D O active u).groups),
    g.biUnion fun u => (attempt D O active u).calls⟩

def largeGraph : Output E G :=
  ⟨DP.table D O active D.sink,
    univ.image fun e => DP.query active e (DP.table D O active (D.tail e))⟩

def localSolve := if h < P.q then smallGraph D O active else largeGraph D O active

def LocalSpec (D : DAG V E) (F : E → Family G) (P : Params) (x h k : ℕ)
    (active : Finset G) (r : Output E G) :=
  Feasible D F active r ∧ weight r.calls ≤ (2:ℝ)^(32*h + width P k) ∧
    ∀ a, Solution D F a → a ⊆ active → x*a.card ≤ P.Q*r.groups.card

theorem small_spec (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) (hk : active.card ≤ k)
    (hs : h < P.q) : LocalSpec D F P x h k active (smallGraph D O active) := by
  let g := guesses P active.card
  let f := attempt D O active
  have ha (u) (hu : u ∈ g) := eliminate_spec O active bd hx
    (guess_bounds hu).1 (fun _ hw => records_valid hw) (passes P) (records_count bd hs)
  refine ⟨?_,?_,?_⟩
  · change Solution D F (bestSet (g.image fun u => (f u).groups)) ∧
      bestSet (g.image fun u => (f u).groups) ⊆ active
    rcases bestSet_mem (g.image fun u => (f u).groups) with ht|ht
    · rw [ht]
      exact blank_ok active bd
    obtain ⟨u,hu,he⟩ := mem_image.mp ht
    rw [← he]
    exact (ha u hu).1
  · calc
      _ ≤ ∑ u ∈ g, weight (f u).calls := union_weight g (fun u => (f u).calls)
      _ ≤ ∑ _u ∈ g, (passes P:ℝ)*P.r := sum_le_sum (fun i hi => (ha i hi).2.1)
      _ = (g.card:ℝ)*((passes P:ℝ)*P.r) := by simp
      _ ≤ _ := by exact_mod_cast guess_work bd.lower hk
  · intro a sol sub
    by_cases hz : a.card = 0
    · simp [hz]
    obtain ⟨u,hu,hle,hm⟩ := good_guess (Nat.pos_of_ne_zero hz) (card_le_card sub)
      (show x ≤ P.L by omega)
    obtain ⟨c,hc,he⟩ := exists_subset_card_eq hle
    obtain ⟨w,hw,hass⟩ := witness bd (sol.down hc) he (guess_bounds hu).1
    have ht : Hit P x u (f u).groups :=
      (ha u hu).2.2 w (mem_records bd hw) c (hc.trans sub) he hass
    have hm' : (f u).groups.card ≤ (smallGraph D O active).groups.card :=
      le_bestSet (mem_image.mpr ⟨u,hu,rfl⟩)
    exact hm.trans (le_trans ht (Nat.mul_le_mul_left _ hm'))

theorem large_spec (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) (hs : P.q ≤ h) :
    LocalSpec D F P x h k active (largeGraph D O active) := by
  refine ⟨DP.solution D O active bd,?_,fun _ => DP.final_reward D O active bd hs hx⟩
  let t := (largeGraph D O active).calls
  have ht : t.card ≤ Fintype.card E := card_image_le.trans_eq card_univ
  have hm : t.card ≤ 2^(32*h + width P k) := (ht.trans bd.arcs).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  calc
    _ = ∑ _r ∈ t, (1:ℝ) := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨e,_,rfl⟩ := mem_image.mp hr
      exact kraft_zero
    _ = (t.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hm

theorem local_spec (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) (hk : active.card ≤ k) :
    LocalSpec D F P x h k active (localSolve D O active) := by
  unfold localSolve
  split
  · exact small_spec D O active bd hx hk ‹_›
  · exact large_spec D O active bd hx (by omega)

end GroupSteiner.Search

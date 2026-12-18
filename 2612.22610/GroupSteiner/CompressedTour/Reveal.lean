import GroupSteiner.CompressedTour.Chart

/-! Reveal every affordable boundary. Between two successive revealed
positions every strictly internal label is still too expensive. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour.Chart
open Search

variable {V G : Type} [Fintype V] [DecidableEq G] {X : Space V} {C : Layout}
    {d h i j : ℕ} {u : V} (z : Chart X C d u) (T : ℕ → Finset G)

theorem chain (hi : i < j) (hj : j ≤ C.P.q+2)
    {F : (z.gap hi hj).Arc u h → Family G}
    (step : ∀ a b, i ≤ a → a < b → b ≤ j →
      z.pt a ∈ (z.gap hi hj).vertices u h → z.pt b ∈ (z.gap hi hj).vertices u h →
      z.Hidden h a b → ∃ e : (z.gap hi hj).Arc u h,
        e.val.1.1 = z.pt a ∧ e.val.1.2 = z.pt b ∧ (F e).can (slice T a b)) :
    Solution ((z.gap hi hj).graph u h) F (slice T i j) := by
  let g := z.gap hi hj
  let D := g.graph u h
  have aux (n a : ℕ) (ha : i ≤ a) (hb : a ≤ j) (hn : j ≤ a+n)
      (hv : z.pt a ∈ g.vertices u h) :
      ∃ l, D.Path (z.pt a) l (z.pt j) ∧ Covers F l (slice T a j) := by
    induction n generalizing a with
    | zero =>
      have he : a = j := by omega
      subst a
      exact ⟨[],.nil _,by simpa [slice] using Covers.nil (F:=F)⟩
    | succ n ih =>
      rcases eq_or_lt_of_le hb with rfl|haj
      · exact ⟨[],.nil _,by simpa [slice] using Covers.nil (F:=F)⟩
      have ex : ∃ b, a < b ∧ b ≤ j ∧ z.pt b ∈ g.vertices u h :=
        ⟨j,haj,le_rfl,g.right_mem u h⟩
      let b := Nat.find ex
      obtain ⟨hab,hbj,hv'⟩ := Nat.find_spec ex
      have hide : z.Hidden h a b := by
        intro t ht ht'
        by_contra! he
        exact Nat.find_min ex ht' ⟨ht,by omega,z.vertex hi hj (by omega) (by omega) he⟩
      obtain ⟨e,he,hf,hs⟩ := step a b ha hab hbj hv hv' hide
      obtain ⟨l,hl,hc⟩ := ih b (by omega) hbj (by omega) hv'
      have ht : D.tail e = z.pt a := he
      have hu : D.head e = z.pt b := hf
      rw [slice_join T hab.le hbj]
      exact ⟨e::l,by rw [← ht]; exact .cons e (by rw [hu]; exact hl),.cons hs hc⟩
  exact aux j i le_rfl hi.le (by omega) (g.left_mem u h)

end GroupSteiner.Tour.Chart

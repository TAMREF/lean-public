import GroupSteiner.CompressedTour.Layout

/-! Volume-ordered greedy nets. Removing the covered ball skips exactly
the vertices that would be rejected in the sorted scan. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

structure Space (V : Type) where
  dist : V → V → ℝ
  nonneg : ∀ u v, 0 ≤ dist u v
  self : ∀ u, dist u u = 0
  symm : ∀ u v, dist u v = dist v u
  tri : ∀ u v w, dist u w ≤ dist u v + dist v w
  sep : ∀ {u v}, dist u v ≤ 0 → u = v

namespace Space
variable {V : Type} [Fintype V] (X : Space V) {r : ℝ} {u v w : V}

def ball (u : V) (r : ℝ) := univ.filter (fun v => X.dist u v ≤ r)

@[simp] theorem mem_ball : v ∈ X.ball u r ↔ X.dist u v ≤ r := by simp [ball]

theorem center (u : V) (hr : 0 ≤ r) : u ∈ X.ball u r := by
  rw [mem_ball,X.self]; exact hr

theorem volume_pos (u : V) (hr : 0 ≤ r) : 0 < (X.ball u r).card :=
  card_pos.mpr ⟨_,X.center u hr⟩

theorem ball_subset {s : ℝ} (h : X.dist v u + r ≤ s) : X.ball u r ⊆ X.ball v s := by
  intro z hz
  exact X.mem_ball.mpr ((X.tri v u z).trans
    ((add_le_add le_rfl (X.mem_ball.mp hz)).trans h))

theorem ball_mono (u : V) {s : ℝ} (h : r ≤ s) : X.ball u r ⊆ X.ball u s :=
  fun _ hz => X.mem_ball.mpr ((X.mem_ball.mp hz).trans h)

structure Choice (V : Type) where
  labels : Finset V
  near : V → V

def greed (r : ℝ) : ℕ → Finset V → Choice V
  | 0, _ => ⟨∅,id⟩
  | n+1, s =>
    if hs : s.Nonempty then
      let z := (exists_max_image s (fun u => (X.ball u (r/3)).card) hs).choose
      let later := greed r n (s \ X.ball z r)
      ⟨insert z later.labels,fun u => if u ∈ X.ball z r then z else later.near u⟩
    else ⟨∅,id⟩

structure Good (r : ℝ) (s : Finset V) (c : Choice V) : Prop where
  sub : c.labels ⊆ s
  apart : ∀ a ∈ c.labels, ∀ b ∈ c.labels, a ≠ b → r < X.dist a b
  kept : ∀ u ∈ s, c.near u ∈ c.labels
  close : ∀ u ∈ s, X.dist u (c.near u) ≤ r
  volume : ∀ u ∈ s, (X.ball u (r/3)).card ≤ (X.ball (c.near u) (r/3)).card

theorem greed_good (hr : 0 ≤ r) {n : ℕ} {s : Finset V} (h : s.card ≤ n) :
    X.Good r s (X.greed r n s) := by
  induction n generalizing s with
  | zero =>
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst s
    constructor <;> simp [greed]
  | succ n ih =>
    rw [greed]
    split
    · rename_i hs
      let z := (exists_max_image s (fun u => (X.ball u (r/3)).card) hs).choose
      obtain ⟨hz,hmax⟩ := (exists_max_image s (fun u => (X.ball u (r/3)).card) hs).choose_spec
      let t := s \ X.ball z r
      have ht : t ⊂ s := ⟨sdiff_subset,fun h' =>
        (mem_sdiff.mp (h' hz)).2 (X.center z hr)⟩
      have prev := ih (s:=t) (by have := card_lt_card ht; omega)
      have far : ∀ y ∈ (X.greed r n t).labels, r < X.dist z y :=
        fun _ hy => lt_of_not_ge (fun he => (mem_sdiff.mp (prev.sub hy)).2 (X.mem_ball.mpr he))
      dsimp only
      refine ⟨insert_subset hz (prev.sub.trans ht.1),?_,?_,?_,?_⟩
      · intro a ha b hb hne
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
        · exact (hne rfl).elim
        · exact far _ hb
        · rw [X.symm]; exact far _ ha
        · exact prev.apart a ha b hb hne
      · intro u hu
        dsimp only
        split
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (prev.kept _ (mem_sdiff.mpr ⟨hu,‹_›⟩))
      · intro u hu
        dsimp only
        split
        · rw [X.symm]; exact X.mem_ball.mp ‹_›
        · exact prev.close _ (mem_sdiff.mpr ⟨hu,‹_›⟩)
      · intro u hu
        dsimp only
        split
        · exact hmax u hu
        · exact prev.volume _ (mem_sdiff.mpr ⟨hu,‹_›⟩)
    · rename_i he
      rw [not_nonempty_iff_eq_empty.mp he]
      constructor <;> simp

def net (r : ℝ) := X.greed r (Fintype.card V) univ

theorem net_good (hr : 0 ≤ r) : X.Good r univ (X.net r) := X.greed_good hr (by simp)

theorem disjoint_balls (hr : 0 ≤ r)
    (hu : u ∈ (X.net r).labels) (hv : v ∈ (X.net r).labels) (hne : u ≠ v) :
    Disjoint (X.ball u (r/3)) (X.ball v (r/3)) := by
  apply disjoint_left.mpr
  intro z hz hw
  have ht := (X.net_good hr).apart u hu v hv hne
  have hv' := X.mem_ball.mp hw
  rw [X.symm] at hv'
  linarith only [ht,hr,hv',X.mem_ball.mp hz,X.tri u z v]

def round (C : Layout) (d : ℕ) := (X.net (C.rho d)).near

theorem round_close (C : Layout) (d : ℕ) (u : V) :
    X.dist u (X.round C d u) ≤ C.rho d :=
  (X.net_good (C.rho_nonneg d)).close u (mem_univ _)

@[simp] theorem round_leaf (C : Layout) (u : V) : X.round C 0 u = u :=
  (X.sep (by simpa [Layout.rho] using X.round_close C 0 u)).symm

end Space
end GroupSteiner.Tour

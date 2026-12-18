import GroupSteiner.EntropyExchange.Law

/-! A finite implementation of the common uniform draw. An outcome is the
right endpoint of an interval between consecutive rational cuts. The same
grid contains all bucket thresholds and all donor-rank breakpoints. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

def topCut (s : Finset ℝ) : ℝ :=
  (insert (0:ℝ) s).max' (insert_nonempty _ _)

def width (s : Finset ℝ) (x : ℝ) : ℝ :=
  x - topCut (s.filter (· < x))

theorem topCut_eq {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) (hp : 0 ≤ x)
    (h : ∀ y ∈ s, y ≤ x) : topCut s = x := by
  apply (max'_eq_iff _ _ _).mpr
  refine ⟨mem_insert_of_mem hx, ?_⟩
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hp
  · exact h y hy

theorem width_nonneg (s : Finset ℝ) {x : ℝ} (h : 0 ≤ x) : 0 ≤ width s x := by
  apply sub_nonneg.mpr
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact h
  · exact (mem_filter.mp hy).2.le

theorem sum_width (s : Finset ℝ) (h : ∀ x ∈ s, 0 ≤ x) :
    ∑ x ∈ s, width s x = topCut s := by
  induction s using induction_on_max with
  | empty => simp [topCut]
  | insert a s ha ih =>
    have ha0 := h a (mem_insert_self _ _)
    have hn : a ∉ s := fun hm => (ha a hm).false
    rw [sum_insert hn, topCut_eq (mem_insert_self a s) ha0 (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (ha x hx).le)]
    have hw : width (insert a s) a = a - topCut s := by
      simp [width, filter_insert, filter_eq_self.mpr ha]
    have he : ∑ x ∈ s, width (insert a s) x = ∑ x ∈ s, width s x := by
      apply sum_congr rfl
      intro x hx
      simp [width, filter_insert, not_lt.mpr (ha x hx).le]
    rw [hw, he, ih (fun x hx => h x (mem_insert_of_mem hx)), sub_add_cancel]

theorem sum_width_le {s : Finset ℝ} (h : ∀ x ∈ s, 0 ≤ x)
    {a : ℝ} (ha : a ∈ s) : ∑ x ∈ s with x ≤ a, width s x = a := by
  have he : ∀ x ∈ s.filter (· ≤ a), width s x = width (s.filter (· ≤ a)) x := by
    intro x hx
    have hxa := (mem_filter.mp hx).2
    have hf : (s.filter (· ≤ a)).filter (· < x) = s.filter (· < x) := by
      ext y
      simp only [mem_filter]
      exact ⟨fun h' => ⟨h'.1.1,h'.2⟩, fun h' => ⟨⟨h'.1,h'.2.le.trans hxa⟩,h'.2⟩⟩
    rw [width, width, hf]
  rw [sum_congr rfl he, sum_width _ (fun x hx => h x (mem_filter.mp hx).1)]
  exact topCut_eq (mem_filter.mpr ⟨ha,le_rfl⟩) (h a ha) (fun _ hx => (mem_filter.mp hx).2)

/-- A common grid of at most (m+1)^2 cuts, including the endpoint 1. -/
def grid (m : ℕ) : Finset ℝ :=
  (((range (m+1)) ×ˢ (range (m+1))).image
    (fun z => (z.1 : ℝ) / z.2)).filter (fun v => 0 < v ∧ v ≤ 1)

theorem grid_card (m : ℕ) : (grid m).card ≤ (m+1)^2 := by
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  simp [card_product, sq]

theorem grid_bounds {m : ℕ} {v : ℝ} (hv : v ∈ grid m) : 0 < v ∧ v ≤ 1 :=
  (mem_filter.mp hv).2

theorem grid_rat {m : ℕ} {v : ℝ} (hv : v ∈ grid m) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ m ∧ v = (a:ℝ) / b := by
  obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  have hp : 0 < (a:ℝ) / b := (grid_bounds hv).1
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h'; simp [h'] at hp)
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h'; simp [h'] at hp)
  have hu : (a:ℝ) / b ≤ 1 := (grid_bounds hv).2
  rw [div_le_iff₀ (by positivity : 0 < (b:ℝ)), one_mul] at hu
  exact ⟨a,b,ha,by exact_mod_cast hu, Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2),rfl⟩

theorem mem_grid {m a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ m) :
    (a:ℝ) / b ∈ grid m := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast ha.trans_le hab
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
    mem_range.mpr (by dsimp; omega)⟩,rfl⟩,by positivity, ?_⟩
  rw [div_le_iff₀ hb',one_mul]
  exact_mod_cast hab

theorem one_mem_grid {m : ℕ} (hm : 0 < m) : 1 ∈ grid m := by
  simpa using mem_grid (a:=1) (b:=1) (by decide) le_rfl hm

def draw {m : ℕ} (hm : 0 < m) : Law ℝ where
  support := grid m
  weight := width (grid m)
  nonneg _ hx := width_nonneg _ (grid_bounds hx).1.le
  total := (sum_width _ (fun _ hx => (grid_bounds hx).1.le)).trans
    (topCut_eq (one_mem_grid hm) zero_le_one (fun _ hx => (grid_bounds hx).2))

theorem draw_cdf {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : a ∈ grid m) :
    (draw hm).prob (· ≤ a) = a := by
  simp only [Law.prob, Law.avg, draw, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  exact sum_width_le (fun _ hx => (grid_bounds hx).1.le) ha

theorem draw_ratio {m a b : ℕ} (hm : 0 < m) (hab : a ≤ b) (hb : b ≤ m) :
    (draw hm).prob (fun v => v ≤ (a:ℝ)/b) = (a:ℝ)/b := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp only [Nat.cast_zero, zero_div, Law.prob]
    refine le_antisymm ((draw hm).le_of_le ?_) ?_
    · intro v hv
      simp [(grid_bounds hv).1.not_ge]
    · apply (draw hm).avg_nonneg
      intro x _
      split <;> norm_num
  · exact draw_cdf _ (mem_grid ha hab hb)

theorem draw_interval {m a b : ℕ} (hm : 0 < m) (hab : a < b) (hb : b ≤ m) :
    (draw hm).prob (fun v => (a:ℝ)/b < v ∧ v ≤ ((a+1:ℕ):ℝ)/b) = 1/(b:ℝ) := by
  let P := draw hm
  have he : P.prob (fun v => (a:ℝ)/b < v ∧ v ≤ ((a+1:ℕ):ℝ)/b) =
      P.prob (· ≤ ((a+1:ℕ):ℝ)/b) - P.prob (· ≤ (a:ℝ)/b) := by
    unfold Law.prob
    rw [← P.sub]
    apply P.congr
    intro v _
    have h : (a:ℝ)/b ≤ ((a+1:ℕ):ℝ)/b :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    split_ifs <;> norm_num
    all_goals grind
  rw [he, draw_ratio hm hab hb, draw_ratio hm hab.le hb]
  push_cast
  ring

/-- Zero-based rank. Only positive grid values are used. -/
def drawRank {n : ℕ} (hn : 0 < n) (v : ℝ) : Fin n :=
  ⟨min (⌈v * n⌉₊ - 1) (n-1), by omega⟩

theorem drawRank_iff {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (j : Fin n) :
    drawRank hn v = j ↔ (j.val:ℝ)/n < v ∧ v ≤ ((j.val+1:ℕ):ℝ)/n := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Nat.ceil_pos.mpr (mul_pos hv hnr)
  have hu : ⌈v * n⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hnr.le hv')
  rw [div_lt_iff₀ hnr, le_div_iff₀ hnr]
  have hc := Nat.ceil_eq_iff (a:=v*n) (n:=j.val+1) (by omega)
  rw [Nat.add_sub_cancel] at hc
  rw [← hc, Fin.ext_iff]
  simp only [drawRank]
  omega

theorem draw_rank_law {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hnm : n ≤ m)
    (j : Fin n) : (draw hm).prob (fun v => drawRank hn v = j) = 1/(n:ℝ) := by
  rw [← draw_interval hm j.isLt hnm]
  apply (draw hm).congr
  intro v hv
  have h := grid_bounds hv
  simp [drawRank_iff hn h.1 h.2]

variable {ι : Type*} [LinearOrder ι]

/-- A single global value of v is used across all kept lists. -/
def donor (s : Finset ι) (hs : s.Nonempty) (v : ℝ) : ι :=
  ↑(s.orderIsoOfFin rfl (drawRank (card_pos.mpr hs) v))

theorem donor_mem (s : Finset ι) (hs : s.Nonempty) (v : ℝ) : donor s hs v ∈ s :=
  (s.orderIsoOfFin rfl (drawRank (card_pos.mpr hs) v)).property

theorem donor_law {m : ℕ} (hm : 0 < m) (s : Finset ι) (hs : s.Nonempty)
    (hsm : s.card ≤ m) (f : ι → ℝ) :
    (draw hm).avg (fun v => f (donor s hs v)) = (∑ i ∈ s, f i) / s.card := by
  let e := s.orderIsoOfFin rfl
  let g : Fin s.card → ℝ := fun j => f (e j)
  have hsum : ∑ j, g j = ∑ i ∈ s, f i := by
    rw [sum_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    exact Fintype.sum_equiv e.toEquiv g (fun i => f i) (fun j => rfl)
  have hpt : ∀ v : ℝ, f (donor s hs v) =
      ∑ j : Fin s.card, (if drawRank (card_pos.mpr hs) v = j then (1:ℝ) else 0) * g j := by
    intro v
    simp [ite_mul, donor, g, e]
  calc
    _ = (draw hm).avg (fun v => ∑ j : Fin s.card,
          (if drawRank (card_pos.mpr hs) v = j then (1:ℝ) else 0) * g j) :=
      (draw hm).congr (fun v _ => hpt v)
    _ = ∑ j : Fin s.card, (1/(s.card:ℝ)) * g j := by
      rw [Law.sum_avg]
      apply sum_congr rfl
      intro j _
      rw [Law.mul_right]
      rw [← draw_rank_law hm (card_pos.mpr hs) hsm j, Law.prob]
      apply congrArg (· * g j)
      apply Law.congr
      intro v _
      by_cases h : drawRank (card_pos.mpr hs) v = j <;> simp [h]
    _ = _ := by rw [← mul_sum, hsum]; ring

end GroupSteiner

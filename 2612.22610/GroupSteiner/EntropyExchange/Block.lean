import GroupSteiner.EntropyExchange.Bucket
import GroupSteiner.EntropyExchange.Words
import GroupSteiner.EntropyExchange.Gain

/-! One tested block and one value y of its longer prefix.
The pivot is a record witnessing y. Duplicates cause no problem. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

structure Block (ι α : Type*) (t : ℕ) where
  W : ι → Word α t
  ht : 0 < t
  d : ℕ
  hd : 0 < d
  hdt : d ≤ t
  pivot : ι

namespace Block
variable {ι α : Type*} {t : ℕ} (b : Block ι α t)

def X : ι → List α := prefixes b.W (t-b.d)
def Y : ι → List α := prefixes b.W (t-b.d/2)
def Z : ι → α := fun i => lastLetter b.ht (b.W i)

def x := b.X b.pivot
def y := b.Y b.pivot

theorem xy {i j : ι} (h : b.Y i = b.Y j) : b.X i = b.X j :=
  pref_mono (a:=t-b.d) (b:=t-b.d/2) (by omega) h

variable [Fintype ι]

def pool (z : α) : Finset ι :=
  fiber (fun i => (b.X i, b.Z i)) (b.x,z)

def part (z : α) : Finset ι :=
  fiber (fun i => (b.Y i, b.Z i)) (b.y,z)

@[simp] theorem mem_pool {z : α} {i : ι} :
    i ∈ b.pool z ↔ b.X i = b.x ∧ b.Z i = z := by simp [pool]

@[simp] theorem mem_part {z : α} {i : ι} :
    i ∈ b.part z ↔ b.Y i = b.y ∧ b.Z i = z := by simp [part]

theorem part_sub (z : α) : b.part z ⊆ b.pool z := by
  intro i hi
  obtain ⟨h,hz⟩ := b.mem_part.mp hi
  exact b.mem_pool.mpr ⟨b.xy h,hz⟩

theorem pool_sub (z : α) : b.pool z ⊆ fiber b.Z z :=
  fun _ hi => mem_fiber.mpr (b.mem_pool.mp hi).2

def rate (z : α) := portion (b.pool z) (b.part z)

theorem rate_le (z : α) : b.rate z ≤ 1 := by
  by_cases hp : 0 < (b.pool z).card
  · have hp' : 0 < ((b.pool z).card:ℝ) := by exact_mod_cast hp
    rw [rate, portion, div_le_iff₀ hp',one_mul]
    exact_mod_cast card_le_card (b.part_sub z)
  · have h := Nat.eq_zero_of_not_pos hp
    simp [rate, portion,h]

theorem rate_at {i : ι} (hi : b.Y i = b.y) : 0 < b.rate (b.Z i) :=
  portion_pos (b.part_sub _) ⟨i,b.mem_part.mpr ⟨hi,rfl⟩⟩

theorem rate_grid {z : α} (hp : 0 < b.rate z) :
    b.rate z ∈ grid (Fintype.card ι) := by
  have ha : 0 < (b.part z).card := by
    by_contra! h
    simp [rate, portion, Nat.eq_zero_of_le_zero h] at hp
  exact mem_grid ha (card_le_card (b.part_sub z)) (card_le_univ _)

def rare (δ : ℝ) (z : α) : Prop := 0 < b.rate z ∧ b.rate z ≤ δ

def selected (δ : ℝ) : Finset ι :=
  (fiber b.Y b.y).filter (fun i => b.rare δ (b.Z i))

@[simp] theorem mem_selected {δ : ℝ} {i : ι} :
    i ∈ b.selected δ ↔ b.Y i = b.y ∧ b.rare δ (b.Z i) := by simp [selected]

def beta (δ : ℝ) : ℝ := portion (fiber b.Y b.y) (b.selected δ)

theorem y_pos : 0 < ((fiber b.Y b.y).card:ℝ) := fiber_pos_at b.Y b.pivot

theorem beta_le (δ : ℝ) : b.beta δ ≤ 1 := by
  rw [beta, portion, div_le_iff₀ b.y_pos,one_mul]
  exact_mod_cast card_filter_le _ _

structure Fires (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1
  trigger : 256 * δ ≤ b.beta δ

variable {b} {δ : ℝ}

theorem Fires.nonempty (h : b.Fires δ) : (b.selected δ).Nonempty := by
  have hp := h.pos
  have hb := h.trigger
  by_contra! he
  simp [beta,portion,he] at hb
  linarith

theorem Fires.sides [LinearOrder ι] (h : b.Fires δ) {z : α} (hz : b.rare δ z) :
    (b.part z).Nonempty ∧ (b.pool z \ b.part z).Nonempty :=
  sides_nonempty (b.part_sub z) hz.1 (hz.2.trans_lt h.lt)

variable (b)

theorem sum_parts (δ : ℝ) :
    ∑ z ∈ values b.Z, (if b.rare δ z then ((b.part z).card:ℝ) else 0) =
      ((b.selected δ).card : ℝ) := by
  let f := fun i => if i ∈ b.selected δ then (1:ℝ) else 0
  have hsum (z : α) :
      (if b.rare δ z then ((b.part z).card:ℝ) else 0) = ∑ i ∈ fiber b.Z z, f i := by
    unfold f
    rw [sum_boole]
    split
    next h =>
      congr 2
      ext i
      simp only [mem_filter, mem_fiber, mem_selected, mem_part]
      constructor
      · rintro ⟨hi,hz⟩
        exact ⟨hz,hi,hz.symm ▸ h⟩
      · exact fun hi => ⟨hi.2.1,hi.1⟩
    next h =>
      have he : (fiber b.Z z).filter (· ∈ b.selected δ) = ∅ := by
        ext i
        simp only [mem_filter, mem_fiber, mem_selected, notMem_empty, iff_false]
        rintro ⟨hz,_,hi⟩
        exact h (hz ▸ hi)
      rw [he]; simp
  rw [sum_congr rfl (fun z _ => hsum z), sum_fibers]
  unfold f
  rw [sum_boole]
  congr 2
  ext i
  simp

variable [Nonempty ι]

def p : ℝ := freq b.Y b.y

theorem p_pos : 0 < b.p := freq_pos_at b.Y b.pivot

theorem p_beta (δ : ℝ) : b.p * b.beta δ =
    (b.selected δ).card / (Fintype.card ι:ℝ) := by
  rw [p, freq, beta, portion]
  have h := b.y_pos
  field_simp

def marked (δ : ℝ) (w : Word α t) : Prop :=
  pref (t-b.d/2) w = b.y ∧ b.rare δ (lastLetter b.ht w)

theorem marked_mass (δ : ℝ) : eventMass b.W (b.marked δ) = b.p * b.beta δ := by
  rw [eventMass, prob_rows, p_beta]
  have he : univ.filter (fun i => b.marked δ (b.W i)) = b.selected δ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_selected]
    rfl
  rw [he]

end Block
end GroupSteiner

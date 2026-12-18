import DirectedSteiner.Rounding.Descent

/-! Adjacent levels partition the ordered leaves into nested blocks. Only the parent blocks at the two ends of a path interval can cross its boundary. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Interval

def tile (w p : ℕ) : Interval := ⟨p / w * w,(p / w + 1)*w⟩

theorem belongs {w : ℕ} (hw : 0 < w) (p : ℕ) :
    (tile w p).a ≤ p ∧ p < (tile w p).b := by
  exact ⟨by simpa [tile,mul_comm] using Nat.mul_div_le p w,
    by simpa [tile,mul_comm] using Nat.lt_mul_div_succ p hw⟩

theorem nested {w z c : ℕ} (hc : 0 < c)
    (hs : w = z*c) (p : ℕ) : (tile z p).Inside (tile w p) := by
  obtain ⟨ha,hb⟩ := belongs hc (p/z)
  simp only [tile] at ha hb
  simp only [Inside,tile,hs,← Nat.div_div_eq_div_mul]
  constructor
  · simpa only [mul_assoc,mul_comm c z] using Nat.mul_le_mul_right z ha
  · simpa only [mul_assoc,mul_comm c z] using Nat.mul_le_mul_right z hb

theorem boundary {w p : ℕ} {W : Interval} (hw : 0 < w) (hin : W.a ≤ p) (hout : p < W.b)
    (hc : ¬(tile w p).Inside W) : p / w ∈ ({W.a / w,(W.b-1) / w} : Finset ℕ) := by
  simp only [Inside,tile] at hc
  by_cases h : W.a ≤ p / w * w
  · have hr : W.b < (p / w+1)*w := by omega
    have hl := (belongs hw p).1
    simp only [tile] at hl
    exact mem_insert_of_mem (mem_singleton.mpr (Nat.div_eq_of_lt_le (by omega) (by omega)).symm)
  · have hr := (belongs hw p).2
    simp only [tile] at hr
    exact mem_insert.mpr (.inl (Nat.div_eq_of_lt_le (by omega) (by omega)).symm)

end Interval

structure Shape where
  levels : ℕ
  pos : 0 < levels
  width : ℕ → ℕ
  arity : ℕ → ℕ
  unit : width levels = 1
  wide : ∀ i, 0 < width i
  many : ∀ i, 0 < arity i
  split : ∀ i, i < levels → width i = width (i+1) * arity i

namespace Shape
variable (S : Shape)

def block (i p : ℕ) : Interval :=
  if i = 0 then ⟨0,S.width 0 + 1⟩ else Interval.tile (S.width i) p

theorem under {i p : ℕ} (hi : i < S.levels) (hp : p < S.width 0) :
    (S.block (i+1) p).Inside (S.block i p) := by
  have h := Interval.nested (S.many i) (S.split i hi) p
  rw [block,ite_eq_right (Nat.succ_ne_zero _),block]
  split
  · subst i
    refine ⟨Nat.zero_le _,h.2.trans ?_⟩
    simp [Interval.tile,Nat.div_eq_of_lt hp]
  · exact h

theorem nonempty (i p : ℕ) : (S.block (i+1) p).a < (S.block (i+1) p).b := by
  rw [block,ite_eq_right (Nat.succ_ne_zero _)]
  exact lt_of_le_of_lt (Interval.belongs (S.wide _) p).1 (Interval.belongs (S.wide _) p).2

theorem last (p : ℕ) : S.block S.levels p = Interval.single p := by
  simp [block,S.pos.ne',S.unit,Interval.tile,Interval.single]

def parents (i : ℕ) (W : Interval) : Finset ℕ :=
  if i = 0 then {0} else {W.a / S.width i,(W.b-1) / S.width i}

def children (i : ℕ) (W : Interval) : Finset ℕ :=
  ((S.parents i W) ×ˢ range (S.arity i)).image (fun v => S.arity i * v.1 + v.2)

theorem few (i : ℕ) (W : Interval) : (S.children i W).card ≤ 2*S.arity i := by
  have hp : (S.parents i W).card ≤ 2 := by
    unfold parents
    split
    · simp
    · exact (card_insert_le ..).trans (by simp)
  exact card_image_le.trans (by rw [card_product,card_range]; exact Nat.mul_le_mul_right _ hp)

theorem within {i p : ℕ} {W : Interval} (hi : i < S.levels) (hp : p < S.width 0)
    (hc : (S.block (i+1) p).Cuts (S.block i p) W) :
    p / S.width (i+1) ∈ S.children i W := by
  obtain ⟨hin,hout⟩ := hc
  rw [block,ite_eq_right (Nat.succ_ne_zero _)] at hin
  have parent : p / S.width i ∈ S.parents i W := by
    rw [block] at hout
    unfold parents
    split
    · subst i; simp [Nat.div_eq_of_lt hp]
    · rename_i h; rw [ite_eq_right h] at hout
      obtain ⟨ha,hb⟩ := Interval.belongs (S.wide (i+1)) p
      exact Interval.boundary (S.wide i) (hin.1.trans ha) (hb.trans_le hin.2) hout
  refine mem_image.mpr ⟨(p / S.width i, (p / S.width (i+1)) % S.arity i),
    mem_product.mpr ⟨parent, mem_range.mpr (Nat.mod_lt _ (S.many i))⟩,?_⟩
  dsimp
  rw [S.split i hi,← Nat.div_div_eq_div_mul,Nat.div_add_mod]

end Shape
end DirectedSteiner.Rounding

import GroupSteiner.CompressedTour.Time

/-! Joining finite schedules. The lower bound on service time is stated
for every subset of the groups, so it can be applied to the missed set
after the shift has been fixed. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V G : Type} {X : Space V} {m n : ℕ} {u v w : V} {x y : Line V}

def splice (x y : Line V) (m : ℕ) : Line V := fun i => if i < m then x i else y (i-m)

theorem splice_left (he : x m = y 0) {i : ℕ} (hi : i ≤ m) : splice x y m i = x i := by
  rcases eq_or_lt_of_le hi with rfl|hi
  · simp [splice,he]
  · exact ite_eq_left hi

theorem splice_right (x y : Line V) (m i : ℕ) : splice x y m (m+i) = y i := by simp [splice]

theorem splice_sum {α : Type*} [AddCommMonoid α] (r : V × ℕ → V × ℕ → α)
    (he : x m = y 0) (n : ℕ) :
    ∑ i ∈ range (m+n), r (splice x y m i) (splice x y m (i+1)) =
      (∑ i ∈ range m, r (x i) (x (i+1))) + ∑ i ∈ range n, r (y i) (y (i+1)) := by
  rw [sum_range_add]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    rw [splice_left he (mem_range.mp hi).le,splice_left he (mem_range.mp hi)]
  · simp only [add_assoc,splice_right]

structure Segment (X : Space V) (u v : V) (x : Line V) (m : ℕ) : Prop where
  start : x 0 = (u,0)
  stop : x m = (v,0)
  fair : ∀ i < m, Fair X (x i) (x (i+1))

theorem Segment.join (a : Segment X u v x m) (b : Segment X v w y n) :
    Segment X u w (splice x y m) (m+n) := by
  have he := a.stop.trans b.start.symm
  refine ⟨(splice_left he (Nat.zero_le _)).trans a.start,(splice_right ..).trans b.stop,?_⟩
  intro i hi
  by_cases h : i < m
  · rw [splice_left he h.le,splice_left he h]
    exact a.fair _ h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    rw [add_assoc,splice_right,splice_right]
    exact b.fair j (by omega)

def serves (f : V → Finset G) (a : Finset G) (u : V) : ℕ :=
  if ∃ i ∈ a, i ∈ f u then 1 else 0

theorem serves_mono (f : V → Finset G) {a b : Finset G} (h : a ⊆ b) (u : V) :
    serves f a u ≤ serves f b u := by
  unfold serves
  split
  · rename_i ha
    obtain ⟨i,hi,hf⟩ := ha
    rw [ite_eq_left (show ∃ i ∈ b, i ∈ f u from ⟨i,h hi,hf⟩)]
  · exact Nat.zero_le _

def tally (f : V → Finset G) (a : Finset G) (y : Line V) (n : ℕ) :=
  ∑ i ∈ range n, serves f a (y i).1

theorem tally_mono (f : V → Finset G) {a b : Finset G} (h : a ⊆ b) (x : Line V) (m : ℕ) :
    tally f a x m ≤ tally f b x m := sum_le_sum (fun _ _ => serves_mono f h _)

theorem tally_splice (f : V → Finset G) (a : Finset G) (he : x m = y 0) (n : ℕ) :
    tally f a (splice x y m) (m+n) = tally f a x m + tally f a y n :=
  splice_sum (fun z _ => serves f a z.1) he n

theorem travel_splice (X : Space V) (he : x m = y 0) (n : ℕ) :
    travel X (splice x y m) 0 (m+n) = travel X x 0 m + travel X y 0 n := by
  simpa only [travel,jump,zero_add] using splice_sum (fun z w => X.dist z.1 w.1) he n

variable {f : V → Finset G} {M k : ℕ} {a b : Finset G}

def Service (f : V → Finset G) (M k : ℕ) (a : Finset G) (x : Line V) (m : ℕ) :=
  ∀ c ⊆ a, M*c.card ≤ 2*k*tally f c x m

theorem Service.join [DecidableEq G] (p : Service f M k a x m) (q : Service f M k b y n)
    (he : x m = y 0) : Service f M k (a ∪ b) (splice x y m) (m+n) := by
  intro c hc
  have hs : c \ a ⊆ b := fun i hi =>
    (mem_union.mp (hc (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have hp := (p _ inter_subset_right).trans
    (Nat.mul_le_mul_left _ (tally_mono f (inter_subset_left (s₁:=c)) x m))
  have hq := (q _ hs).trans (Nat.mul_le_mul_left _ (tally_mono f sdiff_subset y n))
  rw [tally_splice f c he,mul_add]
  rw [← card_sdiff_add_card_inter c a,mul_add,add_comm]
  exact Nat.add_le_add hp hq

end GroupSteiner.Tour

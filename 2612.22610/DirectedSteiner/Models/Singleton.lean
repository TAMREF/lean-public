import DirectedSteiner.Models.Tree

/-! Section 16.2. A terminal for a conflicting pair can only be reached
by a different tuple of one of its two blocks. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Singleton

variable {p : ℕ} {I X : Type}

abbrev Tuples (s : Fin p → Finset I) (X : Type) (i : Fin p) := ↥(s i) → X
abbrev Choice (s : Fin p → Finset I) (X : Type) := Σ i, Tuples s X i

variable {s : Fin p → Finset I}

def Conflict (y z : Choice s X) :=
  y.1 ≠ z.1 ∧ ∃ i, ∃ hy : i ∈ s y.1, ∃ hz : i ∈ s z.1, y.2 ⟨i,hy⟩ ≠ z.2 ⟨i,hz⟩

abbrev Target (s : Fin p → Finset I) (X : Type) :=
  Fin p ⊕ {e : Choice s X × Choice s X // Conflict e.1 e.2}

def serves (y : Choice s X) : Target s X → Prop
  | .inl i => y.1 = i
  | .inr e => (y.1 = e.val.1.1 ∧ y ≠ e.val.1) ∨ (y.1 = e.val.2.1 ∧ y ≠ e.val.2)

def covers (S : Finset (Choice s X)) := ∀ t : Target s X, ∃ y ∈ S, serves y t

def tuple (s : Fin p → Finset I) (x : I → X) (i : Fin p) : Tuples s X i :=
  fun a => x a.val

def pick (s : Fin p → Finset I) (x : I → X) (i : Fin p) : Choice s X :=
  ⟨i,tuple s x i⟩

def assignment (s : Fin p → Finset I) (x : I → X) := univ.image (pick s x)

theorem pick_mem (x : I → X) (i : Fin p) : pick s x i ∈ assignment s x :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem forced {x : I → X} {y : Choice s X} (hy : y ∈ assignment s x) :
    pick s x y.1 = y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  rfl

theorem cover_assignment (s : Fin p → Finset I) (x : I → X) :
    covers (assignment s x) := by
  rintro (i|⟨⟨y,z⟩,hc⟩)
  · exact ⟨_,pick_mem x i,rfl⟩
  · by_cases hy : pick s x y.1 = y
    · have hz : pick s x z.1 ≠ z := by
        intro hz
        have h' : Conflict (pick s x y.1) (pick s x z.1) := by rw [hy,hz]; exact hc
        obtain ⟨_,_,_,_,hn⟩ := h'
        exact hn rfl
      exact ⟨_,pick_mem x z.1,Or.inr ⟨rfl,hz⟩⟩
    · exact ⟨_,pick_mem x y.1,Or.inl ⟨rfl,hy⟩⟩

theorem assignment_minimal {x : I → X} {S : Finset (Choice s X)}
    (hsub : S ⊆ assignment s x) (hc : covers S) : S = assignment s x := by
  apply Subset.antisymm hsub
  intro y hy
  obtain ⟨z,hz,he⟩ := hc (.inl y.1)
  change z.1 = y.1 at he
  rw [← forced hy,← he,forced (hsub hz)]
  exact hz

variable {S : Finset (Choice s X)} {bad : Invalid (Tuples s X)}

def price (bad : Invalid (Tuples s X)) (y : Choice s X) : ℕ :=
  1 + if bad y.1 y.2 then 1 else 0

def bill (bad : Invalid (Tuples s X)) (S : Finset (Choice s X)) :=
  ∑ y ∈ S, price bad y

def selected (S : Finset (Choice s X)) (i : Fin p) := S.filter (fun y => y.1 = i)

def cheap (bad : Invalid (Tuples s X)) (S : Finset (Choice s X)) :=
  univ.filter (fun i => bill bad (selected S i) < 2)

theorem assignment_bill (bad : Invalid (Tuples s X)) (x : I → X) :
    bill bad (assignment s x) = p + (violations bad (tuple s x)).card := by
  have hi : Function.Injective (pick s x) := fun _ _ he => congrArg Sigma.fst he
  rw [bill,assignment,sum_image hi.injOn]
  simp only [price,pick,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,violations,card_filter]
  apply congrArg (p + ·)
  exact sum_congr rfl fun i _ => by by_cases h : bad i (tuple s x i) <;> simp [h]

theorem selected_nonempty (hc : covers S) (i : Fin p) : (selected S i).Nonempty := by
  obtain ⟨y,hy,he⟩ := hc (.inl i)
  exact ⟨y,mem_filter.mpr ⟨hy,he⟩⟩

theorem cheap_single (hc : covers S) {i : Fin p} (hi : i ∈ cheap bad S) :
    ∃ y, selected S i = {y} ∧ ¬ bad y.1 y.2 := by
  have hb : bill bad (selected S i) < 2 := (mem_filter.mp hi).2
  have hr : (selected S i).card ≤ bill bad (selected S i) := by
    calc
      _ = ∑ _ ∈ selected S i, 1 := by simp
      _ ≤ _ := sum_le_sum fun y _ => Nat.le_add_right _ _
  have hp := card_pos.mpr (selected_nonempty hc i)
  obtain ⟨y,he⟩ := card_eq_one.mp (show (selected S i).card = 1 by omega)
  refine ⟨y,he,?_⟩
  intro hn
  simp [he,bill,price,hn] at hb

theorem unique_cheap (hc : covers S) {y z : Choice s X} (hy : y ∈ S)
    (hi : y.1 ∈ cheap bad S) (hz : z ∈ S) (he : z.1 = y.1) : z = y := by
  obtain ⟨w,hw,_⟩ := cheap_single hc hi
  have hy' : y ∈ selected S y.1 := mem_filter.mpr ⟨hy,rfl⟩
  have hz' : z ∈ selected S y.1 := mem_filter.mpr ⟨hz,he⟩
  rw [hw,mem_singleton] at hy' hz'
  exact hz'.trans hy'.symm

theorem agree (hc : covers S) {y z : Choice s X} (hy : y ∈ S)
    (hi : y.1 ∈ cheap bad S) (hz : z ∈ S) (hj : z.1 ∈ cheap bad S)
    {a : I} (ha : a ∈ s y.1) (ha' : a ∈ s z.1) : y.2 ⟨a,ha⟩ = z.2 ⟨a,ha'⟩ := by
  by_cases he : z.1 = y.1
  · obtain rfl := unique_cheap hc hy hi hz he
    rfl
  by_contra hn
  have hconf : Conflict y z := ⟨Ne.symm he,a,ha,ha',hn⟩
  obtain ⟨w,hw,hw'⟩ := hc (.inr ⟨(y,z),hconf⟩)
  rcases hw' with ⟨he',hne⟩|⟨he',hne⟩
  · exact hne (unique_cheap hc hy hi hw he')
  · exact hne (unique_cheap hc hz hj hw he')

variable [Nonempty X]

/-- The singleton choices have a common extension, including variables
that occur in no cheap block. -/
theorem extend (hc : covers S) (bad : Invalid (Tuples s X)) :
    ∃ x : I → X, ∀ i ∈ cheap bad S, ¬ bad i (tuple s x i) := by
  have for_var (a : I) : ∃ u : X, ∀ y ∈ S, y.1 ∈ cheap bad S →
      ∀ h : a ∈ s y.1, u = y.2 ⟨a,h⟩ := by
    by_cases h : ∃ y ∈ S, y.1 ∈ cheap bad S ∧ a ∈ s y.1
    · obtain ⟨z,hz,hj,ha⟩ := h
      exact ⟨z.2 ⟨a,ha⟩,fun _ hy hi hb => agree hc hz hj hy hi ha hb⟩
    · exact ⟨Classical.arbitrary X,fun y hy hi ha => (h ⟨y,hy,hi,ha⟩).elim⟩
  choose x hx using for_var
  refine ⟨x,?_⟩
  intro i hi
  obtain ⟨⟨j,u⟩,he,hv⟩ := cheap_single hc hi
  have hm : (⟨j,u⟩ : Choice s X) ∈ selected S i := he.symm ▸ mem_singleton_self _
  obtain ⟨hu,hj⟩ := mem_filter.mp hm
  change j = i at hj
  subst j
  have ht : tuple s x i = u := funext fun a => hx _ _ hu hi a.property
  rw [ht]
  exact hv

/-- The exact unexpanded bound 2p-a. -/
theorem singleton (hc : covers S) {a : ℕ}
    (hneg : ∀ x : I → X, (univ.filter fun i => ¬ bad i (tuple s x i)).card ≤ a) :
    2*p ≤ bill bad S + a := by
  obtain ⟨x,hx⟩ := extend hc bad
  have hcheap : (cheap bad S).card ≤ a :=
    (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,hx i hi⟩)).trans (hneg x)
  have hs : bill bad S = ∑ i, bill bad (selected S i) :=
    (sum_fiberwise S Sigma.fst (price bad)).symm
  rw [hs]
  apply le_trans _ (Nat.add_le_add_left hcheap _)
  rw [cheap,card_filter,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin p, 2 := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      split
      · rename_i hl
        obtain ⟨y,he,hv⟩ := cheap_single (bad:=bad) hc (mem_filter.mpr ⟨mem_univ i,hl⟩)
        simp [he,bill,price,hv]
      · omega

theorem singlemargin {η : ℝ} {a : ℕ} (hη : η < 1) (h : (a:ℝ)+4 ≤ η*p) :
    (p:ℝ)+2 ≤ (2*p-a)/(2-η) := by
  have hpos : 0 ≤ η := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le (Nat.cast_nonneg (α:=ℝ) p),
      Nat.cast_nonneg (α:=ℝ) a]
  rw [le_div_iff₀ (by linarith)]
  linarith

end DirectedSteiner.Models.Singleton

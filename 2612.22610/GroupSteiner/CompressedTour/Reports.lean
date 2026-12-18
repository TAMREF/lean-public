import GroupSteiner.CompressedTour.Shift

/-! Groups at slots that can afford their descent. These sets are for the
existence proof only. Search sees just a terminal's group set. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour

variable {V G : Type} [Fintype V] [DecidableEq G] {X : Space V} {C : Layout}
    {y : Line V} {r : V} {d t s s' : ℕ} {a : Finset G} {f : V → Finset G}

def collected (X : Space V) (C : Layout) (f : V → Finset G) (y : Line V) (d t s : ℕ) :=
  (range (C.span d)).biUnion fun l =>
    if Good X C y d t s l then f (y (t+l)).1 else ∅

theorem mem_collected {g : G} :
    g ∈ collected X C f y d t s ↔
      ∃ l < C.span d, Good X C y d t s l ∧ g ∈ f (y (t+l)).1 := by
  simp only [collected,mem_biUnion,mem_range]
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  split <;> simp_all

theorem collected_mono (h : s ≤ s') :
    collected X C f y d t s ⊆ collected X C f y d t s' := by
  intro g hg
  obtain ⟨l,hl,hb,hg⟩ := mem_collected.mp hg
  exact mem_collected.mpr ⟨l,hl,⟨hb.1,hb.2.trans h⟩,hg⟩

theorem collected_leaf : collected X C f y 0 t s ⊆ f (y t).1 := by
  intro g hg
  obtain ⟨l,hl,_,hg⟩ := mem_collected.mp hg
  have ht : l = 0 := by simpa [Layout.span] using hl
  simpa [ht] using hg

theorem empty_long (hl : ¬ Short X C y (d+1) t) : collected X C f y (d+1) t s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro g hg
  obtain ⟨l,ha,hb,_⟩ := mem_collected.mp hg
  exact hl (hb.short ha)

def childReports (X : Space V) (C : Layout) (f : V → Finset G) (y : Line V)
    (d t s i : ℕ) :=
  let a := pairCharge X C y d t i
  if a ≤ s then collected X C f y d (t+i*C.span d) (s-a) else ∅

theorem collected_split : collected X C f y (d+1) t s ⊆
    (range C.P.q).biUnion (childReports X C f y d t s) := by
  intro g hg
  obtain ⟨l,hl,hb,hg⟩ := mem_collected.mp hg
  rw [C.span_succ] at hl
  let i := l / C.span d
  let j := l % C.span d
  have hi : i < C.P.q := (Nat.div_lt_iff_lt_mul (C.span_pos d)).mpr hl
  have hj : j < C.span d := Nat.mod_lt _ (C.span_pos d)
  have he : i*C.span d + j = l := Nat.div_add_mod' _ _
  have hc : Good X C y (d+1) t s (i*C.span d+j) := he.symm ▸ hb
  obtain ⟨h₁,h₂⟩ := hc.child hj
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,?_⟩
  simp only [childReports,ite_eq_left h₁]
  exact mem_collected.mpr ⟨j,hj,h₂,by rw [add_assoc,he]; exact hg⟩

theorem missed_tally (H : Circuit X C r y) (t : ℕ)
    (c : Finset G) (hd : Disjoint c (collected X C f y C.D t C.P.S)) :
    (tally f c y C.M:ℝ) ≤ ∑ i ∈ range C.M, hit (¬ Good X C y C.D t C.P.S i) := by
  have he : ∑ i ∈ range C.M, serves f c (y (i+t)).1 = tally f c y C.M :=
    rotate_sum (fun i => serves f c (y i).1) (fun i => by rw [H.periodic]) _
  rw [← he,Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  unfold serves
  split
  · rename_i hh
    obtain ⟨g,hg,hf⟩ := hh
    have hm : ¬ Good X C y C.D t C.P.S i := fun h =>
      disjoint_left.mp hd hg (mem_collected.mpr ⟨i,mem_range.mp hi,h,by rw [add_comm]; exact hf⟩)
    rw [hit_of hm,Nat.cast_one]
  · rw [Nat.cast_zero]
    exact hit_nonneg _

theorem half (H : Circuit X C r y) (hn : Fintype.card V ≤ C.n)
    (hs : Service f C.M a.card a y C.M) :
    ∃ t < C.M, a.card ≤ 2*(a ∩ collected X C f y C.D t C.P.S).card := by
  obtain ⟨t,ht,ht'⟩ := shift H hn
  let b := collected X C f y C.D t C.P.S
  let c := a \ b
  have hm : (tally f c y C.M:ℝ) ≤ (C.M:ℝ)/4 :=
    (missed_tally (f:=f) H t c sdiff_disjoint).trans ht'
  have hh : 4*tally f c y C.M ≤ C.M := by
    exact_mod_cast (by linarith : (4:ℝ)*tally f c y C.M ≤ C.M)
  have hd : 2*c.card ≤ a.card := by
    apply Nat.le_of_mul_le_mul_left _ C.M_pos
    linarith only [Nat.mul_le_mul_left a.card hh,hs c sdiff_subset]
  refine ⟨t,ht,?_⟩
  change a.card ≤ 2*(a ∩ b).card
  unfold c at hd
  have := card_sdiff_add_card_inter a b
  omega

end GroupSteiner.Tour

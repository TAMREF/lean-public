import GroupSteiner.EntropyExchange.Draw

/-! The exchange restricted to one bucket with prefix x.
Here s is the set of records in that bucket and a is the subset at y.
The cost function is arbitrary subject to the suffix-length bound. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

abbrev Sample := ℝ × ℝ

def coins (ι : Type*) [Fintype ι] [Nonempty ι] : Law Sample :=
  (draw (Fintype.card_pos (α:=ι))).prod (draw (Fintype.card_pos (α:=ι)))

theorem coins_card (ι : Type*) [Fintype ι] [Nonempty ι] :
    (coins ι).support.card ≤ (Fintype.card ι + 1)^4 := by
  change (grid (Fintype.card ι) ×ˢ grid (Fintype.card ι)).card ≤ _
  rw [card_product, show 4=2+2 by decide, pow_add]
  exact Nat.mul_le_mul (grid_card _) (grid_card _)

theorem coins_cdf {ι : Type*} [Fintype ι] [Nonempty ι] {δ : ℝ}
    (hδ : δ ∈ grid (Fintype.card ι)) : (coins ι).prob (fun ω => ω.1 ≤ δ) = δ := by
  rw [coins, Law.prob, Law.avg_prod]
  refine Eq.trans ?_ (draw_cdf Fintype.card_pos hδ)
  apply Law.congr
  intro u _
  by_cases hu : u ≤ δ <;> simp [hu]

variable {ι : Type*} [LinearOrder ι]

def portion (s a : Finset ι) : ℝ := (a.card : ℝ) / s.card

omit [LinearOrder ι] in
theorem portion_pos {s a : Finset ι} (h : a ⊆ s) (ha : a.Nonempty) : 0 < portion s a :=
  div_pos (by exact_mod_cast card_pos.mpr ha)
    (by exact_mod_cast (card_pos.mpr ha).trans_le (card_le_card h))

theorem sides_nonempty {s a : Finset ι} (h : a ⊆ s)
    (hp : 0 < portion s a) (hl : portion s a < 1) : a.Nonempty ∧ (s \ a).Nonempty := by
  have ha : a.Nonempty := by
    by_contra! he
    simp [portion,he] at hp
  have hs : 0 < (s.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ha).trans_le (card_le_card h)
  rw [portion, div_lt_iff₀ hs, one_mul] at hl
  have hlt : a.card < s.card := by exact_mod_cast hl
  exact ⟨ha, card_pos.mp (by rw [card_sdiff_of_subset h]; omega)⟩

/-- Keep members of k. All other records in the bucket copy the same donor. -/
def replaceBy (k : Finset ι) (v : ℝ) (i : ι) : ι :=
  if hk : k.Nonempty then if i ∈ k then i else donor k hk v else i

theorem replaceBy_mem {k : Finset ι} (hk : k.Nonempty) (v : ℝ) (i : ι) :
    replaceBy k v i ∈ k := by
  rw [replaceBy, dite_eq_left hk]
  split
  · assumption
  · exact donor_mem _ _ _

theorem replaceBy_self {k : Finset ι} {i : ι} (hi : i ∈ k) (v : ℝ) :
    replaceBy k v i = i := by simp [replaceBy,hi]

theorem replaceBy_together {α : Type*} (W : ι → α) (k : Finset ι) (v : ℝ) {i j : ι}
    (h : W i = W j) (hk : i ∈ k ↔ j ∈ k) :
    W (replaceBy k v i) = W (replaceBy k v j) := by
  simp only [replaceBy]
  split
  · split_ifs <;> first | assumption | rfl | tauto
  · exact h

def kept (s a : Finset ι) (u : ℝ) : Finset ι := if u ≤ portion s a then a else s \ a

def mix (s a : Finset ι) (ω : Sample) (i : ι) : ι :=
  replaceBy (kept s a ω.1) ω.2 i

theorem mix_mem {s a : Finset ι} (h : a ⊆ s) (hp : 0 < portion s a)
    (hl : portion s a < 1) (ω : Sample) (i : ι) :
    mix s a ω i ∈ s ∧ (mix s a ω i ∈ a ↔ ω.1 ≤ portion s a) := by
  obtain ⟨h1,h2⟩ := sides_nonempty h hp hl
  unfold mix kept
  split
  · have he := replaceBy_mem h1 ω.2 i
    exact ⟨h he, iff_of_true he (by assumption)⟩
  · have he := mem_sdiff.mp (replaceBy_mem h2 ω.2 i)
    exact ⟨he.1, iff_of_false he.2 (by assumption)⟩

variable [Fintype ι] [Nonempty ι]

omit [LinearOrder ι] in
theorem portion_draw {s a : Finset ι} (h : a ⊆ s) :
    (draw (Fintype.card_pos (α:=ι))).prob (fun u => u ≤ portion s a) = portion s a :=
  draw_ratio _ (card_le_card h) (card_le_univ _)

/-- Conditional on the kept side k, the mean empirical law is the uniform
law on k, with total weight |s|. -/
theorem replaceBy_mean {s k : Finset ι} (h : k ⊆ s) (hk : k.Nonempty) (f : ι → ℝ) :
    (draw (Fintype.card_pos (α:=ι))).avg
      (fun v => ∑ i ∈ s, f (replaceBy k v i)) = s.card * ((∑ i ∈ k, f i) / k.card) := by
  let P := draw (Fintype.card_pos (α:=ι))
  have hp : 0 < (k.card:ℝ) := by exact_mod_cast card_pos.mpr hk
  have hpt (v : ℝ) :
      ∑ i ∈ s, f (replaceBy k v i) =
        (s \ k).card * f (donor k hk v) + ∑ i ∈ k, f i := by
    rw [← sum_sdiff h, ← nsmul_eq_mul, ← sum_const]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl (fun i hi => by rw [replaceBy, dite_eq_left hk,
        ite_eq_right (mem_sdiff.mp hi).2])
    · exact sum_congr rfl (fun i hi => by rw [replaceBy_self hi])
  simp only [hpt, Law.add, Law.const, Law.mul_left, donor_law _ _ hk (card_le_univ k) f,
    card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  field_simp
  ring

theorem mix_mean {s a : Finset ι} (h : a ⊆ s) (hp : 0 < portion s a)
    (hl : portion s a < 1) (f : ι → ℝ) :
    (coins ι).avg (fun ω => ∑ i ∈ s, f (mix s a ω i)) = ∑ i ∈ s, f i := by
  obtain ⟨ha,hb⟩ := sides_nonempty h hp hl
  have ha' : 0 < (a.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hb' : 0 < ((s \ a).card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hs' : 0 < (s.card:ℝ) := by exact_mod_cast (card_pos.mpr ha).trans_le (card_le_card h)
  let P := draw (Fintype.card_pos (α:=ι))
  have hpt (u : ℝ) : P.avg (fun v => ∑ i ∈ s, f (mix s a (u,v) i)) =
      if u ≤ portion s a then s.card * ((∑ i ∈ a, f i) / a.card)
      else s.card * ((∑ i ∈ s \ a, f i) / (s \ a).card) := by
    by_cases h' : u ≤ portion s a
    · simpa only [mix, kept, h', ite_true, P] using replaceBy_mean h ha f
    · simpa only [mix, kept, h', ite_false, P] using replaceBy_mean sdiff_subset hb f
  rw [coins, Law.avg_prod]
  change P.avg (fun u => P.avg (fun v => ∑ i ∈ s, f (mix s a (u,v) i))) = _
  simp only [hpt]
  rw [P.avg_ite, portion_draw h, ← sum_sdiff h (f:=f)]
  have hc : ((s \ a).card:ℝ) + a.card = s.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h
  have he : 1 - portion s a = (s \ a).card / (s.card:ℝ) := by
    rw [portion, ← sub_eq_iff_eq_add.mpr hc.symm]
    field_simp
  rw [he, portion]
  field_simp
  ring

omit [Fintype ι] [Nonempty ι] in
theorem replaceBy_cost {s k : Finset ι} (h : k ⊆ s) (hk : k.Nonempty) (v : ℝ)
    (c : ι → ι → ℝ) (hc : ∀ i, c i i = 0) {d : ℝ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, c i j ≤ d) :
    ∑ i ∈ s, c i (replaceBy k v i) ≤ (s \ k).card * d := by
  rw [← sum_sdiff h]
  have he : ∑ i ∈ k, c i (replaceBy k v i) = 0 :=
    sum_eq_zero (by intro i hi; rw [replaceBy_self hi,hc])
  rw [he,add_zero,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun i hi => hd i (mem_sdiff.mp hi).1 _ (h (replaceBy_mem hk v i)))

theorem mix_cost {s a : Finset ι} (h : a ⊆ s) (hp : 0 < portion s a)
    (hl : portion s a < 1) (c : ι → ι → ℝ) (hc : ∀ i, c i i = 0) {d : ℝ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, c i j ≤ d) :
    (coins ι).avg (fun ω => ∑ i ∈ s, c i (mix s a ω i)) ≤
      2 * (a.card:ℝ) * (1 - portion s a) * d := by
  obtain ⟨ha,hb⟩ := sides_nonempty h hp hl
  let P := draw (Fintype.card_pos (α:=ι))
  rw [coins, Law.avg_prod]
  refine le_trans (b := P.avg (fun u => if u ≤ portion s a then
      (s \ a).card * d else a.card * d)) (P.mono ?_) ?_
  · intro u _
    apply P.le_of_le
    intro v _
    simp only [mix,kept]
    split
    · exact replaceBy_cost h ha v c hc hd
    · simpa only [Finset.sdiff_sdiff_eq_self h] using replaceBy_cost sdiff_subset hb v c hc hd
  · rw [P.avg_ite,portion_draw h,portion,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
    have hs' : 0 < (s.card:ℝ) := by exact_mod_cast (card_pos.mpr ha).trans_le (card_le_card h)
    apply le_of_eq
    field_simp
    ring

end GroupSteiner

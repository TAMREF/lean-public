import GroupSteiner.EntropyExchange.Block

/-! The synchronized move, its legality and its exact first moments. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Block

variable {ι α : Type*} {t : ℕ} [Fintype ι] [LinearOrder ι]
    (b : Block ι α t) (δ : ℝ)

/-- All buckets use the same pair of cuts. Outside the affected part of
a bucket the donor is the record itself. -/
def source (ω : Sample) (i : ι) : ι :=
  if b.rare δ (b.Z i) ∧ b.X i = b.x then
    mix (b.pool (b.Z i)) (b.part (b.Z i)) ω i else i

def after (ω : Sample) (i : ι) : Word α t := b.W (b.source δ ω i)

variable {b δ}

theorem source_inside {z : α} (hr : b.rare δ z) {i : ι} (hi : i ∈ b.pool z) (ω : Sample) :
    b.source δ ω i = mix (b.pool z) (b.part z) ω i := by
  obtain ⟨hx,hz⟩ := b.mem_pool.mp hi
  simp only [source,hz,hr,hx,and_self,ite_true]

theorem source_outside {z : α} {i : ι} (hi : i ∈ fiber b.Z z) (ho : i ∉ b.pool z)
    (δ : ℝ) (ω : Sample) : b.source δ ω i = i := by
  have hz := mem_fiber.mp hi
  have hx : b.X i ≠ b.x := fun e => ho (b.mem_pool.mpr ⟨e,hz⟩)
  simp [source,hx]

theorem Fires.mixed (h : b.Fires δ) {z : α} (hr : b.rare δ z)
    {i : ι} (hi : i ∈ b.pool z) (ω : Sample) :
    b.source δ ω i ∈ b.pool z ∧ (b.source δ ω i ∈ b.part z ↔ ω.1 ≤ b.rate z) := by
  rw [source_inside hr hi]
  exact mix_mem (b.part_sub z) hr.1 (hr.2.trans_lt h.lt) ω i

theorem Fires.preserve (h : b.Fires δ) (ω : Sample) (i : ι) :
    b.X (b.source δ ω i) = b.X i ∧ b.Z (b.source δ ω i) = b.Z i := by
  by_cases h0 : b.rare δ (b.Z i) ∧ b.X i = b.x
  · have hp := b.mem_pool.mpr ⟨h0.2, rfl⟩
    have he := b.mem_pool.mp (h.mixed h0.1 hp ω).1
    exact ⟨he.1.trans h0.2.symm, he.2⟩
  · simp [source, h0]

theorem Fires.legal (h : b.Fires δ) (ω : Sample) : Copy b.ht b.W (b.after δ ω) := by
  refine ⟨fun i => ⟨b.source δ ω i,rfl⟩, fun i => (h.preserve ω i).2, ?_⟩
  intro i j he
  have hx : b.X i = b.X j := congrArg (pref (t-b.d)) he
  have hy : b.Y i = b.Y j := congrArg (pref (t-b.d/2)) he
  have hz : b.Z i = b.Z j := congrArg (lastLetter b.ht) he
  simp only [after,source,hx,hz]
  split
  · exact replaceBy_together b.W _ _ he (by
      unfold kept
      split <;> simp [hx,hy,hz])
  · exact he

theorem Fires.only_on (h : b.Fires δ) (ω : Sample) (i : ι)
    (hi : b.marked δ (b.after δ ω i)) : ω.1 ≤ δ := by
  have he := h.preserve ω i
  have hy : b.Y (b.source δ ω i) = b.y := hi.1
  have hr : b.rare δ (b.Z (b.source δ ω i)) := hi.2
  rw [he.2] at hr
  have hx : b.X i = b.x := he.1.symm.trans (b.xy hy)
  have hh := (h.mixed hr (b.mem_pool.mpr ⟨hx,rfl⟩) ω).2
  exact (hh.mp (b.mem_part.mpr ⟨hy,he.2⟩)).trans hr.2

/-- In a changed bucket the entire unchosen side disappears. The last
letter is part of the word, so another bucket cannot reintroduce it. -/
theorem Fires.decreases (h : b.Fires δ) (ω : Sample) :
    (values (b.after δ ω)).card < (values b.W).card := by
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨i,rfl⟩ := mem_values.mp hw
    exact in_values _ (b.source δ ω i)
  · obtain ⟨a,ha⟩ := h.nonempty
    have hr := (b.mem_selected.mp ha).2
    obtain ⟨hl,hright⟩ := h.sides hr
    obtain ⟨j,hj,hn⟩ : ∃ j ∈ b.pool (b.Z a), ¬(j ∈ b.part (b.Z a) ↔ ω.1 ≤ b.rate (b.Z a)) := by
      by_cases hv : ω.1 ≤ b.rate (b.Z a)
      · obtain ⟨j,hj⟩ := hright
        exact ⟨j,(mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (e.mpr hv)⟩
      · obtain ⟨j,hj⟩ := hl
        exact ⟨j,b.part_sub _ hj,fun e => hv (e.mp hj)⟩
    intro hs
    obtain ⟨i,hi⟩ := mem_values.mp (hs (in_values b.W j))
    have hx : b.X (b.source δ ω i) = b.X j := congrArg (pref (t-b.d)) hi
    have hy : b.Y (b.source δ ω i) = b.Y j := congrArg (pref (t-b.d/2)) hi
    have hz : b.Z (b.source δ ω i) = b.Z j := congrArg (lastLetter b.ht) hi
    obtain ⟨hjx,hjz⟩ := b.mem_pool.mp hj
    obtain ⟨hix,hiz⟩ := h.preserve ω i
    have hpo := b.mem_pool.mpr ⟨hix.symm.trans (hx.trans hjx),hiz.symm.trans (hz.trans hjz)⟩
    have hh := (h.mixed hr hpo ω).2
    apply hn
    simpa only [mem_part,hy,hz] using hh

variable [Nonempty ι]

/-- Mean preservation in every last-letter bucket, including records
outside the particular x used by this exchange. -/
theorem Fires.bucket_mean (h : b.Fires δ) (z : α) (f : ι → ℝ) :
    (coins ι).avg (fun ω => ∑ i ∈ fiber b.Z z, f (b.source δ ω i)) =
      ∑ i ∈ fiber b.Z z, f i := by
  by_cases hr : b.rare δ z
  · have hoff (ω : Sample) :
        ∑ i ∈ fiber b.Z z \ b.pool z, f (b.source δ ω i) =
        ∑ i ∈ fiber b.Z z \ b.pool z, f i :=
      sum_congr rfl (by
        intro i hi
        rw [source_outside (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2])
    have hon (ω : Sample) :
        ∑ i ∈ b.pool z, f (b.source δ ω i) =
        ∑ i ∈ b.pool z, f (mix (b.pool z) (b.part z) ω i) :=
      sum_congr rfl fun i hi => congrArg f (source_inside hr hi ω)
    have hpt (ω : Sample) :
        ∑ i ∈ fiber b.Z z, f (b.source δ ω i) =
        (∑ i ∈ fiber b.Z z \ b.pool z, f i) +
        ∑ i ∈ b.pool z, f (mix (b.pool z) (b.part z) ω i) := by
      rw [← sum_sdiff (b.pool_sub z), hoff,hon]
    simp only [hpt, Law.add, Law.const, mix_mean (b.part_sub z) hr.1 (hr.2.trans_lt h.lt) f]
    exact sum_sdiff (b.pool_sub z)
  · refine Eq.trans ?_ ((coins ι).const _)
    apply Law.congr
    intro ω _
    exact sum_congr rfl (fun i hi => by simp [source,mem_fiber.mp hi,hr])

theorem Fires.mean (h : b.Fires δ) : MeanLaw (coins ι) b.W (b.after δ) := by
  refine ⟨fun ω _ i => in_values _ (b.source δ ω i), ?_⟩
  intro f
  let g := fun i => f (b.W i)
  simp only [avg_rows, Law.div_right]
  refine congrArg (· / (Fintype.card ι:ℝ)) ?_
  rw [← sum_fibers b.Z (fun i => f (b.W i))]
  conv_lhs =>
    arg 2
    ext ω
    rw [← sum_fibers b.Z (fun i => f (b.after δ ω i))]
  rw [Law.sum_avg]
  exact sum_congr rfl (fun z _ => h.bucket_mean z g)


theorem Fires.bucket_cost (h : b.Fires δ) (z : α) :
    (coins ι).avg (fun ω => ∑ i ∈ fiber b.Z z, (changeCost (b.W i) (b.after δ ω i):ℝ)) ≤
      2 * b.d * (if b.rare δ z then ((b.part z).card:ℝ) else 0) := by
  let c := fun i j => (changeCost (b.W i) (b.W j) : ℝ)
  by_cases hr : b.rare δ z
  · have hs (ω : Sample) :
        ∑ i ∈ fiber b.Z z, (changeCost (b.W i) (b.after δ ω i):ℝ) =
        ∑ i ∈ b.pool z, c i (mix (b.pool z) (b.part z) ω i) := by
      rw [← sum_sdiff (b.pool_sub z)]
      have hz : ∑ i ∈ fiber b.Z z \ b.pool z, (changeCost (b.W i) (b.after δ ω i):ℝ) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [after,source_outside (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2, cost_self, Nat.cast_zero]
      rw [hz, zero_add]
      exact sum_congr rfl (fun i hi => by rw [after, source_inside hr hi])
    have hd : ∀ i ∈ b.pool z, ∀ j ∈ b.pool z, c i j ≤ b.d := by
      intro i hi j hj
      unfold c
      exact_mod_cast (cost_le (w:=b.W i) (v:=b.W j) (d:=b.d)
        ((b.mem_pool.mp hi).1.trans (b.mem_pool.mp hj).1.symm))
    simp only [hs, ite_eq_left hr]
    apply (mix_cost (b.part_sub z) hr.1 (hr.2.trans_lt h.lt) c (by simp [c]) hd).trans
    change 2 * _ * (1 - b.rate z) * _ ≤ _
    have he := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * (b.part z).card)
      hr.1.le) (by positivity : (0:ℝ) ≤ b.d)
    linarith
  · rw [ite_eq_right hr, mul_zero]
    apply Law.le_of_le
    intro ω _
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    simp [after,source,mem_fiber.mp hi,hr]

theorem Fires.cost (h : b.Fires δ) :
    (coins ι).avg (fun ω => meanCost b.W (b.after δ ω)) ≤ 2 * b.d * b.p * b.beta δ := by
  have hs := sum_le_sum (s:=values b.Z) (fun z _ => h.bucket_cost z)
  rw [← Law.sum_avg, ← mul_sum, b.sum_parts] at hs
  simp only [sum_fibers] at hs
  simp only [meanCost, avg_rows, Law.div_right]
  have hdiv := div_le_div_of_nonneg_right hs (pop_pos ι).le
  refine hdiv.trans_eq ?_
  rw [mul_assoc (2 * (b.d:ℝ)), b.p_beta]
  ring

theorem Fires.joint (h : b.Fires δ) {s : ℕ} (hs : t - b.d/2 ≤ s) :
    b.p * b.beta δ ≤ jointMass (coins ι)
      (fun ω => prefixes (b.after δ ω) s) (fun u => u.take (t-b.d/2) = b.y)
      (fun ω => ω.1 ≤ δ) := by
  rw [← b.marked_mass, ← h.mean.event (b.marked δ)]
  apply Law.mono
  intro ω _
  split
  · apply Law.prob_mono
    intro i _ hi
    change (pref s (b.after δ ω i)).take (t-b.d/2) = b.y
    rw [pref_nested hs]
    exact hi.1
  · rename_i ho
    apply Law.le_of_le
    intro i _
    have hn : ¬ b.marked δ (b.after δ ω i) := fun hi => ho (h.only_on ω i hi)
    simp [hn]

theorem Fires.prefix_gain (h : b.Fires δ) (hgrid : δ ∈ grid (Fintype.card ι))
    {s : ℕ} (hs : t - b.d/2 ≤ s) :
    b.p * binaryKL (b.beta δ) δ ≤ entropy (prefixes b.W s) -
      (coins ι).avg (fun ω => entropy (prefixes (b.after δ ω) s)) := by
  have hm : MeanLaw (coins ι) (prefixes b.W s) (fun ω => prefixes (b.after δ ω) s) :=
    h.mean.map (pref s)
  let E := fun u : List α => u.take (t-b.d/2) = b.y
  have he : eventMass (prefixes b.W s) E = b.p := by
    simp only [eventMass, E, prefixes, pref_nested hs]
    exact (freq_prob b.Y b.y).symm
  rw [← he]
  refine hm.binary E (fun ω => ω.1 ≤ δ) h.pos h.lt
    (by linarith [h.trigger,h.pos]) (b.beta_le δ) (coins_cdf hgrid) ?_
  rw [he]
  exact h.joint hs

end GroupSteiner.Block

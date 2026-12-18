import GroupSteiner.RecursiveSearch.Prefix

/-! At a miss the inclusive clock is bounded even in the middle of
an answer. The clock is copied only between equal counters. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {E G V ι : Type*} {P : Params} {h U x t : ℕ} {w : Plan E}
    {D : DAG V E} {F : E → Family G} [DecidableEq G] {active : Finset G}
    {s : Track E G} {I : Finset G}

def Hit (P : Params) (x U : ℕ) (I : Finset G) := (x+1)*U ≤ P.Q * I.card

omit [DecidableEq G] in
theorem logged_time (P : Params) (hu : 0 < U) (l : Log E G) :
    P.Q * P.L * gains l ≤ counter P U l * U := by
  induction l with
  | nil => simp [counter,gains]
  | cons a l ih =>
    have hb : P.Q*P.L*a.gain ≤ answerTicks P U a.gain * U := (duration_bounds _ hu).1
    simp only [counter,gains,List.map_cons,List.sum_cons] at ih ⊢
    rw [mul_add,add_mul]
    exact Nat.add_le_add hb ih

variable [Fintype E]

theorem Travel.miss (bd : D.Bounds P h) (ht : Travel D F P U active s I)
    (hm : ¬ Hit P x U I) :
    counter P U s.book * U ≤ P.L * (x+1) * U + P.r * U := by
  obtain ⟨n,hp,hb⟩ := ht.pre
  have hr := hp.short bd ht.suffix
  have hx : P.Q*I.card ≤ (x+1)*U := (lt_of_not_ge hm).le
  linarith only [hb,Nat.mul_le_mul_right U hr,Nat.mul_le_mul_left P.L hx]

theorem Travel.logged_bound (bd : D.Bounds P h) (ht : Travel D F P U active s I)
    (hu : 0 < U) (hm : ¬ Hit P x U I) : P.Q * gains s.book ≤ (x+2)*U := by
  apply Nat.le_of_mul_le_mul_left _ P.L_pos
  linarith only [logged_time P hu s.book, ht.miss bd hm, Nat.mul_le_mul_right U P.r_le_L]

theorem Travel.clock_bound (bd : D.Bounds P h) (ht : Travel D F P U active s I)
    (hu : 0 < U) (hx : x ≤ P.L) (hm : ¬ Hit P x U I) :
    counter P U s.book ≤ 2*P.Q + P.r := by
  have hb : P.L * (x+1) ≤ 2 * P.Q := by
    rw [Params.Q]
    nlinarith [P.L_pos]
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [add_mul]
  exact (ht.miss bd hm).trans (Nat.add_le_add_right (Nat.mul_le_mul_right U hb) _)

omit [DecidableEq G] [Fintype E] in
theorem Track.Scheduled.finish (H : s.Scheduled P U w P.T) (v : Valid P D w)
    (hc : counter P U s.book ≤ 2*P.Q + P.r) :
    s.todo = [] ∧ s.debt = 0 ∧ slots s.book = w := by
  have he : waits w = waits (slots s.book) + waits s.todo := by
    rw [← H.split]; simp [waits]
  have ht := v.total
  have hw := P.two_r_le_Q
  have hn : P.T = 4 * P.Q := rfl
  have hs : s.todo = [] := by
    cases e : s.todo with
    | nil => rfl
    | cons z l =>
      have ha := H.age_ok _ _ e
      have hf := H.time (.inl (by simp [e]))
      have hq : waits s.todo = z.2 + waits l := by rw [e]; rfl
      omega
  have hd : s.debt = 0 := by
    by_contra hz
    have hf := H.time (.inr hz)
    have ha := H.idle hs
    omega
  exact ⟨hs,hd,by simpa [hs] using H.split⟩

omit [DecidableEq G] [Fintype E] in
theorem Track.Scheduled.wait_le (H : s.Scheduled P U w t) (v : Valid P D w) :
    (s.mark P U).left ≤ P.T := by
  have he : waits w = waits (slots s.book) + waits s.todo := by
    rw [← H.split]; simp [waits]
  have ht := v.total
  have hw := P.two_r_le_Q
  have hn : P.T = 4 * P.Q := rfl
  change s.todo.head?.elim 0 Prod.snd - s.age ≤ P.T
  cases e : s.todo with
  | nil => simp
  | cons z l =>
    have hq : waits s.todo = z.2 + waits l := by rw [e]; rfl
    change z.2 - s.age ≤ P.T
    omega

theorem mark_bound [Fintype ι] (bd : D.Bounds P h) (Z : ι → Mark E)
    (hz : ∀ i, (Z i).left ≤ P.T ∧ (Z i).debt ≤ P.T ∧ (Z i).clock ≤ P.T) :
    (values Z).card ≤ P.letters h := by
  let A := range (P.T+1)
  let s := (univ : Finset (Option E)) ×ˢ (A ×ˢ (A ×ˢ A))
  let f : Option E × ℕ × ℕ × ℕ → Mark E :=
    fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩
  have hs : values Z ⊆ s.image f := by
    intro z he
    obtain ⟨i,rfl⟩ := mem_values.mp he
    exact mem_image.mpr ⟨((Z i).edge,(Z i).left,(Z i).debt,(Z i).clock),
      by simpa [s,A,Nat.lt_succ_iff] using hz i,rfl⟩
  apply ((card_le_card hs).trans card_image_le).trans
  have he := bd.arcs
  simp only [s,A,card_product,card_univ,Fintype.card_option,card_range,Params.letters]
  rw [← pow_two,← pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

end GroupSteiner.Search

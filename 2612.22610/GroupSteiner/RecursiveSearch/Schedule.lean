import GroupSteiner.RecursiveSearch.Records

/-! One row of the round, without its replaceable prefix. An answer is
credited at once, including its full rounded duration. The countdown
records how many of those ticks are still unpaid. Thus the next tail
(or the sink) is already the endpoint, even during an answer. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {E G V : Type*} {P : Params} {h U x t : ℕ} {w : Plan E}

structure Track (E G : Type*) where
  todo : Plan E
  age : ℕ
  debt : ℕ
  book : Log E G

/-- Labels record precisely the data needed for a legal prefix copy.
The end of a wait is recognizable without the full guessed weight. -/
structure Mark (E : Type*) where
  edge : Option E
  left : ℕ
  debt : ℕ
  clock : ℕ

def Mark.ask (z : Mark E) : Option E :=
  if z.debt = 0 ∧ z.left = 1 then z.edge else none

def Mark.loc (z : Mark E) (D : DAG V E) := z.edge.elim D.sink D.tail

namespace Track

variable (s : Track E G)

def init (w : Plan E) : Track E G := ⟨w,0,0,[]⟩

def mark (P : Params) (U : ℕ) : Mark E :=
  ⟨s.todo.head?.map Prod.fst,
   s.todo.head?.elim 0 Prod.snd - s.age, s.debt, counter P U s.book⟩

def step (P : Params) (U : ℕ) (I : Finset G) (d g : ℕ) : Track E G :=
  if s.debt = 0 then
    match s.todo with
    | [] => s
    | z :: rest =>
      if s.age + 1 = z.2 then
        ⟨rest,0,answerTicks P U g,s.book ++ [⟨z,I,d,g⟩]⟩
      else {s with age := s.age+1}
  else {s with debt := s.debt-1}

/-- A partial wait reserves a code length for each elapsed tick. -/
def reserve (d : ℕ) := fee s.book + s.age * d

structure Scheduled (P : Params) (U : ℕ) (w : Plan E) (t : ℕ) (s : Track E G) : Prop where
  split : slots s.book ++ s.todo = w
  age_ok : ∀ z l, s.todo = z::l → s.age < z.2
  idle : s.todo = [] → s.age = 0
  busy : s.debt ≠ 0 → s.age = 0
  time : s.todo ≠ [] ∨ s.debt ≠ 0 →
    t + s.debt = waits (slots s.book) + s.age + counter P U s.book

variable {s} {D : DAG V E}

theorem start (P : Params) (U : ℕ) (pos : ∀ z ∈ w, 0 < z.2) :
    Scheduled P U w 0 (init w : Track E G) := by
  refine ⟨rfl,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro z l hz
  exact pos z (by change w = _ at hz; simp [hz])

theorem Scheduled.next (H : Scheduled P U w t s) (pos : ∀ z ∈ w, 0 < z.2)
    (I : Finset G) (d g : ℕ) :
    Scheduled P U w (t+1) (s.step P U I d g) := by
  have e := H.split
  by_cases hb : s.debt = 0
  · cases he : s.todo with
    | nil =>
      rw [step,ite_eq_left hb,he]
      exact ⟨e,H.age_ok,H.idle,H.busy,fun h => (h.elim (· he) (· hb)).elim⟩
    | cons z l =>
      have ht := H.time (.inl (by simp [he]))
      have ha := H.age_ok z l he
      rw [he] at e
      by_cases hf : s.age+1 = z.2
      · rw [step,ite_eq_left hb,he]
        simp only [ite_eq_left hf]
        refine ⟨?_,?_,fun _ => rfl,fun _ => rfl,?_⟩
        · simpa [slots] using e
        · intro a v h
          apply pos a
          change l = _ at h
          rw [← e,h]
          simp
        · intro _
          simp only [waits,slots,counter,List.map_append,List.map_cons,List.map_nil,
            List.sum_append,List.sum_cons,List.sum_nil,add_zero] at ht ⊢
          omega
      · rw [step,ite_eq_left hb,he]
        simp only [ite_eq_right hf]
        refine ⟨e,?_,fun h => (by simp at h),fun h => (h hb).elim,?_⟩
        · intro a v h
          change z::l = _ at h
          rw [List.cons.injEq] at h
          change s.age+1 < a.2
          rw [← h.1]
          omega
        · intro _
          change t+1+s.debt = waits (slots s.book) + (s.age+1) + counter P U s.book
          omega
  · have ht := H.time (.inr hb)
    rw [step,ite_eq_right hb]
    refine ⟨e,H.age_ok,H.idle,fun _ => H.busy hb,?_⟩
    intro _
    change t+1+(s.debt-1) = waits (slots s.book) + s.age + counter P U s.book
    omega

/-- Two possible results of a tick. In the second case the next
requested edge is removed, and its exact answer is logged. -/
theorem Scheduled.effect (H : Scheduled P U w t s) (I : Finset G) (d g : ℕ) :
    let z := s.mark P U
    let u := s.step P U I d g
    (z.ask = none ∧ u.book = s.book ∧ u.todo = s.todo ∧ u.debt = s.debt - 1) ∨
    ∃ e l, z.ask = some e ∧ s.todo = (e,s.age+1)::l ∧ u.todo = l ∧
      u.book = s.book ++ [⟨(e,s.age+1),I,d,g⟩] ∧
      u.debt = answerTicks P U g ∧ s.debt = 0 := by
  by_cases hb : s.debt = 0
  · cases he : s.todo with
    | nil => left; simp [Mark.ask,mark,step,hb,he]
    | cons z l =>
      obtain ⟨e,m⟩ := z
      have ha : s.age < m := H.age_ok _ _ he
      by_cases hf : s.age+1 = m
      · right
        subst m
        exact ⟨e,l,by simp [Mark.ask,mark,hb,he],rfl,by simp [step,hb,he],
          by simp [step,hb,he],by simp [step,hb,he],hb⟩
      · left
        have hne : m - s.age ≠ 1 := by omega
        simp [Mark.ask,mark,step,hb,he,hf,hne]
  · left
    simp [Mark.ask,mark,step,hb]

theorem Scheduled.reserve_step (H : Scheduled P U w t s) (I : Finset G) (d g old : ℕ)
    (hd : 0 < s.age → d ≤ old) :
    (s.step P U I d g).reserve d ≤ s.reserve old + d := by
  have hp : s.age * d ≤ s.age * old := by
    by_cases ha : 0 < s.age
    · exact Nat.mul_le_mul_left _ (hd ha)
    · simp [Nat.eq_zero_of_not_pos ha]
  unfold reserve
  by_cases hb : s.debt = 0
  · cases he : s.todo with
    | nil => simp [step,hb,he,H.idle he]
    | cons z l =>
      by_cases hf : s.age+1 = z.2
      · rw [step,ite_eq_left hb,he]
        simp only [ite_eq_left hf,fee,List.map_append,List.map_cons,List.map_nil,List.sum_append,
          List.sum_cons,List.sum_nil,add_zero,zero_mul]
        rw [← hf,add_mul,one_mul]
        omega
      · simp [step,hb,he,hf,add_mul]
        omega
  · simp [step,hb]
    omega

theorem Scheduled.again (H : Scheduled P U w t s) (I : Finset G) (d g : ℕ)
    (ha : 0 < (s.step P U I d g).age) :
    (s.mark P U).debt = 0 ∧ 1 < (s.mark P U).left := by
  by_cases hb : s.debt = 0
  · cases he : s.todo with
    | nil => simp [step,hb,he,H.idle he] at ha
    | cons z l =>
      have hz := H.age_ok z l he
      have hf : s.age+1 ≠ z.2 := by
        intro eq
        simp [step,hb,he,eq] at ha
      simp [mark,hb,he]
      omega
  · simp [step,hb,H.busy hb] at ha

theorem next_mark (s : Track E G) (I : Finset G) (d g : ℕ)
    (hb : (s.mark P U).debt = 0) (ha : 1 < (s.mark P U).left) :
    (s.step P U I d g).mark P U =
      {s.mark P U with left := (s.mark P U).left-1} := by
  change s.debt = 0 at hb
  cases he : s.todo with
  | nil => simp [mark,he] at ha
  | cons z l =>
    change 1 < s.todo.head?.elim 0 Prod.snd - s.age at ha
    rw [he] at ha
    change 1 < z.2 - s.age at ha
    have hf : s.age+1 ≠ z.2 := by omega
    simp [step,mark,hb,he,hf,Nat.sub_sub]

theorem Scheduled.length_le (H : Scheduled P U w t s) : s.book.length ≤ w.length := by
  have he := congrArg List.length H.split
  simp only [List.length_append,slots,List.length_map] at he
  omega

theorem Scheduled.debt_next (H : Scheduled P U w t s)
    (hb : s.debt ≤ counter P U s.book) (I : Finset G) (d g : ℕ) :
    (s.step P U I d g).debt ≤ counter P U (s.step P U I d g).book := by
  rcases H.effect I d g with ⟨_,he,_,hd⟩|⟨e,l,_,_,_,he,hd,_⟩
  · rw [hd,he]
    omega
  · rw [hd,he]
    simp [counter]

end Track
end GroupSteiner.Search

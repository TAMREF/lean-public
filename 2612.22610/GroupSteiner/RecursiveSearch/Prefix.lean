import GroupSteiner.RecursiveSearch.Schedule

/-! Legal copies, logged requests, and exact time and reward inequalities. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {E G V : Type*} {P : Params} {h U x t : ℕ} {w : Plan E}
    {D : DAG V E} {F : E → Family G} [DecidableEq G] {active : Finset G}
    {s : Track E G} {I : Finset G}

def endpoint (D : DAG V E) (l : Plan E) : V :=
  (l.head?.map Prod.fst).elim D.sink D.tail

theorem endpoint_eq {v : V} (hp : D.Path v (w.map Prod.fst) D.sink) :
    endpoint D w = v := by
  cases w with
  | nil => exact hp.nil_eq.symm
  | cons z l => exact hp.head_eq.symm

/-- The copied part is a realizable prefix, including an answer still
being paid for. The suffix belongs to the original record. -/
structure Travel (D : DAG V E) (F : E → Family G) (P : Params) (U : ℕ)
    (active : Finset G) (s : Track E G) (I : Finset G) : Prop where
  suffix : D.Path (endpoint D s.todo) (s.todo.map Prod.fst) D.sink
  sub : I ⊆ active
  pre : ∃ n, Prefix D F (endpoint D s.todo) I n ∧
    counter P U s.book * U ≤ P.Q * P.L * I.card + n * U

theorem Travel.start (F : E → Family G) (U : ℕ) (active : Finset G)
    (h : Valid P D w) : Travel D F P U active (Track.init w) ∅ := by
  have he := endpoint_eq h.path
  refine ⟨by simpa [Track.init,he] using h.path,empty_subset _,0,?_,?_⟩
  · simpa [Track.init,he] using Prefix.start D F
  · simp [counter,Track.init]

theorem Travel.solution (H : Travel D F P U active s I) : Solution D F I := by
  obtain ⟨n,hp,_⟩ := H.pre
  exact hp.complete H.suffix

theorem Travel.copy {u : Track E G} {J : Finset G} (H : Travel D F P U active s I)
    (K : Travel D F P U active u J) (he : u.mark P U = s.mark P U) :
    Travel D F P U active s J := by
  have hl : endpoint D u.todo = endpoint D s.todo := congrArg (fun z => z.loc D) he
  have hc : counter P U u.book = counter P U s.book := congrArg Mark.clock he
  exact ⟨H.suffix,K.sub,by rw [← hl, ← hc]; exact K.pre⟩

def send (active I : Finset G) (d : ℕ) (e : E) : Request E G := ⟨e,d,active \ I⟩

def ask (active I : Finset G) (d : ℕ) (z : Mark E) : Option (Request E G) :=
  z.ask.map (send active I d)

def answer (O : Oracle P x h F) (q : Option (Request E G)) :=
  q.elim ∅ O.reply

def dueTicks (P : Params) (U : ℕ) (z : Mark E) (g : ℕ) : ℕ :=
  z.ask.elim 0 (fun _ => answerTicks P U g)

variable (O : Oracle P x h F) (d : ℕ)

theorem Travel.next (H : Travel D F P U active s I) (ht : s.Scheduled P U w t)
    (hu : 0 < U) :
    let a := answer O (ask active I d (s.mark P U))
    Travel D F P U active (s.step P U I d a.card) (I ∪ a) := by
  let a := answer O (ask active I d (s.mark P U))
  change Travel D F P U active (s.step P U I d a.card) (I ∪ a)
  rcases ht.effect I d a.card with ⟨hz,he,hl,_⟩|⟨e,l,hz,hf,hl,he,_,_⟩
  · have ha : a = ∅ := by simp [a,answer,ask,hz]
    rw [show I ∪ a = I by rw [ha,union_empty]]
    exact ⟨by rw [hl]; exact H.suffix,H.sub,by rw [hl,he]; exact H.pre⟩
  · have ha : a = O.reply (send active I d e) := by simp [a,answer,ask,hz]
    have has : a ⊆ active \ I := ha.symm ▸ O.active (send active I d e)
    have hd : Disjoint I a :=
      disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (has hj)).2 hi)
    have hp := H.suffix
    rw [hf] at hp
    have hr := hp.rest
    have hloc := endpoint_eq (w:=l) hr
    refine ⟨by rw [hl,hloc]; exact hr,union_subset H.sub (has.trans sdiff_subset),?_⟩
    obtain ⟨n,hn,hb⟩ := H.pre
    rw [hf] at hn
    change Prefix D F (D.tail e) I n at hn
    refine ⟨n+1,?_,?_⟩
    · rw [hl,hloc,ha]
      exact hn.extend (O.feasible (send active I d e))
    · rw [he,card_union_of_disjoint hd]
      have hround : answerTicks P U a.card * U ≤ P.Q * P.L * a.card + U :=
        (duration_bounds _ hu).2
      simp only [counter,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_cons,List.sum_nil,add_zero] at hb ⊢
      linarith only [hb,hround]

theorem Track.Scheduled.log_step (H : s.Scheduled P U w t)
    (hl : Logged O active s.book) :
    let a := answer O (ask active I d (s.mark P U))
    Logged O active (s.step P U I d a.card).book := by
  let a := answer O (ask active I d (s.mark P U))
  change Logged O active (s.step P U I d a.card).book
  rcases H.effect I d a.card with ⟨_,he,_⟩|⟨e,l,hz,_,_,he,_,_⟩
  · rw [he]; exact hl
  rw [he]
  intro b hb
  rcases List.mem_append.mp hb with hb|hb
  · exact hl _ hb
  obtain rfl := List.mem_singleton.mp hb
  simp [a,answer,ask,hz,Bill.request,send]

theorem Track.Scheduled.charge_step (H : s.Scheduled P U w t) :
    let a := answer O (ask active I d (s.mark P U))
    let u := s.step P U I d a.card
    (blocked u.book = blocked s.book ∨
      (blocked u.book = blocked s.book ∪ I ∧ s.debt - 1 = 0)) ∧
    u.debt = s.debt - 1 + dueTicks P U (s.mark P U) a.card ∧
    u.book.length = s.book.length + (if (s.mark P U).ask.isSome then 1 else 0) := by
  dsimp only
  rcases H.effect I d (answer O (ask active I d (s.mark P U))).card with
    ⟨hz,he,_,hd⟩|⟨e,l,hz,_,_,he,hd,hb⟩
  · simp [he,hd,hz,dueTicks]
  · simp [he,hd,hz,hb,dueTicks]

theorem pay_answer (hu : 0 < U) : P.Q * P.L * (answer O (ask active I d (s.mark P U))).card ≤
    U * dueTicks P U (s.mark P U) (answer O (ask active I d (s.mark P U))).card := by
  cases he : (s.mark P U).ask with
  | none => simp [he,dueTicks,answer,ask]
  | some e =>
    simp only [dueTicks,he,Option.elim_some]
    rw [Nat.mul_comm U]
    exact (duration_bounds _ hu).1
end GroupSteiner.Search

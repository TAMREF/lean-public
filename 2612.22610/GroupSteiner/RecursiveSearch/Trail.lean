import GroupSteiner.RecursiveSearch

/-! Explicit predecessor lists. A left entry traverses an arc with the
default solution. A right entry points into the query transcript. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

abbrev Instruction (E G : Type) := E ⊕ Request E G
abbrev Trail (E G : Type) := List (Instruction E G)

variable {V E G : Type} [DecidableEq G] {P : Params} {x h : ℕ}
    {F : E → Family G} {D : DAG V E} {O : Oracle P x h F}
    {R S : Finset (Request E G)} {u v w : V} {l k : Trail E G} {a b : Finset G}

def edgeOf : Instruction E G → E := Sum.elim id Request.edge
def answerOf (O : Oracle P x h F) : Instruction E G → Finset G := Sum.elim (fun _ => ∅) O.reply
def reports (O : Oracle P x h F) : Trail E G → Finset G
  | [] => ∅
  | p::t => answerOf O p ∪ reports O t

structure Follows (D : DAG V E) (O : Oracle P x h F) (R : Finset (Request E G))
    (u v : V) (a : Finset G) (l : Trail E G) : Prop where
  path : D.Path u (l.map edgeOf) v
  listed : ∀ r, Sum.inr r ∈ l → r ∈ R
  group : reports O l = a

theorem reports_append (O : Oracle P x h F) (l k : Trail E G) :
    reports O (l ++ k) = reports O l ∪ reports O k := by
  induction l with
  | nil => simp [reports]
  | cons p l ih => simp only [List.cons_append,reports,ih,union_assoc]

theorem Follows.weaken (hl : Follows D O R u v a l) (hs : R ⊆ S) :
    Follows D O S u v a l := ⟨hl.path,fun r hr => hs (hl.listed r hr),hl.group⟩

theorem Follows.join (hl : Follows D O R u v a l) (hk : Follows D O R v w b k) :
    Follows D O R u w (a ∪ b) (l ++ k) := by
  refine ⟨by rw [List.map_append]; exact hl.path.append hk.path,?_,?_⟩
  · exact fun r hr => (List.mem_append.mp hr).elim (hl.listed r) (hk.listed r)
  · rw [reports_append,hl.group,hk.group]

theorem Follows.nil : Follows D O R u u ∅ [] := ⟨.nil _,by simp,rfl⟩

theorem Follows.use {r : Request E G} (hr : r ∈ R) :
    Follows D O R (D.tail r.edge) (D.head r.edge) (O.reply r) [.inr r] :=
  ⟨.cons r.edge (.nil _),by simpa using hr,by simp [reports,answerOf]⟩

theorem Follows.idle {p : List E} (hp : D.Path u p v) :
    Follows D O R u v ∅ (p.map Sum.inl) := by
  induction hp with
  | nil => exact .nil
  | cons e hp ih =>
    refine ⟨.cons e ih.path,?_,?_⟩
    · simp
    · rw [List.map_cons,reports,ih.group]
      exact union_empty _

theorem Follows.complete (hl : Follows D O R u v a l) {p : List E} (hp : D.Path v p w) :
    Follows D O R u w a (l ++ p.map Sum.inl) := by
  simpa using hl.join (Follows.idle hp)

theorem Follows.length [Fintype E] (bd : D.Bounds P h)
    (hl : Follows D O R D.source D.sink a l) : l.length ≤ P.r := by
  simpa using bd.short hl.path

def Recorded (D : DAG V E) (O : Oracle P x h F) (out : Output E G) (l : Trail E G) :=
  out.groups.Nonempty → Follows D O out.calls D.source D.sink out.groups l

end GroupSteiner.Search

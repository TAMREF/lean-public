import GroupSteiner.RecursiveSearch.Parameters

/-! A directed acyclic multigraph. Edges have their own type, so in particular
a direct edge and a refinement with the same ends are distinct. A report is
a set of groups. Its semantics includes the freedom to report any subset. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {G V E : Type*}

structure Family (G : Type*) where
  can : Finset G → Prop
  empty : can ∅
  down : ∀ {A B}, can A → B ⊆ A → can B

def terminal (s : Finset G) : Family G where
  can a := a ⊆ s
  empty := empty_subset _
  down h h' := h'.trans h

structure DAG (V E : Type*) where
  source : V
  sink : V
  distinct : source ≠ sink
  tail : E → V
  head : E → V
  rank : V → ℕ
  up : ∀ e, rank (tail e) < rank (head e)

namespace DAG
variable (D : DAG V E)

inductive Path : V → List E → V → Prop
  | nil (v : V) : Path v [] v
  | cons (e : E) {l : List E} {v : V} (p : Path (D.head e) l v) :
      Path (D.tail e) (e :: l) v

variable {D} {u v z : V} {l r : List E}

theorem Path.append (h : D.Path u l v) (k : D.Path v r z) : D.Path u (l ++ r) z := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Path.snoc (h : D.Path u l v) (e : E) (he : v = D.tail e) :
    D.Path u (l ++ [e]) (D.head e) := by
  subst v
  exact h.append (.cons e (.nil _))

theorem Path.rank_le (h : D.Path u l v) : D.rank u ≤ D.rank v := by
  induction h with
  | nil => exact le_rfl
  | cons e _ ih => exact (D.up e).le.trans ih

theorem Path.head_eq {e : E} (h : D.Path u (e::l) v) : u = D.tail e := by cases h; rfl

theorem Path.rest {e : E} (h : D.Path u (e::l) v) : D.Path (D.head e) l v := by
  cases h with | cons _ p => exact p

theorem Path.nil_eq (h : D.Path u [] v) : u = v := by cases h; rfl

theorem Path.mem_rank (h : D.Path u l v) {e : E} (he : e ∈ l) :
    D.rank u ≤ D.rank (D.tail e) ∧ D.rank (D.head e) ≤ D.rank v := by
  induction h with
  | nil => simp at he
  | cons a h ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨le_rfl,h.rank_le⟩
    · exact ⟨(D.up a).le.trans (ih he).1,(ih he).2⟩

theorem Path.nodup (h : D.Path u l v) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons e h ih =>
    exact List.nodup_cons.mpr ⟨fun he => (D.up e).not_ge (h.mem_rank he).1,ih⟩

def reach (D : DAG V E) (v : V) := ∃ l, D.Path D.source l v

structure Bounds [Fintype E] (P : Params) (h : ℕ) (D : DAG V E) : Prop where
  lower : P.p ≤ h
  arcs : Fintype.card E ≤ 2^(32*h)
  path : ∃ l, D.Path D.source l D.sink
  short : ∀ {l}, D.Path D.source l D.sink → l.length ≤ P.r

end DAG

variable [DecidableEq G]

/-- Choosing one report on each edge of the specified list. -/
inductive Covers (F : E → Family G) : List E → Finset G → Prop
  | nil : Covers F [] ∅
  | cons {e : E} {l : List E} {s a : Finset G} (h : (F e).can s) (rest : Covers F l a) :
      Covers F (e::l) (s ∪ a)

variable {F : E → Family G} {D : DAG V E} {l r : List E} {s a : Finset G}

theorem Covers.blank (F : E → Family G) (l : List E) : Covers F l ∅ := by
  induction l with
  | nil => exact .nil
  | cons e l ih => simpa using Covers.cons (F e).empty ih

theorem Covers.append (h : Covers F l s) (k : Covers F r a) :
    Covers F (l ++ r) (s ∪ a) := by
  induction h with
  | nil => simpa
  | cons he _ ih => simpa only [List.cons_append,union_assoc] using Covers.cons he ih

theorem Covers.snoc (h : Covers F l s) {e : E} (k : (F e).can a) :
    Covers F (l ++ [e]) (s ∪ a) := by
  apply h.append
  simpa using (Covers.cons k (Covers.nil (F:=F)))

theorem Covers.down (h : Covers F l s) (ha : a ⊆ s) : Covers F l a := by
  induction h generalizing a with
  | nil =>
    have he := subset_empty.mp ha
    rw [he]
    exact .nil
  | @cons e l u v hu hv ih =>
    have hv' : a \ u ⊆ v := by
      intro i hi
      exact (mem_union.mp (ha (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
    have hc := Covers.cons ((F e).down hu (inter_subset_right (s₁:=a))) (ih hv')
    rw [show a ∩ u ∪ a \ u = a by ext i; simp only [mem_union,mem_inter,mem_sdiff]; tauto] at hc
    exact hc

theorem Covers.split {e : E} (h : Covers F (e::l) s) :
    ∃ u v, (F e).can u ∧ Covers F l v ∧ s = u ∪ v ∧ Disjoint u v := by
  cases h with
  | @cons _ _ u v hu hv =>
    refine ⟨u,v \ u,hu,hv.down sdiff_subset,?_,?_⟩
    · ext i
      simp only [mem_union,mem_sdiff]
      tauto
    · exact disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)

/-- A feasible prefix, with the number of edges of its realizing path. -/
def Prefix (D : DAG V E) (F : E → Family G) (v : V) (s : Finset G) (n : ℕ) : Prop :=
  ∃ l, D.Path D.source l v ∧ Covers F l s ∧ l.length = n

def Solution (D : DAG V E) (F : E → Family G) (s : Finset G) :=
  ∃ l, D.Path D.source l D.sink ∧ Covers F l s

theorem Prefix.start (D : DAG V E) (F : E → Family G) : Prefix D F D.source ∅ 0 :=
  ⟨[],.nil _,.nil,rfl⟩

theorem Prefix.extend {e : E} {n : ℕ} (h : Prefix D F (D.tail e) s n)
    (ha : (F e).can a) : Prefix D F (D.head e) (s ∪ a) (n+1) := by
  obtain ⟨l,hp,hc,rfl⟩ := h
  exact ⟨_,hp.snoc e rfl,hc.snoc ha, by simp⟩

theorem Prefix.complete {v : V} {n : ℕ} (h : Prefix D F v s n)
    (hp : D.Path v l D.sink) : Solution D F s := by
  obtain ⟨_,hpre,hc,_⟩ := h
  exact ⟨_,hpre.append hp, by simpa using hc.append (Covers.blank F l)⟩

theorem Prefix.short [Fintype E] {P : Params} {h n : ℕ} {v : V}
    (bound : D.Bounds P h) (pre : Prefix D F v s n) (hp : D.Path v l D.sink) : n ≤ P.r := by
  obtain ⟨_,hpre,_,rfl⟩ := pre
  have hh := bound.short (hpre.append hp)
  rw [List.length_append] at hh
  omega

theorem Solution.down (h : Solution D F s) (ha : a ⊆ s) : Solution D F a := by
  obtain ⟨l,hp,hc⟩ := h
  exact ⟨l,hp,hc.down ha⟩

def nodeFamily (D : DAG V E) (F : E → Family G) (hp : ∃ l, D.Path D.source l D.sink) :
    Family G where
  can := Solution D F
  empty := hp.elim (fun l hl => ⟨l,hl,Covers.blank _ _⟩)
  down h ha := h.down ha

/-- A request carries only the edge, code length and missing active groups. -/
structure Request (E G : Type*) where
  edge : E
  len : ℕ
  active : Finset G

/-- The induction contract. Comparing against every feasible report avoids
choosing or computing an optimal solution during the search. -/
structure Oracle (P : Params) (x h : ℕ) (F : E → Family G) where
  reply : Request E G → Finset G
  feasible : ∀ r, (F r.edge).can (reply r)
  active : ∀ r, reply r ⊆ r.active
  reward : ∀ r (s : Finset G), (F r.edge).can s → s ⊆ r.active →
    childParam x h r.len * s.card ≤ P.Q * (reply r).card

end GroupSteiner.Search

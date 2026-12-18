import GroupSteiner.RecursiveSearch.DAG

/-! A single best prefix at each vertex, evaluated in rank order.
Only the edge payload is consulted, and only for the groups missing at its tail. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {V E G : Type*} [DecidableEq G] [Fintype E] {P : Params} {h x : ℕ}
    {F : E → Family G}

def bestSet (s : Finset (Finset G)) : Finset G :=
  (exists_max_image (insert ∅ s) Finset.card (insert_nonempty _ _)).choose

theorem bestSet_mem (s : Finset (Finset G)) : bestSet s = ∅ ∨ bestSet s ∈ s :=
  mem_insert.mp (exists_max_image (insert ∅ s) Finset.card (insert_nonempty _ _)).choose_spec.1

theorem le_bestSet {s : Finset (Finset G)} {a : Finset G} (ha : a ∈ s) :
    a.card ≤ (bestSet s).card :=
  (exists_max_image (insert ∅ s) Finset.card (insert_nonempty _ _)).choose_spec.2
    a (mem_insert_of_mem ha)

namespace DP

variable (D : DAG V E) (O : Oracle P x h F) (active : Finset G)

def incoming (v : V) := univ.filter (fun e => D.head e = v ∧ D.reach (D.tail e))

theorem rank_lt {v : V} {e : E} (he : e ∈ incoming D v) :
    D.rank (D.tail e) < D.rank v := (mem_filter.mp he).2.1 ▸ D.up e

def query (e : E) (s : Finset G) : Request E G := ⟨e,0,active \ s⟩

def advance (e : E) (s : Finset G) : Finset G :=
  s ∪ O.reply (query active e s)

def table (v : V) : Finset G :=
  bestSet ((incoming D v).attach.image
    (fun e => advance O active e.val (table (D.tail e.val))))
termination_by D.rank v
decreasing_by exact rank_lt D e.property

theorem table_eq (v : V) : table D O active v =
    bestSet ((incoming D v).image (fun e => advance O active e (table D O active (D.tail e)))) := by
  rw [table]
  apply congrArg bestSet
  ext s
  simp

theorem feasible (v : V) (hr : D.reach v) :
    (∃ n, Prefix D F v (table D O active v) n) ∧ table D O active v ⊆ active := by
  induction v using (InvImage.wf D.rank Nat.lt_wfRel.wf).induction with
  | h v ih =>
    rw [table_eq]
    rcases bestSet_mem ((incoming D v).image (fun e =>
      advance O active e (table D O active (D.tail e)))) with he | he
    · rw [he]
      obtain ⟨l,hp⟩ := hr
      exact ⟨⟨l.length,l,hp,Covers.blank F l,rfl⟩,empty_subset _⟩
    obtain ⟨e,he,eq⟩ := mem_image.mp he
    obtain ⟨hv,hu⟩ := (mem_filter.mp he).2
    obtain ⟨⟨n,hpre⟩,hs⟩ := ih _ (rank_lt D he) hu
    rw [← eq, ← hv]
    refine ⟨⟨_,hpre.extend (O.feasible (query active e _))⟩, union_subset hs ?_⟩
    exact (O.active _).trans sdiff_subset

theorem edge_le (e : E) (hr : D.reach (D.tail e)) :
    (advance O active e (table D O active (D.tail e))).card ≤
      (table D O active (D.head e)).card := by
  rw [table_eq _ _ _ (D.head e)]
  exact le_bestSet (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,hr⟩,rfl⟩)

theorem monotone_edge (e : E) (hr : D.reach (D.tail e)) :
    (table D O active (D.tail e)).card ≤ (table D O active (D.head e)).card :=
  (card_le_card subset_union_left).trans (edge_le D O active e hr)

theorem path_mono {u v : V} {l : List E} (hp : D.Path u l v) (hu : D.reach u) :
    (table D O active u).card ≤ (table D O active v).card := by
  induction hp with
  | nil => exact le_rfl
  | cons e _ ih =>
    obtain ⟨l,hl⟩ := hu
    exact (monotone_edge D O active _ ⟨_,hl⟩).trans (ih ⟨_,hl.snoc e rfl⟩)

theorem edge_reward (e : E) (hr : D.reach (D.tail e)) {a : Finset G}
    (ha : (F e).can a) (ha' : a ⊆ active) :
    (x+A*h) * a.card + P.Q * (table D O active (D.tail e)).card ≤
      P.Q * (table D O active (D.head e)).card +
        (x+A*h) * (table D O active (D.tail e)).card := by
  let s := table D O active (D.tail e)
  let g := O.reply (query active e s)
  have hsub : a \ s ⊆ active \ s := by
    intro i hi
    exact mem_sdiff.mpr ⟨ha' (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  have hg : (x+A*h) * (a \ s).card ≤ P.Q * g.card :=
    O.reward (query active e s) _ ((F e).down ha sdiff_subset) hsub
  have hd : Disjoint s g := disjoint_left.mpr
    (fun _ hi hj => (mem_sdiff.mp (O.active (query active e s) hj)).2 hi)
  have hs : s.card + g.card ≤ (table D O active (D.head e)).card := by
    rw [← card_union_of_disjoint hd]
    exact edge_le D O active e hr
  have hac : a.card ≤ (a \ s).card + s.card := by
    have hm : (a ∩ s).card ≤ s.card := card_le_card inter_subset_right
    have ht := card_sdiff_add_card_inter a s
    omega
  change (x+A*h) * a.card + P.Q * s.card ≤ _ + (x+A*h) * s.card
  linarith only [Nat.mul_le_mul_left (x+A*h) hac, Nat.mul_le_mul_left P.Q hs,hg]

theorem path_reward {u v : V} {l : List E} {a : Finset G} (hp : D.Path u l v)
    (hu : D.reach u) (hc : Covers F l a) (ha : a ⊆ active) :
    (x+A*h) * a.card + P.Q * (table D O active u).card ≤
      P.Q * (table D O active v).card +
      (x+A*h) * l.length * (table D O active v).card := by
  induction hp generalizing a with
  | nil => cases hc; simp
  | @cons e l v hp ih =>
    obtain ⟨a₁,a₂,h₁,h₂,rfl,hd⟩ := hc.split
    have hsmall := edge_reward D O active e hu h₁ (subset_union_left.trans ha)
    obtain ⟨w,hw⟩ := hu
    have hv : D.reach (D.head e) := ⟨_,hw.snoc e rfl⟩
    have hlarge := ih hv h₂ (subset_union_right.trans ha)
    have hm := (monotone_edge D O active e ⟨_,hw⟩).trans (path_mono D O active hp hv)
    rw [card_union_of_disjoint hd,List.length_cons]
    linarith only [hsmall,hlarge,Nat.mul_le_mul_left (x+A*h) hm]

theorem final_reward (bd : D.Bounds P h) (hq : P.q ≤ h) (hx : x+A*h ≤ P.L)
    {a : Finset G} (ha : Solution D F a) (hs : a ⊆ active) :
    x * a.card ≤ P.Q * (table D O active D.sink).card := by
  obtain ⟨l,hp,hc⟩ := ha
  have he := path_reward D O active hp ⟨[],.nil _⟩ hc hs
  have hz := bd.short hp
  have hd := P.dp_margin hq
  let v := (table D O active D.sink).card
  have hv : (x+A*h) * a.card ≤ (P.Q + (x+A*h) * P.r) * v := by
    have hh := Nat.mul_le_mul_right v (Nat.mul_le_mul_left (x+A*h) hz)
    unfold v at *
    linarith only [he,hh,Nat.zero_le (P.Q * (table D O active D.source).card)]
  have hx' : x ≤ P.L := by omega
  have hy : x * (x+A*h) * P.r ≤ P.Q * (A*h) :=
    Nat.mul_le_mul (by rw [Params.Q,sq]; exact Nat.mul_le_mul hx' hx) hd
  have hp' : 0 < x + A*h := by have := P.four_le_Ah bd.lower; omega
  apply Nat.le_of_mul_le_mul_left _ hp'
  linarith only [Nat.mul_le_mul_left x hv,Nat.mul_le_mul_right v hy]

theorem solution (bd : D.Bounds P h) :
    Solution D F (table D O active D.sink) ∧ table D O active D.sink ⊆ active := by
  obtain ⟨⟨_,hp⟩,hs⟩ := feasible D O active _ bd.path
  exact ⟨hp.complete (.nil _),hs⟩

end DP
end GroupSteiner.Search

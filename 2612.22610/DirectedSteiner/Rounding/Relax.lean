import DirectedSteiner.Rounding.Network

/-! Directed shortest paths by arc relaxation. Each table entry stores at most one set of supporting arcs. It is enough to allow one relaxation pass per arc. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Net
variable {V : Type} (G : Net V) (c : Cost V) (u : V)

def start (v : V) : Finset (Arcs V) := if v = u then {∅} else ∅

def offers (f : V → Finset (Arcs V)) (v : V) : Finset (Arcs V) :=
  (G.arcs.filter (fun e => e.2 = v)).biUnion (fun e => (f e.1).image (insert e))

def retain (S : Finset (Arcs V)) : Finset (Arcs V) :=
  if h : S.Nonempty then {(exists_min_image S c.bill h).choose} else ∅

def table : ℕ → V → Finset (Arcs V)
  | 0, v => start u v
  | d+1, v => retain c (start u v ∪ G.offers (table d) v)

theorem sparse (d : ℕ) (v : V) : (G.table c u d v).card ≤ 1 := by
  cases d with
  | zero => rw [table,start]; split <;> simp
  | succ => rw [table,retain]; split <;> simp

theorem offer_count (d : ℕ) (v : V) :
    (G.offers (G.table c u d) v).card ≤ G.arcs.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g:=fun _ => 1) (fun e _ =>
    card_image_le.trans (G.sparse c u d e.1))).trans
  rw [sum_const,smul_eq_mul,mul_one]
  exact card_filter_le ..

theorem retained {S : Finset (Arcs V)} {A : Arcs V} (h : A ∈ retain c S) :
    A ∈ S ∧ ∀ B ∈ S, c.bill A ≤ c.bill B := by
  unfold retain at h
  split at h
  · rename_i hs
    rw [mem_singleton] at h
    subst A
    exact (exists_min_image S c.bill hs).choose_spec
  · simp at h

theorem keep {S : Finset (Arcs V)} {A : Arcs V} (h : A ∈ S) :
    ∃ B ∈ retain c S, c.bill B ≤ c.bill A := by
  have hs : S.Nonempty := ⟨A,h⟩
  rw [retain,dite_eq_left hs]
  exact ⟨_,mem_singleton_self _,(exists_min_image S c.bill hs).choose_spec.2 _ h⟩

theorem start_path {A : Arcs V} {v : V} (ha : A ∈ start u v) :
    A ⊆ G.arcs ∧ Reach u A v := by
  by_cases hv : v = u
  · subst v; exact ⟨by simp [start] at ha; simp [ha],.root⟩
  · simp [start,hv] at ha

theorem table_path {d : ℕ} {A : Arcs V} {v : V} (ha : A ∈ G.table c u d v) :
    A ⊆ G.arcs ∧ Reach u A v := by
  induction d generalizing A v with
  | zero => exact G.start_path u ha
  | succ d ih =>
    rw [table] at ha
    rcases mem_union.mp (retained c ha).1 with h|h
    · exact G.start_path u h
    obtain ⟨⟨w,x⟩,he,hs⟩ := mem_biUnion.mp h
    obtain ⟨hx,hv⟩ := mem_filter.mp he
    change x = v at hv
    subst x
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨ht,hr⟩ := ih hb
    exact ⟨insert_subset hx ht,.step (hr.mono (subset_insert ..)) (mem_insert_self ..)⟩

theorem first_use {A : Arcs V} {x y v : V} (h : Reach u A v) :
    Reach u (A.erase (x,y)) v ∨ Reach u (A.erase (x,y)) x := by
  induction h with
  | root => exact .inl .root
  | @step a b _ he ih =>
    rcases ih with hr|hr
    · by_cases hx : (a,b) = (x,y)
      · exact .inr ((Prod.mk.inj hx).1 ▸ hr)
      · exact .inl (.step hr (mem_erase.mpr ⟨hx,he⟩))
    · exact .inr hr

theorem best_path {d : ℕ} {A : Arcs V} {v : V} (hs : A ⊆ G.arcs)
    (h : Reach u A v) (hd : A.card ≤ d) :
    ∃ B ∈ G.table c u d v, c.bill B ≤ c.bill A := by
  induction d generalizing A v with
  | zero =>
    have he := card_eq_zero.mp (by omega : A.card = 0)
    subst A
    have hv : v = u := by
      by_contra hn
      obtain ⟨_,_,hx⟩ := h.last hn
      simp at hx
    exact ⟨∅,by simp [table,start,hv],le_rfl⟩
  | succ d ih =>
    rw [table]
    by_cases hv : v = u
    · obtain ⟨B,hb,hc⟩ := keep c (mem_union_left (G.offers (G.table c u d) v)
        (show ∅ ∈ start u v by simp [start,hv]))
      exact ⟨B,hb,hc.trans (c.mono (empty_subset _))⟩
    obtain ⟨x,hx,he⟩ := h.last hv
    have hr : Reach u (A.erase (x,v)) x := (first_use u hx).elim id id
    obtain ⟨B,hb,hc⟩ := ih ((erase_subset ..).trans hs) hr
      (by rw [card_erase_of_mem he]; omega)
    have hh : insert (x,v) B ∈ G.offers (G.table c u d) v :=
      mem_biUnion.mpr ⟨(x,v),mem_filter.mpr ⟨hs he,rfl⟩,mem_image.mpr ⟨B,hb,rfl⟩⟩
    obtain ⟨C,hC,hc'⟩ := keep c (mem_union_right (start u v) hh)
    refine ⟨C,hC,(hc'.trans (c.insert_le ..)).trans
      ((add_le_add le_rfl hc).trans_eq ?_)⟩
    exact add_sum_erase _ c.val he

theorem found (v : V) (h : Reach u G.arcs v) : (G.table c u G.arcs.card v).Nonempty := by
  obtain ⟨B,hb,_⟩ := G.best_path c u (Subset.refl _) h le_rfl
  exact ⟨B,hb⟩

end Net
end DirectedSteiner.Rounding

import DirectedSteiner.Lower.CanopyTrace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

omit [Fintype V] in
private theorem branch_cover (c : Cost V) {A : Arcs V} {t : Canopy V}
    (ht : t.proper) (h : t.Thin A) :
    ∃ D ⊆ A, c.bill D ≤ walkCost c t ∧ covers t.root D t.sites := by
  induction t with
  | leaf e =>
    refine ⟨e.path,h.legal (by simp [Canopy.legs]),le_rfl,?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact e.connects
  | fork e a b ia ib =>
    obtain ⟨ha,hb,hra,hrb,_⟩ := ht
    have he : e.path ⊆ A := h.legal (by simp [Canopy.legs])
    have hthin (x : V × V) : a.load x + b.load x ≤ if x ∈ A then 1 else 0 := by
      have hx := h x
      rw [Canopy.load_fork] at hx
      exact le_trans (Nat.le_add_left ..) hx
    obtain ⟨D,hD,hc,hr⟩ := ia ha (fun x => (Nat.le_add_right ..).trans (hthin x))
    obtain ⟨E,hE,hc',hr'⟩ := ib hb (fun x => (Nat.le_add_left ..).trans (hthin x))
    rw [hra] at hr
    rw [hrb] at hr'
    refine ⟨e.path ∪ (D ∪ E),union_subset he (union_subset hD hE),?_,?_⟩
    · rw [walkCost]
      exact (c.union _ _).trans (by linarith only [hc,hc',c.union D E])
    · intro x hx
      apply concatenate e.connects _ subset_union_left subset_union_right
      rcases mem_union.mp hx with ha|hb
      · exact (hr x ha).mono subset_union_left
      · exact (hr' x hb).mono subset_union_right

omit [Fintype V] in
private theorem branch_bound {A D : Arcs V} {t : Canopy V} {L : ℝ} {e : Leg V}
    (he : e.path ⊆ A) (ht : t.proper)
    (hl : ∀ x ∈ t.sites, ∀ P ⊆ A, Reach e.src P x → L ≤ c.bill P)
    (hD : D ⊆ A) (hc : c.bill D ≤ walkCost c t) (hcov : covers e.dst D t.sites) :
    L ≤ c.bill e.path + walkCost c t := by
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [Canopy.labels ht]; exact t.size_pos : 0 < t.sites.card)
  exact (hl x hx _ (union_subset he hD)
    (concatenate e.connects (hcov x hx) subset_union_left subset_union_right)).trans
      ((c.union _ _).trans (add_le_add le_rfl hc))

set_option linter.unusedSectionVars false in
theorem trace_core (c : Cost V) {A : Arcs V} {t : Canopy V}
    (ht : t.proper) (h : t.Thin A) (hn : t.sites.Nonempty)
    {L : ℝ} (hl : ∀ x ∈ t.sites, ∀ P ⊆ A, Reach t.root P x → L ≤ c.bill P) :
    piece c t.root A t.sites (2 * (walkCost c t - L)) := by
  cases t with
  | leaf e =>
    have he : e.path ⊆ A := h.legal (by simp [Canopy.legs])
    have hle := hl e.dst (mem_singleton_self _) e.path he e.connects
    refine ⟨e.dst,∅,e.connects.mono he,empty_subset _,?_,?_⟩
    · rw [walkCost,Cost.bill,sum_empty]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr hle)
    · intro x hx
      rw [mem_singleton.mp hx]
      exact .root
  | fork e a b =>
    obtain ⟨ha,hb,hra,hrb,_⟩ := ht
    have he : e.path ⊆ A := h.legal (by simp [Canopy.legs])
    have hthin (x : V × V) : a.load x + b.load x ≤ if x ∈ A then 1 else 0 := by
      have hx := h x
      rw [Canopy.load_fork] at hx
      exact le_trans (Nat.le_add_left ..) hx
    obtain ⟨D,hD,hc,hr⟩ := branch_cover c ha (A:=A)
      (fun x => (Nat.le_add_right ..).trans (hthin x))
    obtain ⟨E,hE,hc',hr'⟩ := branch_cover c hb (A:=A)
      (fun x => (Nat.le_add_left ..).trans (hthin x))
    rw [hra] at hr
    rw [hrb] at hr'
    have hL := branch_bound he ha (fun x hx => hl x (mem_union_left _ hx)) hD hc hr
    have hR := branch_bound he hb (fun x hx => hl x (mem_union_right _ hx)) hE hc' hr'
    refine ⟨e.dst,D ∪ E,e.connects.mono he,union_subset hD hE,?_,?_⟩
    · rw [walkCost]
      exact (c.union _ _).trans (by linarith only [hL,hR,hc,hc'])
    · intro x hx
      rcases mem_union.mp hx with ha|hb
      · exact (hr x ha).mono subset_union_left
      · exact (hr' x hb).mono subset_union_right

end DirectedSteiner.Rounding.Prize

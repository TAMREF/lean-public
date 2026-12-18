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
private theorem walk_nonneg (c : Cost V) (t : Canopy V) : 0 ≤ walkCost c t := by
  induction t with
  | leaf e => exact c.nonneg _
  | fork e a b ha hb => exact add_nonneg (add_nonneg (c.nonneg _) ha) hb

omit [Fintype V] in
private theorem join_covers {r : V} {D E : Arcs V} {U W S : Finset V}
    (hs : S ⊆ U ∪ W) (hd : covers r D (S ∩ U)) (he : covers r E (S ∩ W)) :
    covers r (D ∪ E) S := by
  intro x hx
  rcases mem_union.mp (hs hx) with ha|hb
  · exact (hd x (mem_inter.mpr ⟨hx,ha⟩)).mono subset_union_left
  · exact (he x (mem_inter.mpr ⟨hx,hb⟩)).mono subset_union_right

omit [Fintype V] in
private theorem join_prefix {A : Arcs V} {e : Leg V} {a b : Canopy V} {f g k : V → ℝ}
    (he : e.path ⊆ A) (ha : a.root = e.dst) (hb : b.root = e.dst)
    (hf : ∀ x ∈ a.sites, 0 ≤ f x ∧ f x ≤ 2*walkCost c a)
    (hg : ∀ x ∈ b.sites, 0 ≤ g x ∧ g x ≤ 2*walkCost c b)
    (hka : ∀ x ∈ a.sites, k x = c.bill e.path + f x)
    (hkb : ∀ x ∈ b.sites, k x = c.bill e.path + 2*walkCost c a + g x)
    (hpa : ∀ u : ℝ, 0 ≤ u → ∀ S ⊆ a.sites, (∀ x ∈ S, f x ≤ u) →
      ∃ D ⊆ A, c.bill D ≤ u ∧ covers a.root D S)
    (hpb : ∀ u : ℝ, 0 ≤ u → ∀ S ⊆ b.sites, (∀ x ∈ S, g x ≤ u) →
      ∃ D ⊆ A, c.bill D ≤ u ∧ covers b.root D S) :
    ∀ u : ℝ, 0 ≤ u → ∀ S ⊆ a.sites ∪ b.sites, (∀ x ∈ S, k x ≤ u) →
      ∃ D ⊆ A, c.bill D ≤ u ∧ covers e.src D S := by
  intro u hu S hs hk
  have hw := walk_nonneg c a
  by_cases h0 : u < c.bill e.path
  · refine ⟨∅,empty_subset _,by simpa [Cost.bill] using hu,?_⟩
    intro x hx
    rcases mem_union.mp (hs hx) with h|h
    · linarith only [hka x h,(hf x h).1,hk x hx,h0]
    · linarith only [hkb x h,(hg x h).1,hk x hx,h0,hw]
  let d := u - c.bill e.path
  let t := 2*walkCost c a
  have hd : 0 ≤ d := sub_nonneg.mpr (le_of_not_gt h0)
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨D,hD,hc,hr⟩ := hpa (min d t) (le_min hd ht) (S ∩ a.sites) inter_subset_right
    (by
      intro x hx
      obtain ⟨hu,ha⟩ := mem_inter.mp hx
      exact le_min (by unfold d; linarith only [hka x ha,hk x hu]) (hf x ha).2)
  obtain ⟨E,hE,hc',hr'⟩ := hpb (max 0 (d-t)) (le_max_left _ _) (S ∩ b.sites)
    inter_subset_right (by
      intro x hx
      obtain ⟨hu,hb⟩ := mem_inter.mp hx
      apply le_trans _ (le_max_right _ _)
      unfold d t
      linarith only [hkb x hb,hk x hu])
  rw [ha] at hr
  rw [hb] at hr'
  refine ⟨e.path ∪ (D ∪ E),union_subset he (union_subset hD hE),?_,?_⟩
  · have hdt : min d t + max 0 (d-t) = d := by
      rw [min_def,max_def]
      split_ifs <;> linarith
    apply (c.union _ _).trans
    linarith only [hc,hc',hdt,c.union D E,show d = u - c.bill e.path from rfl]
  · intro x hx
    exact concatenate e.connects (join_covers hs hr hr' x hx) subset_union_left subset_union_right

omit [Fintype V] in
private theorem trace_strong (c : Cost V) {A : Arcs V} {t : Canopy V}
    (ht : t.proper) (h : t.Thin A) :
    ∃ f : V → ℝ, (∀ x ∈ t.sites, 0 ≤ f x ∧ f x ≤ 2*walkCost c t) ∧
      (∀ u : ℝ, 0 ≤ u → ∀ S ⊆ t.sites, (∀ x ∈ S, f x ≤ u) →
        ∃ D ⊆ A, c.bill D ≤ u ∧ covers t.root D S) ∧
      (∀ u : ℝ, 0 ≤ u → ∀ S ⊆ t.sites, (∀ x ∈ S, 2*walkCost c t - f x ≤ u) →
        ∃ D ⊆ A, c.bill D ≤ u ∧ covers t.root D S) ∧
      ∀ l u : ℝ, l ≤ u → ∀ S ⊆ t.sites, (∀ x ∈ S, l ≤ f x ∧ f x ≤ u) →
        piece c t.root A S (u-l) := by
  induction t with
  | leaf e =>
    have he : e.path ⊆ A := h.legal (by simp [Canopy.legs])
    have hp (u : ℝ) (hu : 0 ≤ u) (S : Finset V) (hs : S ⊆ {e.dst})
        (hk : ∀ x ∈ S, c.bill e.path ≤ u) :
        ∃ D ⊆ A, c.bill D ≤ u ∧ covers e.src D S := by
      rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · exact ⟨∅,empty_subset _,by simpa [Cost.bill] using hu,by simp [covers]⟩
      · refine ⟨e.path,he,hk x hx,?_⟩
        intro y hy
        rw [mem_singleton.mp (hs hy)]
        exact e.connects
    refine ⟨fun _ => c.bill e.path,?_,hp,?_,?_⟩
    · intro x hx
      rw [walkCost]
      exact ⟨c.nonneg _,by linarith [c.nonneg e.path]⟩
    · intro u hu S hs hk
      exact hp u hu S hs (fun x hx => by have := hk x hx; rw [walkCost] at this; linarith)
    · intro l u hl S hs _
      refine ⟨e.dst,∅,e.connects.mono he,empty_subset _,?_,?_⟩
      · simpa [Cost.bill] using sub_nonneg.mpr hl
      · intro x hx
        rw [mem_singleton.mp (hs hx)]
        exact .root
  | fork e a b ia ib =>
    obtain ⟨ha,hb,hra,hrb,hdis⟩ := ht
    have he : e.path ⊆ A := h.legal (by simp [Canopy.legs])
    have hthin (x : V × V) : a.load x + b.load x ≤ if x ∈ A then 1 else 0 := by
      have hx := h x
      rw [Canopy.load_fork] at hx
      exact le_trans (Nat.le_add_left ..) hx
    obtain ⟨f,hf,hpa,hsa,hta⟩ := ia ha (fun x => (Nat.le_add_right ..).trans (hthin x))
    obtain ⟨g,hg,hpb,hsb,htb⟩ := ib hb (fun x => (Nat.le_add_left ..).trans (hthin x))
    let z := c.bill e.path + 2*walkCost c a
    let k (x : V) := if x ∈ a.sites then c.bill e.path + f x else z + g x
    have hka (x : V) (hx : x ∈ a.sites) : k x = c.bill e.path + f x := ite_eq_left hx
    have hkb (x : V) (hx : x ∈ b.sites) : k x = z + g x :=
      ite_eq_right (fun h' => disjoint_left.mp hdis h' hx)
    have hc := c.nonneg e.path
    have wa := walk_nonneg c a
    have wb := walk_nonneg c b
    refine ⟨k,?_,join_prefix he hra hrb hf hg hka hkb hpa hpb,?_,?_⟩
    · intro x hx
      rw [walkCost]
      rcases mem_union.mp hx with ha|hb
      · rw [hka x ha]
        constructor <;> linarith [hf x ha]
      · rw [hkb x hb]
        unfold z
        constructor <;> linarith [hg x hb]
    · intro u hu S hs hk
      apply join_prefix (f:=fun x => 2*walkCost c b - g x)
        (g:=fun x => 2*walkCost c a - f x)
        (k:=fun x => 2*walkCost c (.fork e a b) - k x)
        he hrb hra _ _ _ _ hsb hsa u hu S _ hk
      · intro x hx
        constructor <;> linarith [hg x hx]
      · intro x hx
        constructor <;> linarith [hf x hx]
      · intro x hx
        rw [walkCost,hkb x hx]
        unfold z
        ring
      · intro x hx
        rw [walkCost,hka x hx]
        ring
      · rw [union_comm]
        exact hs
    · intro l u hlu S hs hk
      by_cases hL : u < z
      · have hsub : S ⊆ a.sites := by
          intro x hx
          exact (mem_union.mp (hs hx)).resolve_right fun hy => by
            linarith only [hL,(hk x hx).2,hkb x hy,(hg x hy).1]
        obtain ⟨v,D,hr,hD,hcost,hcov⟩ := hta (l-c.bill e.path) (u-c.bill e.path)
          (by linarith) S hsub (fun x hx => by constructor <;> linarith [hk x hx,hka x (hsub hx)])
        rw [hra] at hr
        exact ⟨v,D,concatenate e.connects hr he (Subset.refl _),hD,by linarith,hcov⟩
      by_cases hR : z < l
      · have hsub : S ⊆ b.sites := by
          intro x hx
          exact (mem_union.mp (hs hx)).resolve_left fun hy => by
            unfold z at hR
            linarith only [hR,(hk x hx).1,hka x hy,(hf x hy).2]
        obtain ⟨v,D,hr,hD,hcost,hcov⟩ := htb (l-z) (u-z) (by linarith) S hsub
          (fun x hx => by constructor <;> linarith [hk x hx,hkb x (hsub hx)])
        rw [hrb] at hr
        exact ⟨v,D,concatenate e.connects hr he (Subset.refl _),hD,by linarith,hcov⟩
      obtain ⟨D,hD,hcost,hcov⟩ := hsa (z-l) (by linarith) (S ∩ a.sites) inter_subset_right
        (by
          intro x hx
          obtain ⟨hx,hy⟩ := mem_inter.mp hx
          unfold z
          linarith only [hka x hy,(hk x hx).1])
      obtain ⟨E,hE,hcost',hcov'⟩ := hpb (u-z) (by linarith) (S ∩ b.sites) inter_subset_right
        (by
          intro x hx
          obtain ⟨hx,hy⟩ := mem_inter.mp hx
          linarith only [hkb x hy,(hk x hx).2])
      rw [hra] at hcov
      rw [hrb] at hcov'
      exact ⟨e.dst,D ∪ E,e.connects.mono he,union_subset hD hE,
        (c.union D E).trans (by linarith),join_covers hs hcov hcov'⟩

set_option linter.unusedSectionVars false in
theorem trace_interval (c : Cost V) {A : Arcs V} {t : Canopy V}
    (ht : t.proper) (h : t.Thin A) :
    ∃ f : V → ℝ, (∀ x ∈ t.sites, 0 ≤ f x ∧ f x ≤ 2*walkCost c t) ∧
      ∀ l u : ℝ, l ≤ u → ∀ S ⊆ t.sites, (∀ x ∈ S, l ≤ f x ∧ f x ≤ u) →
        piece c t.root A S (u-l) := by
  obtain ⟨f,hf,_,_,hi⟩ := trace_strong c ht h
  exact ⟨f,hf,hi⟩

end DirectedSteiner.Rounding.Prize

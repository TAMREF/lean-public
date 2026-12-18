import GroupSteiner.CompressedTour.Pivot

/-! All-pairs shortest paths. Each finite distance is accompanied by an
actual connecting edge set of no greater cost. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network

variable {V E G : Type} (N : Network V E G)

def Valid (T : Table V E) :=
  ∀ u v, ∀ p ∈ T u v, N.Hike p.2 u v p.1 ∧ N.bill p.2 ≤ p.1

theorem valid_pivot {T : Table V E} (h : N.Valid T) (k : V) : N.Valid (pivot T k) := by
  intro u v p hp
  rcases mem_union.mp (trim_sub _ hp) with hp|hp
  · exact h _ _ _ hp
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,ha⟩ := h _ _ _ (mem_product.mp he).1
  obtain ⟨hy,hb⟩ := h _ _ _ (mem_product.mp he).2
  exact ⟨(hx.mono subset_union_left).join (hy.mono subset_union_right),
    (N.bill_union _ _).trans (Nat.add_le_add ha hb)⟩

variable [Fintype E]

def initial : Table V E := fun u v =>
  trim ((if u = v then {(0,∅)} else ∅) ∪
    ((univ.filter fun e => N.Joins e u v).image (fun e => (N.price e,{e}))))

def floyd : List V → Table V E
  | [] => N.initial
  | k::l => pivot (floyd l) k

theorem valid_initial : N.Valid N.initial := by
  intro u v p hp
  rcases mem_union.mp (trim_sub _ hp) with hp|hp
  · by_cases he : u = v
    · rw [ite_eq_left he,mem_singleton] at hp
      subst p
      subst v
      exact ⟨Hike.idle _,by simp [bill]⟩
    · simp only [ite_eq_right he,notMem_empty] at hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact ⟨.edge (mem_singleton_self _) (mem_filter.mp he).2,by simp [bill]⟩

theorem valid_floyd (l : List V) : N.Valid (N.floyd l) := by
  induction l with
  | nil => exact N.valid_initial
  | cons k _ ih => exact N.valid_pivot ih k

theorem floyd_size (l : List V) (u v : V) : (N.floyd l u v).card ≤ 1 := by
  cases l <;> exact trim_size _

theorem floyd_closed {k : V} {l : List V} (hk : k ∈ l) : ClosedAt (N.floyd l) k := by
  induction l with
  | nil => simp at hk
  | cons z l ih =>
    rcases List.mem_cons.mp hk with rfl|hk
    · exact pivot_new (N.floyd l) k
    · exact ClosedAt.pivot (ih hk) z

theorem floyd_keep (l : List V) {u v : V} {a : ℕ} (h : Has (N.initial u v) a) :
    Has (N.floyd l u v) a := by
  induction l with
  | nil => exact h
  | cons k _ ih => exact ih.keep k

theorem floyd_value (l : List V) (u v : V) (p : Entry E) (hp : p ∈ N.floyd l u v) :
    p.1 ≤ 2^l.length * N.bill univ := by
  induction l generalizing u v p with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    rcases mem_union.mp (trim_sub _ hp) with hp|hp
    · split at hp
      · rw [mem_singleton.mp hp]; exact Nat.zero_le _
      · simp at hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    simpa only [bill,sum_singleton] using N.bill_mono (subset_univ {e})
  | cons k l ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    rcases mem_union.mp (trim_sub _ hp) with hp|hp
    · exact (ih _ _ _ hp).trans (Nat.le_mul_of_pos_left _ (by decide))
    obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp hp
    rw [two_mul]
    exact Nat.add_le_add (ih _ _ _ (mem_product.mp hh).1) (ih _ _ _ (mem_product.mp hh).2)

variable [Fintype V]

def matrix := N.floyd univ.toList

theorem shortest {u v : V} {a : ℕ} {S : Finset E} (h : N.Hike S u v a) :
    Has (N.matrix u v) a := by
  induction h with
  | idle v =>
    apply N.floyd_keep
    exact trim_has.mpr ⟨(0,∅),mem_union_left _ (by simp),le_rfl⟩
  | @edge u v e _ hj =>
    apply N.floyd_keep
    exact trim_has.mpr ⟨_,mem_union_right _ (mem_image.mpr
      ⟨e,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩),le_rfl⟩
  | @join u v w a b _ _ ha hb =>
    exact N.floyd_closed (k:=v) (l:=univ.toList) (by simp) _ _ _ _ ha hb

theorem valid_matrix : N.Valid N.matrix := N.valid_floyd _

theorem matrix_iff (u v : V) : (N.matrix u v).Nonempty ↔ N.Reach univ u v := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,(N.valid_matrix u v p hp).1.mono (subset_univ _)⟩
  · rintro ⟨_,h⟩
    obtain ⟨p,hp,_⟩ := N.shortest h
    exact ⟨p,hp⟩

def entry (u v : V) : Entry E :=
  if h : (N.matrix u v).Nonempty then h.choose else (0,∅)

theorem entry_mem {u v : V} (h : N.Reach univ u v) : N.entry u v ∈ N.matrix u v := by
  have hn := (N.matrix_iff u v).mpr h
  rw [entry,dite_eq_left hn]
  exact hn.choose_spec

theorem entry_le {u v : V} {a : ℕ} {S : Finset E} (h : N.Hike S u v a) :
    (N.entry u v).1 ≤ a := by
  obtain ⟨p,hp,ha⟩ := N.shortest h
  have he := N.entry_mem (show N.Reach univ u v from ⟨_,h.mono (subset_univ _)⟩)
  rw [card_le_one.mp (N.floyd_size univ.toList u v) _ he _ hp]
  exact ha

theorem entry_path {u v : V} (h : N.Reach univ u v) :
    N.Hike univ u v (N.entry u v).1 :=
  (N.valid_matrix _ _ _ (N.entry_mem h)).1.mono (subset_univ _)

end GroupSteiner.Network

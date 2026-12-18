import GroupSteiner.CompressedTour.Network

/-! Floyd–Warshall with supporting edge sets stored at each cell.
Unreachable pairs have empty cells. A relaxation removes all but one
minimum entry, including on ties. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network

abbrev Entry (E : Type) := ℕ × Finset E
abbrev Cell (E : Type) := Finset (Entry E)
abbrev Table (V E : Type) := V → V → Cell E

variable {V E : Type}

def trim (c : Cell E) : Cell E :=
  if hn : c.Nonempty then {(exists_min_image c Prod.fst hn).choose} else ∅

def Has (c : Cell E) (a : ℕ) := ∃ p ∈ c, p.1 ≤ a

theorem trim_size (c : Cell E) : (trim c).card ≤ 1 := by unfold trim; split <;> simp

theorem trim_sub (c : Cell E) : trim c ⊆ c := by
  unfold trim
  split
  · rename_i hn
    exact singleton_subset_iff.mpr (exists_min_image c Prod.fst hn).choose_spec.1
  · exact empty_subset _

theorem trim_has {c : Cell E} {a : ℕ} : Has (trim c) a ↔ Has c a := by
  constructor
  · rintro ⟨x,hx,ha⟩
    exact ⟨x,trim_sub c hx,ha⟩
  · rintro ⟨x,hx,ha⟩
    have hn : c.Nonempty := ⟨x,hx⟩
    rw [trim,dite_eq_left hn]
    exact ⟨_,mem_singleton_self _,((exists_min_image c Prod.fst hn).choose_spec.2 x hx).trans ha⟩

def fuse (a b : Entry E) : Entry E := (a.1+b.1,a.2 ∪ b.2)

def pivot (T : Table V E) (k : V) : Table V E := fun u v =>
  trim (T u v ∪ ((T u k ×ˢ T k v).image (fun p => fuse p.1 p.2)))

variable {T : Table V E} {u v w z : V} {a b c : ℕ}

theorem Has.weaken {s : Cell E} (h : Has s a) (he : a ≤ b) : Has s b := by
  obtain ⟨e,he',ha⟩ := h
  exact ⟨e,he',ha.trans he⟩

theorem Has.keep (h : Has (T u v) a) (z : V) : Has (pivot T z u v) a := by
  obtain ⟨x,hx,ha⟩ := h
  exact trim_has.mpr ⟨x,mem_union_left _ hx,ha⟩

theorem Has.via (h : Has (T u z) a) (k : Has (T z v) b) : Has (pivot T z u v) (a+b) := by
  obtain ⟨x,hx,ha⟩ := h
  obtain ⟨y,hy,hb⟩ := k
  exact trim_has.mpr ⟨_,mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩),
    Nat.add_le_add ha hb⟩

theorem Has.split (h : Has (pivot T z u v) c) :
    Has (T u v) c ∨ ∃ a b, Has (T u z) a ∧ Has (T z v) b ∧ a+b ≤ c := by
  obtain ⟨x,hx,hc⟩ := trim_has.mp h
  rcases mem_union.mp hx with hx|hx
  · exact Or.inl ⟨x,hx,hc⟩
  obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hx
  exact Or.inr ⟨p.1,q.1,⟨p,(mem_product.mp h).1,le_rfl⟩,⟨q,(mem_product.mp h).2,le_rfl⟩,hc⟩

def ClosedAt (T : Table V E) (z : V) :=
  ∀ u v a b, Has (T u z) a → Has (T z v) b → Has (T u v) (a+b)

theorem pivot_new (T : Table V E) (z : V) : ClosedAt (pivot T z) z := by
  intro u v a b h k
  have h₁ : Has (T u z) a := by
    rcases h.split with h|⟨i,j,h,_,he⟩
    · exact h
    · exact h.weaken (by omega)
  have h₂ : Has (T z v) b := by
    rcases k.split with k|⟨i,j,_,k,he⟩
    · exact k
    · exact k.weaken (by omega)
  exact h₁.via h₂

theorem ClosedAt.pivot (hc : ClosedAt T w) (z : V) : ClosedAt (pivot T z) w := by
  intro u v a b h k
  rcases h.split with p|⟨i,j,p,q,he⟩ <;> rcases k.split with r|⟨s,t,r,l,hf⟩
  · exact (hc _ _ _ _ p r).keep _
  · exact ((hc _ _ _ _ p r).via l).weaken (by omega)
  · exact (p.via (hc _ _ _ _ q r)).weaken (by omega)
  · exact (p.via l).weaken (by omega)

theorem pivot_bound (T : Table V E) (h : ∀ u v, (T u v).card ≤ 1) (k u v : V) :
    (T u v ∪ ((T u k ×ˢ T k v).image (fun p => fuse p.1 p.2))).card ≤ 2 := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (h u v) (show _ ≤ (1:ℕ) from ?_)
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul (h u k) (h k v)

end GroupSteiner.Network

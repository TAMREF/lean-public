import DirectedSteiner.Counting.Ports

/-! Port uniqueness gives disjoint chains. At a path vertex there is
at most one incident chain arc. At an internal chain vertex there are
only its two neighbors in that chain. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Ports

variable {X T : Type} [Fintype X]

variable (G : Layered X T)

theorem point_unique {e f : X × X} {i j : ℕ} (hi : i ≤ len G e + 1) (hj : j ≤ len G f + 1)
    (he : point G e i = point G f j) : e = f ∧ i = j := by
  cases i <;> cases j
  · exact ⟨enter_inj G he,rfl⟩
  · rw [point_start,point] at he
    split at he
    · cases he
    · exact (separate G e f he).elim
  · rw [point_start,point] at he
    split at he
    · cases he
    · exact (separate G f e he.symm).elim
  · rw [point,point] at he
    split at he <;> split at he
    · obtain ⟨rfl,h⟩ := Sigma.mk.inj (Sum.inr.inj he)
      exact ⟨rfl,congrArg Nat.succ (congrArg Fin.val (eq_of_heq h))⟩
    · cases he
    · cases he
    · obtain rfl := leave_inj G he
      exact ⟨rfl,by omega⟩

theorem internal {e : X × X} {j : ℕ} (hj : 0 < j) (hl : j ≤ len G e)
    (r : Track X) : point G e j ≠ Sum.inl r := by
  cases j with
  | zero => omega
  | succ j => rw [point,dite_eq_left (show j < len G e by omega)]; exact Sum.inr_ne_inl

theorem line_left {x y : X} {i j : Fin (2*n X+1)}
    (he : (line G x i).1 = (line G y j).1) : line G x i = line G y j := by
  obtain ⟨rfl,h⟩ := Prod.mk.inj (Sum.inl.inj he)
  rw [Fin.castSucc_injective _ h]

theorem line_right {x y : X} {i j : Fin (2*n X+1)}
    (he : (line G x i).2 = (line G y j).2) : line G x i = line G y j := by
  obtain ⟨rfl,h⟩ := Prod.mk.inj (Sum.inl.inj he)
  rw [Fin.succ_injective _ h]

theorem unit_left {e f : X × X} {i j : ℕ} (hi : i ≤ len G e) (hj : j ≤ len G f)
    (he : (unit G e i).1 = (unit G f j).1) : unit G e i = unit G f j := by
  obtain ⟨rfl,rfl⟩ := point_unique G (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) he
  rfl

theorem unit_right {e f : X × X} {i j : ℕ} (hi : i ≤ len G e) (hj : j ≤ len G f)
    (he : (unit G e i).2 = (unit G f j).2) : unit G e i = unit G f j := by
  obtain ⟨rfl,h⟩ := point_unique G (Nat.succ_le_succ hi) (Nat.succ_le_succ hj) he
  rw [Nat.succ.inj h]

def ChainAt (x : Vertex G) (a : Wire G) := ∃ e j, j ≤ len G e ∧ a = unit G e j ∧
    (a.1 = x ∨ a.2 = x)

theorem incident_unique (r : Track X) {a b : Wire G}
    (ha : ChainAt G (.inl r) a) (hb : ChainAt G (.inl r) b) : a = b := by
  obtain ⟨e,i,hi,rfl,ha⟩ := ha
  obtain ⟨f,j,hj,rfl,hb⟩ := hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact unit_left G hi hj (ha.trans hb.symm)
  · obtain ⟨rfl,he⟩ := point_unique G (Nat.le_succ_of_le hi) (Nat.succ_le_succ hj)
      (ha.trans hb.symm)
    exact (internal G (by omega) hi r ha).elim
  · obtain ⟨rfl,he⟩ := point_unique G (Nat.succ_le_succ hi) (Nat.le_succ_of_le hj)
      (ha.trans hb.symm)
    exact (internal G (by omega) hj r hb).elim
  · exact unit_right G hi hj (ha.trans hb.symm)

private theorem small {Y : Type} (s : Finset Y) (p q r : Y → Prop)
    (cover : ∀ a ∈ s, p a ∨ q a ∨ r a) (hp : ∀ a b, p a → p b → a = b)
    (hq : ∀ a b, q a → q b → a = b) (hr : ∀ a b, r a → r b → a = b) :
    s.card ≤ 3 := by
  have single (f : Y → Prop) (h : ∀ a b, f a → f b → a = b) : (s.filter f).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have sub : s ⊆ s.filter p ∪ (s.filter q ∪ s.filter r) := by
    intro a ha
    simpa only [mem_union,mem_filter,ha,true_and] using cover a ha
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (single p hp)
    ((card_union_le _ _).trans (Nat.add_le_add (single q hq) (single r hr)))))

private theorem decompose {Y : Type} (D : Layered Y T) [Fintype Y] {x p q : Y}
    (ha : (p,q) ∈ D.arcs.filter fun a => a.1 = x ∨ a.2 = x) :
    D.link p q ∧ (p = x ∨ q = x) := by
  simpa only [mem_filter,Layered.mem_arcs] using ha

theorem degree (x : Vertex G) : (graph G).degree x ≤ 3 := by
  rcases x with r|z
  · apply small _ (fun a => ∃ v i, a = line G v i ∧ a.1 = .inl r)
      (fun a => ∃ v i, a = line G v i ∧ a.2 = .inl r) (ChainAt G (.inl r))
    · rintro ⟨p,q⟩ ha
      obtain ⟨he,hh⟩ := decompose (graph G) ha
      have link : Connect G p q := he
      rcases link with ⟨v,i,h⟩|⟨e,i,_,hi,h⟩
      · exact hh.imp (fun hp => ⟨v,i,h,hp⟩) fun hq => Or.inl ⟨v,i,h,hq⟩
      · exact Or.inr (Or.inr ⟨e,i,hi,h,hh⟩)
    · rintro _ _ ⟨_,_,rfl,ha⟩ ⟨_,_,rfl,hb⟩
      exact line_left G (ha.trans hb.symm)
    · rintro _ _ ⟨_,_,rfl,ha⟩ ⟨_,_,rfl,hb⟩
      exact line_right G (ha.trans hb.symm)
    · exact fun _ _ => incident_unique G r
  · apply small _ (fun a => ∃ e j, j ≤ len G e ∧ a = unit G e j ∧ a.1 = .inr z)
      (fun a => ∃ e j, j ≤ len G e ∧ a = unit G e j ∧ a.2 = .inr z) (fun _ => False)
    · rintro ⟨p,q⟩ ha
      obtain ⟨he,hh⟩ := decompose (graph G) ha
      have link : Connect G p q := he
      rcases link with ⟨v,i,h⟩|⟨e,i,_,hi,h⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rcases hh with hh|hh <;> cases hh
      · exact hh.imp (fun hp => ⟨e,i,hi,h,hp⟩) fun hq => Or.inl ⟨e,i,hi,h,hq⟩
    · rintro _ _ ⟨_,_,hi,rfl,ha⟩ ⟨_,_,hj,rfl,hb⟩
      exact unit_left G hi hj (ha.trans hb.symm)
    · rintro _ _ ⟨_,_,hi,rfl,ha⟩ ⟨_,_,hj,rfl,hb⟩
      exact unit_right G hi hj (ha.trans hb.symm)
    · exact fun _ _ h => h.elim

end DirectedSteiner.Ports

import DirectedSteiner.Clique.Matrix

/-! Occurrence assignments for clauses of arity at most three, including
empty clauses. The extra slots at the ends of short blocks are ignored. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


abbrev Bit := Clique.Bit

structure Formula (s : ℕ) where
  size : Fin s → ℕ
  width : ∀ c, size c ≤ 3
  name : ((c : Fin s) × Fin (size c)) → Fin (3*s)
  sign : ((c : Fin s) × Fin (size c)) → Bit

variable {s h : ℕ}

def blocks (s h : ℕ) := (s+h-1)/h

abbrev Slot (s h : ℕ) := Fin (blocks s h) × Fin 3

def group (h : ℕ) [NeZero h] (c : Fin s) : Fin h :=
  ⟨c.val % h,Nat.mod_lt _ (NeZero.pos h)⟩

theorem group_surjective [NeZero h] (hs : h ≤ s) : Function.Surjective (group (s:=s) h) :=
  fun i => ⟨i.castLE hs,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

namespace Formula
variable (F : Formula s)

abbrev Occ := (c : Fin s) × Fin (F.size c)
abbrev Assignment (s : ℕ) := Fin (3*s) → Bit

theorem occ_size : Fintype.card F.Occ ≤ 3*s := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin s, 3 := sum_le_sum (fun c _ => by simpa using F.width c)
    _ = _ := by simp [mul_comm]

def Satisfies (a : Assignment s) : Prop :=
  ∀ c, ∃ j, a (F.name ⟨c,j⟩) = F.sign ⟨c,j⟩

def Sat := ∃ a, F.Satisfies a

variable [NeZero h]

def slot (h : ℕ) [NeZero h] (o : F.Occ) : Slot s h :=
  (⟨o.1.val/h,by
    have hh := NeZero.pos h
    rw [blocks,← Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul]
    have := Nat.div_mul_le_self o.1.val h
    omega⟩, o.2.castLE (F.width _))

theorem slot_unique (o p : F.Occ) (hg : group h o.1 = group h p.1)
    (hs : F.slot h o = F.slot h p) : o = p := by
  obtain ⟨c,j⟩ := o
  obtain ⟨d,k⟩ := p
  have ha : c.val % h = d.val % h := congrArg Fin.val hg
  have hb : c.val / h = d.val / h := congrArg (fun x => x.1.val) hs
  have hc : c = d := Fin.ext (by
    calc
      _ = _ := (Nat.mod_add_div c.val h).symm
      _ = _ := by rw [ha,hb,Nat.mod_add_div])
  subst d
  have hj : j = k := Fin.ext (congrArg (fun x => x.2.val) hs)
  rw [hj]

def Choice (i : Fin h) :=
  {x : Slot s h → Bit // ∀ c : Fin s, group h c = i →
    ∃ j, x (F.slot h ⟨c,j⟩) = F.sign ⟨c,j⟩}

instance (i : Fin h) : Fintype (F.Choice i) := by unfold Choice; infer_instance

theorem choices (i : Fin h) : Fintype.card (F.Choice i) ≤ 2^(3*blocks s h) := by
  refine (Fintype.card_le_of_injective (fun x : F.Choice i => x.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ZMod.card,mul_comm]

abbrev Plan (h : ℕ) [NeZero h] := History (F.Choice (h:=h))

def bit (v : F.Plan h) (o : F.Occ) := (v (group h o.1)).val (F.slot h o)

def fill (h : ℕ) [NeZero h] (a : Assignment s) (i : Fin h) (x : Slot s h) : Bit :=
  if e : ∃ o : F.Occ, group h o.1 = i ∧ F.slot h o = x then a (F.name e.choose) else 0

theorem fill_at (h : ℕ) [NeZero h] (a : Assignment s) (o : F.Occ) :
    F.fill h a (group h o.1) (F.slot h o) = a (F.name o) := by
  have e : ∃ p : F.Occ, group h p.1 = group h o.1 ∧ F.slot h p = F.slot h o := ⟨o,rfl,rfl⟩
  rw [fill,dite_eq_left e,F.slot_unique _ _ e.choose_spec.1 e.choose_spec.2]

def encode (h : ℕ) [NeZero h] (a : Assignment s) (ha : F.Satisfies a) : F.Plan h :=
  fun i => ⟨F.fill h a i,by
    rintro c rfl
    obtain ⟨j,hj⟩ := ha c
    exact ⟨j,(F.fill_at h a ⟨c,j⟩).trans hj⟩⟩

theorem encode_bit (h : ℕ) [NeZero h] (a : Assignment s) (ha : F.Satisfies a) (o : F.Occ) :
    F.bit (F.encode h a ha) o = a (F.name o) := F.fill_at h a o

/-- Each occurrence is linked to a fixed representative of its variable.
The representative's self-link always has zero coefficient. -/
def peer (o : F.Occ) : F.Occ :=
  Classical.choose (show ∃ p : F.Occ, F.name p = F.name o from ⟨o,rfl⟩)

theorem peer_name (o : F.Occ) : F.name (F.peer o) = F.name o :=
  Classical.choose_spec (show ∃ p : F.Occ, F.name p = F.name o from ⟨o,rfl⟩)

def consistent (v : F.Plan h) := ∀ o, F.bit v o = F.bit v (F.peer o)

def recover (v : F.Plan h) (x : Fin (3*s)) : Bit :=
  if e : ∃ o : F.Occ, F.name o = x then F.bit v e.choose else 0

theorem at_name (v : F.Plan h) (o : F.Occ) :
    F.recover v (F.name o) = F.bit v (F.peer o) := by
  rw [recover,dite_eq_left (show ∃ p : F.Occ, F.name p = F.name o from ⟨o,rfl⟩)]
  rfl

theorem verified {v : F.Plan h} (hv : F.consistent v) : F.Satisfies (F.recover v) := by
  intro c
  obtain ⟨j,hj⟩ := (v (group h c)).property c rfl
  exact ⟨j,(F.at_name v ⟨c,j⟩).trans ((hv _).symm.trans hj)⟩

theorem sat_iff (h : ℕ) [NeZero h] : F.Sat ↔ ∃ v : F.Plan h, F.consistent v := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨F.encode h a ha, fun o => by rw [encode_bit,encode_bit,peer_name]⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,F.verified hv⟩

end Formula
end DirectedSteiner.SAT

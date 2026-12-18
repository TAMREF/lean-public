import DirectedSteiner.Counting.Extract

/-! The two sets of charged arcs are disjoint even before pruning.
The final-state bound charges only decisions at the last stage. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)}
    {η₀ η₁ : ℝ}

def finals [Fintype Z] (A : Finset (Edge V Z W C)) :=
  univ.filter fun z => Reach origin A (finalAt z)

def backups [Fintype W] [Fintype C] (A : Finset (Edge V Z W C)) :=
  univ.filter fun t => first t ∈ A

def decisions [Fintype Z] [∀ i, Fintype (V i)] (A : Finset (Edge V Z W C)) :=
  univ.filter fun d => paid d ∈ A

@[simp] theorem mem_finals [Fintype Z] {z} :
    z ∈ finals A ↔ Reach origin A (finalAt z) := by simp [finals]

@[simp] theorem mem_backups [Fintype W] [Fintype C] {t} :
    t ∈ backups A ↔ first t ∈ A := by simp [backups]

@[simp] theorem mem_decisions [Fintype Z] [∀ i, Fintype (V i)] {d} :
    d ∈ decisions A ↔ paid d ∈ A := by simp [decisions]

theorem different {d : Decision V Z} {t : Terminal h W C} :
    paid (W:=W) (C:=C) d ≠ first t := by
  intro he
  have hx := congrArg Prod.snd he
  change decideAt d = pipe t (0+1) at hx
  rw [pipe] at hx
  split at hx <;> cases hx

variable [Fintype W]

theorem paid_price (d : Decision V Z) :
    P.graph.price (P.graph.rank (paid d).1) = fee W d.1 := price_even d.1.isLt

theorem first_price (hh : 0 < h) (t : Terminal h W C) :
    P.graph.price (P.graph.rank (first t).1) = normalizer h W := price_even (i:=0) hh

theorem bill_paid (D : Finset (Decision V Z)) :
    P.graph.cost (D.image paid) = ∑ d ∈ D, fee W d.1 := by
  rw [Layered.cost,sum_image paid_inj.injOn]
  exact sum_congr rfl fun d _ => paid_price d

variable [Fintype C] [Fintype Z] [∀ i, Fintype (V i)]

def ordinary (A : Finset (Edge V Z W C)) := ∑ d ∈ decisions A, fee W d.1

def lastDecisions (A : Finset (Edge V Z W C)) :=
  (decisions A).filter fun d => d.1.val+1 = h

theorem charged (H : P.Laws η₀ η₁) (A : Finset (Edge V Z W C)) :
    ordinary A + (backups A).card * normalizer h W ≤ P.graph.cost A := by
  let D : Finset (Edge V Z W C) := (decisions A).image paid
  let R : Finset (Edge V Z W C) := (backups A).image first
  have sub : D ∪ R ⊆ A := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      exact mem_decisions.mp hd
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact mem_backups.mp ht
  have dis : Disjoint D R := by
    apply disjoint_left.mpr
    intro e hd hr
    obtain ⟨d,_,rfl⟩ := mem_image.mp hd
    obtain ⟨t,_,ht⟩ := mem_image.mp hr
    exact different ht.symm
  have bill : P.graph.cost R = (backups A).card * normalizer h W := by
    unfold R Layered.cost
    rw [sum_image first_inj.injOn]
    simp only [first_price H.stages,sum_const,smul_eq_mul]
  apply le_trans _ (P.graph.monotone sub)
  rw [Layered.cost,sum_union dis]
  exact le_of_eq (congrArg₂ (· + ·) (bill_paid (P:=P) (decisions A)).symm bill.symm)

theorem last_count (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) :
    (finals A).card ≤ Fintype.card W * (lastDecisions A).card := by
  let out (d : Decision V Z) := (P.codes d.1 d.2.2).image (next (C:=C) (W:=W) d)
  have sub : (finals A).image (finalAt (C:=C) (W:=W) (V:=V)) ⊆
      (lastDecisions A).biUnion out := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv⟩ := extract ok (mem_finals.mp hz)
    let i : Fin h := ⟨h-1,by have := H.stages; omega⟩
    have he : i.val+1 = h := Nat.sub_add_cancel H.stages
    apply mem_biUnion.mpr
    refine ⟨action z i (v i),mem_filter.mpr ⟨mem_decisions.mpr (hv i).2.1,he⟩,?_⟩
    refine mem_image.mpr ⟨z i,(hv i).1,?_⟩
    rw [advance]
    simpa only [he] using row_end (V:=V) (W:=W) (C:=C) z
  have hc := card_le_card sub
  rw [card_image_of_injective _ final_inj] at hc
  apply (hc.trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ lastDecisions A, Fintype.card W :=
      sum_le_sum fun d _ => card_image_le.trans_eq (H.size d.1 d.2.2)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem final_bound (H : P.Laws η₀ η₁) (ok : P.graph.Valid A) :
    (finals A).card ≤ Fintype.card W * ordinary A := by
  apply (last_count H ok).trans
  apply Nat.mul_le_mul_left
  calc
    _ = ∑ _ ∈ lastDecisions A, 1 := by simp
    _ ≤ ∑ d ∈ lastDecisions A, fee W d.1 :=
      sum_le_sum fun _ _ => Nat.one_le_pow _ _ H.pos
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

end DirectedSteiner.Protocol

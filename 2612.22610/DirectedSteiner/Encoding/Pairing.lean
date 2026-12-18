import DirectedSteiner.Encoding.Decode

/-! The same encoding set is used for all queries. For a fixed queried
bit, reindex it by the aligned address and the side of the pair. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


abbrev Code (D : Type) := Bool × Address D × Answer D
abbrev Symbol (D : Type) := Address D × Bit

variable {M : ℕ} {D : Type} [Fintype D] [DecidableEq D]

theorem symbols (D : Type) [Fintype D] [DecidableEq D] :
    Fintype.card (Symbol D) = Fintype.card (Address D) * 2 := by
  rw [Fintype.card_prod,ZMod.card]

theorem branching (D : Type) [Fintype D] [DecidableEq D] : 2 ≤ Fintype.card (Symbol D) := by
  rw [symbols]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

def unqueried (c : Code D) : Symbol D := (c.2.1,if c.1 then 1 else 0)

namespace Matching

variable (m : Matching M D) (x : Word M) (j : Fin M) (β : Bit)

def tag (p : Bool × Address D) : Code D := (p.1,p.2,m.store x p.2)

def codes := univ.image (m.tag x)

omit [DecidableEq D] in
theorem tag_inj : Function.Injective (m.tag x) := by
  rintro ⟨a,q⟩ ⟨b,r⟩ he
  obtain ⟨rfl,h⟩ := Prod.mk.inj he
  obtain ⟨rfl,_⟩ := Prod.mk.inj h
  rfl

theorem size : (m.codes x).card = Fintype.card (Symbol D) := by
  rw [codes,card_image_of_injective _ (m.tag_inj x),card_univ,symbols,Fintype.card_prod,
    Fintype.card_bool,mul_comm]

theorem blank : Set.BijOn (unqueried (D:=D)) (m.codes x) Set.univ := by
  have hi : Function.Injective (unqueried ∘ (m.tag x)) := by
    rintro ⟨a,q⟩ ⟨b,r⟩ h
    cases a <;> cases b <;> simp_all [unqueried,tag]
  apply Copies.bijection (m.size x)
  rw [codes,image_image,card_image_of_injective _ hi,card_univ,symbols,Fintype.card_prod,
    Fintype.card_bool,mul_comm]

def pair (p : Address D × Bool) :=
  m.tag x (p.2,if p.2 then p.1 + m.v j else p.1)

theorem reindex : m.codes x = univ.image (m.pair x j) := by
  ext c
  rw [codes,mem_image,mem_image]
  constructor
  · rintro ⟨⟨s,q⟩,_,rfl⟩
    cases s
    · exact ⟨(q,false),mem_univ _,rfl⟩
    · exact ⟨(q-m.v j,true),mem_univ _,by simp [pair]⟩
  · rintro ⟨⟨q,a⟩,_,rfl⟩
    exact ⟨_,mem_univ _,rfl⟩

def query (c : Code D) : Symbol D :=
  let z := if c.1 then c.2.1 - m.v j else c.2.1
  (z,m.decoder j z c.1 c.2.2 + if c.1 then 1-β else 0)

omit [DecidableEq D] in
theorem first (z : Address D) (a : Bool) : (m.query j β (m.pair x j (z,a))).1 = z := by
  cases a <;> simp [pair,tag,query]

omit [DecidableEq D] in
theorem sum_bits (z : Address D) :
    (m.query j β (m.pair x j (z,false))).2 + (m.query j β (m.pair x j (z,true))).2 =
      x j + (1-β) := by
  simp [pair,tag,query,← add_assoc,m.xor_identity]

omit [DecidableEq D] in
theorem coincide (z : Address D) :
    m.query j β (m.pair x j (z,false)) = m.query j β (m.pair x j (z,true)) ↔ x j ≠ β := by
  have h : ∀ a b c d : Bit, a+b = c+(1-d) → (a=b ↔ c≠d) := by decide
  rw [Prod.ext_iff,m.first,m.first,eq_self,true_and]
  exact h _ _ _ _ (m.sum_bits x j β z)

end Matching
end DirectedSteiner.Encoding

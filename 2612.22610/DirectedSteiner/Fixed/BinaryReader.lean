import DirectedSteiner.Fixed.Reader

/-! Appendix B. Public maps for a binary retrieval scheme. A true bit
separates both sides at every address and a false bit identifies them. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Binary

variable {J U T : Type} [Fintype U] [DecidableEq U]
abbrev Address (U : Type) := U → Bit
abbrev Answer (T : Type) := T → Bit
abbrev Entry (U T : Type) := Bool × Address U × Answer T
abbrev Output (U : Type) := Address U × Bit

def tag (A : (J → Bit) → Address U → Answer T) (x : J → Bit) (p : Bool × Address U) :
    Entry U T := (p.1,p.2,A x p.2)

def blank (c : Entry U T) : Output U := (c.2.1, if c.1 then 1 else 0)

def query (Δ : J → Address U) (D : J → Answer T → Bit) (i : J) (β : Bit)
    (c : Entry U T) : Output U :=
  (if c.1 then c.2.1 + Δ i else c.2.1, D i c.2.2 + if c.1 then 1-β else 0)

/- Compare a right-hand entry at y with the left-hand entry having the
same first output. This avoids needing an inverse for the shift. -/
omit [Fintype U] [DecidableEq U] in
private theorem coincide (A : (J → Bit) → Address U → Answer T)
    (Δ : J → Address U) (D : J → Answer T → Bit)
    (hx : ∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i)
    (x : J → Bit) (i : J) (β : Bit) (y : Address U) :
    query Δ D i β (tag A x (false,y + Δ i)) = query Δ D i β (tag A x (true,y)) ↔
      x i ≠ β := by
  have bit : ∀ a b c d : Bit, a+b = c → (b = a+(1-d) ↔ c ≠ d) := by decide
  change (y+Δ i,D i (A x (y+Δ i))+0) = (y+Δ i,D i (A x y)+(1-β)) ↔ _
  rw [add_zero,Prod.ext_iff,eq_self,true_and]
  exact bit _ _ _ _ (hx x i y)

theorem reader (A : (J → Bit) → Address U → Answer T)
    (Δ : J → Address U) (D : J → Answer T → Bit)
    (hx : ∀ x i y, D i (A x y) + D i (A x (y + Δ i)) = x i) :
    ∃ R : Reader J (Entry U T) (Output U),
      R.blank = blank ∧ R.ask = query Δ D ∧
      (∀ x, R.entries x = univ.image (tag A x)) ∧
      (∀ x i β, x i ≠ β →
        ((R.entries x).image (R.ask i β)).card = 2 ^ Fintype.card U) := by
  let entries (x : J → Bit) := univ.image (tag A x)
  have hc : Fintype.card (Output U) = Fintype.card (Address U) * 2 := by
    rw [Fintype.card_prod,ZMod.card]
  have hs (x : J → Bit) : (entries x).card = Fintype.card (Output U) := by
    have hi : Function.Injective (tag A x) := by
      rintro ⟨a,y⟩ ⟨b,z⟩ he
      obtain ⟨rfl,h⟩ := Prod.mk.inj he
      obtain ⟨rfl,_⟩ := Prod.mk.inj h
      rfl
    unfold entries
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,
      Fintype.card_bool,hc,mul_comm]
  have bij (x : J → Bit) (f : Entry U T → Output U)
      (hi : Function.Injective (f ∘ tag A x)) : Set.BijOn f (entries x) Set.univ := by
    apply Copies.bijection (hs x)
    unfold entries
    rw [image_image,card_image_of_injective _ hi,card_univ,Fintype.card_prod,
      Fintype.card_bool,hc,mul_comm]
  have bad (x : J → Bit) (i : J) (β : Bit) (hn : x i ≠ β) :
      ((entries x).image (query Δ D i β)).card = Fintype.card (Address U) := by
    let f (y : Address U) := query Δ D i β (tag A x (false,y))
    have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    have he : (entries x).image (query Δ D i β) = univ.image f := by
      unfold entries
      rw [image_image]
      ext v
      simp only [mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨⟨a,y⟩,rfl⟩
        cases a
        · exact ⟨y,rfl⟩
        · exact ⟨y+Δ i,(coincide A Δ D hx x i β y).mpr hn⟩
      · rintro ⟨y,rfl⟩
        exact ⟨(false,y),rfl⟩
    rw [he,card_image_of_injective _ hi,card_univ]
  refine ⟨⟨entries,blank,query Δ D,?_,hs,?_,?_,?_⟩,rfl,rfl,fun _ => rfl,?_⟩
  · rw [hc]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  · intro x
    apply bij
    rintro ⟨a,y⟩ ⟨b,z⟩ he
    cases a <;> cases b <;> simp [tag,blank] at he ⊢ <;> exact he
  · intro x i
    apply bij
    have hn (y : Address U) := mt (coincide A Δ D hx x i (x i) y).mp (not_not.mpr rfl)
    rintro ⟨a,y⟩ ⟨b,z⟩ he
    have hw := congrArg Prod.fst he
    cases a <;> cases b
    · exact Prod.ext rfl hw
    · obtain rfl : y = z + Δ i := hw
      exact (hn z he).elim
    · obtain rfl : z = y + Δ i := hw.symm
      exact (hn y he.symm).elim
    · exact Prod.ext rfl (add_right_cancel (show y+Δ i = z+Δ i from hw))
  · intro x i β hn
    rw [bad x i β hn,hc]
  · intro x i β hn
    exact (bad x i β hn).trans (by rw [Fintype.card_fun,ZMod.card])

end DirectedSteiner.Fixed.Binary

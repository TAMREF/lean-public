import DirectedSteiner.Fixed.Reader

/-! Appendix B. Color consecutive residues differently. At each aligned
address the second answer supplies the two other colors. Two independent
copies reduce the false image fraction from two thirds to four ninths. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd

variable {J Ω V : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {p : ℕ}
abbrev Entry (Ω V : Type) (p : ℕ) := Ω × (ZMod p ⊕ Fin 2 × V)
abbrev Output (Ω : Type) := Ω × Fin 3

def color (a : ZMod p) : Fin 3 :=
  if a.val + 1 = p then 2 else ⟨a.val % 2, by omega⟩

def bit (β : Bit) : ZMod p := if β = 0 then 0 else 1

def tag (A : (J → Bit) → Ω → ZMod p) (C : (J → Bit) → Ω → V) (x : J → Bit) :
    Ω × (Unit ⊕ Fin 2) → Entry Ω V p
  | (s,.inl _) => (s,.inl (A x s))
  | (s,.inr j) => (s,.inr (j,C x s))

def blank : Entry Ω V p → Output Ω
  | (s,.inl _) => (s,0)
  | (s,.inr (j,_)) => (s,j.succ)

def query (τ : J → Equiv.Perm Ω) (L : J → Ω → V → ZMod p) (i : J) (β : Bit) :
    Entry Ω V p → Output Ω
  | (q,.inl a) => (q,color a)
  | (s,.inr (j,c)) => (τ i s,(color (bit β - L i s c)).succAbove j)

set_option maxHeartbeats 1200000

private theorem neighboring (hp : 2 ≤ p) (a : ZMod p) :
    color (a+1) ≠ color a := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  have ha := ZMod.val_lt a
  have hv : (a+1).val = if a.val+1 = p then 0 else a.val+1 := by
    rw [ZMod.val_add,ZMod.val_one]
    split
    · rename_i he
      rw [he,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  intro he
  have h := congrArg Fin.val he
  unfold color at h
  split_ifs at h hv <;> simp only [Fin.val_two] at h <;> omega

private theorem false_color (hp : 2 ≤ p) {a d : ZMod p} {x β : Bit}
    (he : a + d = bit x) (hn : x ≠ β) : color a ≠ color (bit β - d) := by
  have casesBit : ∀ u v : Bit, u ≠ v → (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := by decide
  rw [eq_sub_of_add_eq he]
  rcases casesBit x β hn with ⟨hx,hβ⟩|⟨hx,hβ⟩
  · rw [bit,ite_eq_left hx,bit,ite_eq_right hβ,zero_sub,sub_eq_add_neg,add_comm]
    exact (neighboring hp _).symm
  · rw [bit,ite_eq_right hx,bit,ite_eq_left hβ,zero_sub,sub_eq_add_neg,add_comm]
    exact neighboring hp _

omit [Nonempty Ω] [Fintype Ω] in
private theorem doubled_image (S : Finset (Entry Ω V p)) (f : Entry Ω V p → Output Ω) :
    ((Fintype.piFinset fun _ : Fin 2 => S).image (fun z j => f (z j))).card =
      (S.image f).card ^ 2 := by
  change ((Fintype.piFinset fun _ : Fin 2 => S).image
    (Copies.applyAll fun _ => f)).card = _
  rw [Copies.image_all,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

omit [Nonempty Ω] in
private theorem false_image (hp : 2 ≤ p) (A : (J → Bit) → Ω → ZMod p)
    (C : (J → Bit) → Ω → V) (τ : J → Equiv.Perm Ω) (L : J → Ω → V → ZMod p)
    (hx : ∀ x i s, A x (τ i s) + L i s (C x s) = bit (x i))
    (x : J → Bit) (i : J) (β : Bit) (hn : x i ≠ β) :
    ((univ.image (tag A C x)).image (query τ L i β)).card = 2 * Fintype.card Ω := by
  let f (u : Ω × Fin 2) : Output Ω :=
    (τ i u.1,(color (bit β - L i u.1 (C x u.1))).succAbove u.2)
  have hi : Function.Injective f := by
    rintro ⟨s,j⟩ ⟨q,k⟩ he
    obtain rfl : s = q := (τ i).injective (congrArg Prod.fst he)
    exact Prod.ext rfl (Fin.succAbove_right_injective (congrArg Prod.snd he))
  have he : (univ.image (tag A C x)).image (query τ L i β) = univ.image f := by
    rw [image_image]
    ext v
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨q,⟨⟩|j⟩,rfl⟩
      · obtain ⟨s,rfl⟩ := (τ i).surjective q
        obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (false_color hp (hx x i s) hn)
        exact ⟨(s,j),Prod.ext rfl hj⟩
      · exact ⟨(q,j),rfl⟩
    · rintro ⟨⟨s,j⟩,rfl⟩
      exact ⟨(s,.inr j),rfl⟩
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem reader (hp : 2 ≤ p) (A : (J → Bit) → Ω → ZMod p) (C : (J → Bit) → Ω → V)
    (τ : J → Equiv.Perm Ω) (L : J → Ω → V → ZMod p)
    (hx : ∀ x i s, A x (τ i s) + L i s (C x s) = bit (x i)) :
    ∃ R : Reader J (Fin 2 → Entry Ω V p) (Fin 2 → Output Ω),
      R.blank = (fun z j => blank (z j)) ∧
      R.ask = (fun i β z j => query τ L i β (z j)) ∧
      (∀ x, R.entries x = Fintype.piFinset (fun _ => univ.image (tag A C x))) ∧
      (∀ x i β, x i ≠ β →
        ((R.entries x).image (R.ask i β)).card = (2 * Fintype.card Ω)^2) := by
  have blank_inj (x : J → Bit) : Function.Injective (blank ∘ tag A C x) := by
    rintro ⟨s,⟨⟩|j⟩ ⟨q,⟨⟩|k⟩ h <;> simp [tag,blank] at h ⊢
    · exact h
    · exact Fin.succ_ne_zero _ h.2.symm
    · exact h
  have truth (x : J → Bit) (i : J) :
      Function.Injective (query τ L i (x i) ∘ tag A C x) := by
    rintro ⟨s,⟨⟩|j⟩ ⟨q,⟨⟩|k⟩ he <;>
      simp only [Function.comp_apply,tag,query,Prod.mk.injEq] at he
    · rw [he.1]
    · obtain ⟨rfl,h⟩ := he
      rw [eq_sub_of_add_eq (hx x i q)] at h
      exact (Fin.ne_succAbove _ _ h).elim
    · obtain ⟨rfl,h⟩ := he
      rw [eq_sub_of_add_eq (hx x i s)] at h
      exact (Fin.succAbove_ne _ _ h).elim
    · obtain rfl := (τ i).injective he.1
      rw [Fin.succAbove_inj.mp he.2]
  let entries (x : J → Bit) := Fintype.piFinset fun _ : Fin 2 => univ.image (tag A C x)
  have hw : Fintype.card (Fin 2 → Output Ω) = (3 * Fintype.card Ω)^2 := by
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
  have hs (x : J → Bit) : (entries x).card = Fintype.card (Fin 2 → Output Ω) := by
    have hi : Function.Injective (tag A C x) := (blank_inj x).of_comp
    unfold entries
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      card_image_of_injective _ hi,card_univ,hw,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_unit,Fintype.card_fin,mul_comm]
  have bij (x : J → Bit) (f : Entry Ω V p → Output Ω)
      (hi : Function.Injective (f ∘ tag A C x)) :
      Set.BijOn (fun (z : Fin 2 → Entry Ω V p) j => f (z j)) (entries x) Set.univ := by
    apply Copies.bijection (hs x)
    unfold entries
    rw [doubled_image,image_image,card_image_of_injective _ hi,card_univ,hw,
      Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_comm]
  have bad (x : J → Bit) (i : J) (β : Bit) (hn : x i ≠ β) :
      ((entries x).image (fun z j => query τ L i β (z j))).card = (2 * Fintype.card Ω)^2 := by
    unfold entries
    rw [doubled_image,false_image hp A C τ L hx x i β hn]
  refine ⟨⟨entries,(fun z j => blank (z j)),(fun i β z j => query τ L i β (z j)),?_,hs,
    fun x => bij x _ (blank_inj x),fun x i => bij x _ (truth x i),?_⟩,
    rfl,rfl,fun _ => rfl,bad⟩
  · rw [hw]
    exact (show 2 ≤ 3^2 by decide).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ Fintype.card_pos) _)
  · intro x i β hn
    rw [bad x i β hn,hw,mul_pow,mul_pow,mul_right_comm]
    exact Nat.mul_le_mul_right _ (by decide : 2^2*2 ≤ 3^2)

end DirectedSteiner.Fixed.Odd

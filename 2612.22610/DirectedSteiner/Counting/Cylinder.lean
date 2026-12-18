import DirectedSteiner.Counting.Charges
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Group responses by their entire public-map prefix. A single prefix
fixes the earlier output and leaves every suffix available. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

theorem union_bound {I X : Type} [DecidableEq X] (D : Finset I) (A : I → Finset X) :
    ((D.biUnion A).card : ℝ) ≤ ∑ i ∈ D, ((A i).card : ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

def pack (i : Fin h) (x : Fin i.val → Z) (p : Key i Z W)
    (a : W × (Fin (h-1-i.val) → W)) (j : Fin h) : W :=
  if hj : j.val < i.val then p.1 ⟨j.val,hj⟩ (x ⟨j.val,hj⟩)
  else if he : j.val = i.val then a.1 else a.2 ⟨j.val-1-i.val,by omega⟩

variable [Fintype W] (P : Protocol V Z W C B)

def cylinder (d : Decision V Z) (p : Key d.1 Z W) :=
  (((P.codes d.1 d.2.2).image p.2) ×ˢ univ).image (pack d.1 d.2.1 p)

def outputs (d : Decision V Z) (v : History V) (c : C) :=
  (P.keys v c d.1).biUnion (P.cylinder d)

variable {P} {η₀ η₁ : ℝ}

theorem cylinder_card (d : Decision V Z) (p : Key d.1 Z W) :
    ((P.cylinder d p).card:ℝ) ≤
      ((P.codes d.1 d.2.2).image p.2).card * (fee W d.1:ℝ) := by
  have hc := card_image_le (f:=pack d.1 d.2.1 p)
    (s:=((P.codes d.1 d.2.2).image p.2) ×ˢ univ)
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at hc
  exact_mod_cast hc

theorem inside {z : Fin h → Z} {v : History V} {i : Fin h} {b : B} {c : C}
    (ha : z i ∈ P.codes i (v i)) :
    P.output c b z ∈ P.cylinder (action z i (v i)) (P.key c i b) := by
  let suffix (j : Fin (h-1-i.val)) := P.output c b z ⟨i.val+1+j.val,by omega⟩
  apply mem_image.mpr
  refine ⟨(P.read c b i (z i),suffix),
    mem_product.mpr ⟨mem_image.mpr ⟨z i,ha,rfl⟩,mem_univ _⟩,?_⟩
  funext j
  change pack i (restrictTo z i.val i.isLt.le) (P.key c i b) _ j = _
  unfold pack
  split
  · rfl
  · split
    · rename_i he; obtain rfl := Fin.ext he; rfl
    · change P.output c b z ⟨i.val+1+(j.val-1-i.val),_⟩ = P.output c b z j
      exact congrArg _ (Fin.ext (by simp only; omega))

variable [Fintype C]

theorem output_bound (H : P.Laws η₀ η₁) (d : Decision V Z) (v : History V)
    (hd : d.2.2 = v d.1) (c : C) :
    ((P.outputs d v c).card:ℝ) ≤ η₁ * Fintype.card W * fee W d.1 := by
  refine (union_bound (P.keys v c d.1) (P.cylinder d)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (H.flagged v c d.1)
    (Nat.cast_nonneg (fee W d.1)))
  rw [mass,sum_mul]
  apply sum_le_sum
  intro p _
  rw [← hd]
  exact cylinder_card d p

def Through (P : Protocol V Z W C B) (A : Finset (Edge V Z W C)) (d : Decision V Z)
    (v : History V) :=
  ∃ z, P.Path A z v ∧ action z d.1 (v d.1) = d

def flaggedAt (P : Protocol V Z W C B) (A : Finset (Edge V Z W C)) (d : Decision V Z) :
    Finset (Terminal h W C) :=
  if e : ∃ v, P.Through A d v then
    univ.biUnion fun c => (P.outputs d e.choose c).image (fun w => (c,w))
  else ∅

variable {A : Finset (Edge V Z W C)}

omit [Fintype W] [Fintype C] in
theorem Through.choice {v : History V} {d : Decision V Z} (ht : P.Through A d v) :
    d.2.2 = v d.1 := by
  rcases d with ⟨i,x,w⟩
  obtain ⟨z,_,he⟩ := ht
  exact (show v i = w from (show restrictTo z i.val i.isLt.le = x ∧ v i = w from
    by simpa [action] using he).2).symm

theorem flaggedAt_bound (H : P.Laws η₀ η₁) (A : Finset (Edge V Z W C)) (d : Decision V Z) :
    ((P.flaggedAt A d).card:ℝ) ≤ Fintype.card C * (η₁ * Fintype.card W * fee W d.1) := by
  unfold flaggedAt
  split
  · rename_i e
    refine (union_bound univ (fun c => (P.outputs d e.choose c).image (fun w => (c,w)))).trans ?_
    calc
      _ ≤ ∑ _ : C, η₁ * Fintype.card W * fee W d.1 :=
        sum_le_sum fun c _ => (Nat.cast_le.mpr card_image_le).trans
          (output_bound H d e.choose e.choose_spec.choice c)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  · rw [card_empty,Nat.cast_zero]
    have := H.nonnegative₁
    positivity

theorem flaggedAt_mem (H : P.Laws η₀ η₁) (hu : UniqueParents A)
    {z : Fin h → Z} {v : History V} (hp : P.Path A z v)
    {i : Fin h} {c : C} {b : B} (hb : b ∈ P.answers c) (hf : P.flag c b v = some i) :
    (c,P.output c b z) ∈ P.flaggedAt A (action z i (v i)) := by
  let d := action z i (v i)
  have e : ∃ u, P.Through A d u := ⟨v,z,hp,rfl⟩
  change _ ∈ P.flaggedAt A d
  rw [flaggedAt,dite_eq_left e]
  obtain ⟨y,hy,he⟩ := e.choose_spec
  have ha := hp.agree hy hu (i:=i) he.symm
  have hh := H.local_flag c b hb v e.choose i ha hf
  refine mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨P.output c b z,?_,rfl⟩⟩
  refine mem_biUnion.mpr ⟨P.key c i b,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hh⟩,rfl⟩,?_⟩
  exact inside (v:=v) (i:=i) (hp i).1

end DirectedSteiner.Protocol

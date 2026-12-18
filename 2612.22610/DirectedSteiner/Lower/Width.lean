import DirectedSteiner.Models.Density
import Mathlib.Tactic.Linarith

/-! Section 18. Width of violated-block search. A positive cylinder
covered by two cylinders either lies in one of them or splits on one
coordinate. Positivity on low-degree squares then suffices for each step,
without a separate linear extension argument for the parity equations. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

variable {I J W B : Type} {p d : ℕ}

def Reads (s : Finset I) (A : Bits I → Prop) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → A x → A y

def ind (A : Bits I → Prop) (x : Bits I) : ℝ := if A x then 1 else 0

theorem Reads.depends {s : Finset I} {A : Bits I → Prop} (h : Reads s A) :
    Depends s (ind A) := by
  intro x y he
  have e : A x ↔ A y := ⟨h x y he, h y x (fun i hi => (he i hi).symm)⟩
  simp only [ind,e]

def mass [Fintype I] (D : Bits I → ℝ) (A : Bits I → Prop) :=
  ∑ x, D x * ind A x

/-- Section 15 input to both lifting arguments. -/
structure Blocks (I : Type) [Fintype I] (p d : ℕ) where
  D : Bits I → ℝ
  density : Density D d
  bad : Fin p → Bits I → Prop
  vars : Fin p → Finset I
  localBad : ∀ i, Reads (vars i) (bad i)
  small : ∀ i, (vars i).card ≤ d / 2
  zero : ∀ i, mass D (bad i) = 0

structure Cylinder (I : Type) where
  fixed : Finset I
  val : Bits I
  live : Prop

namespace Cylinder

def mem (C : Cylinder I) (x : Bits I) :=
  C.live ∧ ∀ i ∈ C.fixed, x i = C.val i

theorem reads (C : Cylinder I) : Reads C.fixed C.mem := by
  rintro x y he ⟨hl,hv⟩
  exact ⟨hl,fun i hi => (he i hi).symm.trans (hv i hi)⟩

/-- A restriction of a padded cylinder to zero dummy bits. -/
def trim (C : Cylinder (I ⊕ J)) : Cylinder I where
  fixed := C.fixed.preimage Sum.inl (Sum.inl_injective.injOn)
  val i := C.val (.inl i)
  live := C.live ∧ ∀ j, Sum.inr j ∈ C.fixed → 0 = C.val (.inr j)

theorem trim_le (C : Cylinder (I ⊕ J)) : C.trim.fixed.card ≤ C.fixed.card := by
  apply card_le_card_of_injOn Sum.inl
  · intro i hi
    simpa [trim] using hi
  · exact Sum.inl_injective.injOn

theorem trim_mem (C : Cylinder (I ⊕ J)) (x : Bits I) :
    C.trim.mem x ↔ C.mem (Sum.elim x 0) := by
  simp [mem,trim,Sum.forall,and_left_comm,and_comm]

theorem split (P A B : Cylinder I)
    (h : ∀ x, P.mem x → A.mem x ∨ B.mem x) :
    (∀ x, P.mem x → A.mem x) ∨ (∀ x, P.mem x → B.mem x) ∨
    ∃ i a, (∀ x, P.mem x → x i = a → A.mem x) ∧
           (∀ x, P.mem x → x i ≠ a → B.mem x) := by
  by_cases ha : ∀ x, P.mem x → A.mem x
  · exact Or.inl ha
  by_cases hb : ∀ x, P.mem x → B.mem x
  · exact Or.inr (Or.inl hb)
  push Not at ha hb
  obtain ⟨x,hx,hax⟩ := ha
  obtain ⟨y,hy,hby⟩ := hb
  have hay := (h y hy).resolve_right hby
  have hbx := (h x hx).resolve_left hax
  have fail {C : Cylinder I} {z : Bits I} (hl : C.live) (hn : ¬ C.mem z) :
      ∃ i ∈ C.fixed, z i ≠ C.val i := by
    by_contra! hfix
    exact hn ⟨hl,hfix⟩
  obtain ⟨i,hi,hxi⟩ := fail hay.1 hax
  obtain ⟨j,hj,hyj⟩ := fail hbx.1 hby
  have ij : i = j := by
    by_contra hij
    let z : Bits I := Function.update y i (x i)
    have hz : P.mem z := by
      refine ⟨hy.1,fun a ha => ?_⟩
      by_cases he : a = i
      · subst a
        simpa [z] using hx.2 i ha
      · simpa [z,he] using hy.2 a ha
    rcases h z hz with ha|hb
    · exact hxi (by simpa [z] using ha.2 i hi)
    · exact hyj (by simpa [z,Ne.symm hij] using hb.2 j hj)
  subst j
  refine Or.inr (Or.inr ⟨i,A.val i,?_,?_⟩)
  · intro z hz he
    exact (h z hz).resolve_right fun hb => hyj ((hay.2 i hi).trans (he.symm.trans (hb.2 i hj)))
  · intro z hz he
    exact (h z hz).resolve_left fun ha => he (ha.2 i hi)

end Cylinder

variable [Fintype I] {D : Bits I → ℝ}

/-- On two low-width events ordered by inclusion, the difference of
indicators is its own square. This avoids requiring the union of the two
supports to have size at most d/2. -/
theorem mass_mono (hd : Density D d) {s t : Finset I}
    {A B : Bits I → Prop} (ha : Reads s A) (hb : Reads t B)
    (hs : s.card ≤ d/2) (ht : t.card ≤ d/2) (h : ∀ x, A x → B x) :
    mass D A ≤ mass D B := by
  have hf : Depends s (-ind A) := fun x y he => congrArg Neg.neg (ha.depends x y he)
  have hh := hd.square _ (.add (.localFn t ht hb.depends) (.localFn s hs hf))
  rw [← sub_nonneg, mass, mass, ← sum_sub_distrib]
  refine hh.trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  by_cases a : A x
  · simp [ind,a,h x a]
  · by_cases b : B x <;> simp [ind,a,b]

theorem descend (hd : Density D d) (P A B : Cylinder I)
    (hp : P.fixed.card + 1 ≤ d/2) (ha : A.fixed.card ≤ d/2) (hb : B.fixed.card ≤ d/2)
    (h : ∀ x, P.mem x → A.mem x ∨ B.mem x) (hm : 0 < mass D P.mem) :
    0 < mass D A.mem ∨ 0 < mass D B.mem := by
  rcases P.split A B h with h|h|⟨i,a,h₁,h₂⟩
  · exact Or.inl (hm.trans_le (mass_mono hd P.reads A.reads (by omega) ha h))
  · exact Or.inr (hm.trans_le (mass_mono hd P.reads B.reads (by omega) hb h))
  let U : Bits I → Prop := fun x => P.mem x ∧ x i = a
  let V : Bits I → Prop := fun x => P.mem x ∧ x i ≠ a
  have hu : Reads (insert i P.fixed) U := by
    rintro x y he ⟨hx,hxi⟩
    exact ⟨P.reads x y (fun j hj => he j (mem_insert_of_mem hj)) hx,
      (he i (mem_insert_self _ _)).symm.trans hxi⟩
  have hv : Reads (insert i P.fixed) V := by
    rintro x y he ⟨hx,hxi⟩
    exact ⟨P.reads x y (fun j hj => he j (mem_insert_of_mem hj)) hx,
      fun e => hxi ((he i (mem_insert_self _ _)).trans e)⟩
  have hi := (card_insert_le i P.fixed).trans hp
  have hma := mass_mono hd hu A.reads hi ha (fun x hx => h₁ x hx.1 hx.2)
  have hmb := mass_mono hd hv B.reads hi hb (fun x hx => h₂ x hx.1 hx.2)
  have eq : mass D U + mass D V = mass D P.mem := by
    unfold mass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases e : x i = a <;> simp [ind,U,V,e]
  by_contra! hn
  linarith

/-- A rooted, binary, acyclic covering search graph. -/
structure Search (X B W : Type) (accept : B → X → Prop) (region : W → X → Prop) where
  root : W
  full : ∀ x, region root x
  height : W → ℕ
  step : ∀ w, (∃ b, ∀ x, region w x → accept b x) ∨
    ∃ a b, height a < height w ∧ height b < height w ∧
      ∀ x, region w x → region a x ∨ region b x

def HardWidth (I B : Type) (accept : B → Bits I → Prop) (w : ℕ) :=
  ∀ (W : Type) [Fintype W] (C : W → Cylinder I),
    Search (Bits I) B W accept (fun v => (C v).mem) →
      (∀ v, (C v).fixed.card ≤ w) → False

def padded (S : Blocks I p d) (J : Type) (i : Fin p) (x : Bits (I ⊕ J)) :=
  S.bad i (x ∘ Sum.inl)

/-- Lemma 18.1. The bound survives arbitrary padding. -/
theorem width (S : Blocks I p d) (hd : 6 ≤ d) (J : Type) :
    HardWidth (I ⊕ J) (Fin p) (padded S J) (d/3) := by
  intro W _ C G hw
  have cap (v : W) : (C v).trim.fixed.card ≤ d/3 := ((C v).trim_le).trans (hw v)
  have impossible (n : ℕ) (v : W) (hv : G.height v = n)
      (hm : 0 < mass S.D (C v).trim.mem) : False := by
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      rcases G.step v with ⟨i,hi⟩|⟨a,b,ha,hb,hc⟩
      · have sub : ∀ x, (C v).trim.mem x → S.bad i x := by
          intro x hx
          exact hi (Sum.elim x 0) (((C v).trim_mem x).mp hx)
        have h := mass_mono S.density (C v).trim.reads (S.localBad i)
          (by have := cap v; omega) (S.small i) sub
        exact hm.not_ge (h.trans_eq (S.zero i))
      · have cover : ∀ x, (C v).trim.mem x → (C a).trim.mem x ∨ (C b).trim.mem x := by
          simp only [Cylinder.trim_mem]
          exact fun x => hc (Sum.elim x 0)
        rcases descend S.density _ _ _ (by have := cap v; omega)
          (by have := cap a; omega) (by have := cap b; omega) cover hm with hma|hmb
        · exact ih _ (ha.trans_eq hv) a rfl hma
        · exact ih _ (hb.trans_eq hv) b rfl hmb
  apply impossible _ G.root rfl
  have h : ∀ x, (C G.root).trim.mem x := fun x => (Cylinder.trim_mem _ x).mpr (G.full _)
  simp only [mass,ind,h,ite_true,mul_one,S.density.norm]
  exact_mod_cast Fintype.card_pos

end DirectedSteiner.Lower

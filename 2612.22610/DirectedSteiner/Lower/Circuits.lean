import DirectedSteiner.Lower.Width
import DirectedSteiner.Models.Tree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sections 18 and 20. Index lifting, substitution of the two input families
and the gate-by-gate reduction. Only the lifting theorem is external. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

abbrev Table (I : Type) (N : ℕ) := I → Fin N → ZMod 2
variable {I B W : Type} {p d N v m : ℕ}

def readTable (x : I → Fin N) (y : Table I N) : Bits I := fun i => y i (x i)

def Total (accept : B → Bits I → Prop) := ∀ x, ∃ b, accept b x

/-- Garg–Göös–Kamath–Sokolov (Thm. 2), stated with a certified lower
bound w on conjunction width. The base v is the number of index gadgets. -/
structure GGKS where
  C : ℕ
  Cpos : 0 < C
  c : ℝ
  cpos : 0 < c
  threshold : ℕ
  lift : ∀ {A B W : Type} [Fintype A] [Fintype B] [Fintype W] {w v m : ℕ}
    {accept : B → Bits A → Prop}, Fintype.card A = v → threshold ≤ v → m = v ^ C →
    Total accept → HardWidth A B accept w →
    ∀ (f : W → (A → Fin m) → ℝ) (g : W → Table A m → ℝ),
      Search ((A → Fin m) × Table A m) B W
        (fun b xy => accept b (readTable xy.1 xy.2))
        (fun a xy => f a xy.1 > g a xy.2) →
      (v : ℝ) ^ (c * w) ≤ Fintype.card W

/-- A copied input bit can occur at many gates. Fixed bits are constants.
The domain consists of invalidity predicates, so an enabled input reads
one when its tuple is *not* invalid. Unary gates reuse the same predecessor. -/
structure Circuit {p : ℕ} (V : Fin p → Type) (W : Type) where
  root : W
  level : W → ℕ
  val : W → Invalid V → ℝ
  cut : ℝ
  gate : ∀ w,
    (∃ c, ∀ x, val w x = c) ∨
    (∃ (i : Fin p) (a : V i), ∀ x, val w x = if x i a then 0 else 1) ∨
    ∃ a b, level a < level w ∧ level b < level w ∧
      ∃ f : ℝ → ℝ → ℝ, (∀ {x y z t}, x ≤ z → y ≤ t → f x y ≤ f z t) ∧
        ∀ x, val w x = f (val a x) (val b x)

namespace Circuit
variable {V : Fin p → Type}

def accepts (G : Circuit V W) (x : Invalid V) := G.cut < G.val G.root x

def Gap (G : Circuit V W) (opt : Invalid V → ℝ) (K ρ : ℝ) :=
  (∀ x, opt x ≤ K → G.accepts x) ∧ (∀ x, ρ*K < opt x → ¬ G.accepts x)

/-- Following a strict increase from the output to the separating input.
The search DAG has exactly the original nodes. -/
def triangles {X Y : Type} (G : Circuit V W) (hp : 0 < p)
    (P : X → Invalid V) (Q : Y → Invalid V)
    (hP : ∀ x, G.accepts (P x)) (hQ : ∀ y, ¬ G.accepts (Q y))
    (ans : Fin p → X × Y → Prop)
    (correct : ∀ i a x y, ¬ P x i a → Q y i a → ans i (x,y)) :
    Search (X × Y) (Fin p) W ans (fun w z => G.val w (P z.1) > G.val w (Q z.2)) where
  root := G.root
  full z := (le_of_not_gt (hQ z.2)).trans_lt (hP z.1)
  height := G.level
  step w := by
    rcases G.gate w with ⟨c,h⟩|⟨i,a,h⟩|⟨a,b,ha,hb,f,hf,h⟩
    · exact Or.inl ⟨⟨0,hp⟩,fun z hz => by simp [h] at hz⟩
    · refine Or.inl ⟨i,fun z hz => correct i a z.1 z.2 ?_ ?_⟩
      · intro he
        simp only [h,he,ite_true] at hz
        split at hz <;> norm_num at hz
      · by_contra he
        simp only [h,he,ite_false] at hz
        split at hz <;> norm_num at hz
    · refine Or.inr ⟨a,b,ha,hb,fun z hz => ?_⟩
      by_contra! hn
      rw [h,h] at hz
      exact hz.not_ge (hf hn.1 hn.2)

end Circuit

namespace Blocks
variable [Fintype I] (S : Blocks I p d)

abbrev Tuple (N : ℕ) (i : Fin p) := ↥(S.vars i) → Fin N

def history (x : I → Fin N) (i : Fin p) : S.Tuple N i := fun j => x j.1

def positive (x : I → Fin N) : Invalid (S.Tuple N) := fun i a => a ≠ S.history x i

def negative (y : Table I N) : Invalid (S.Tuple N) := fun i a =>
  S.bad i (Function.extend (@Subtype.val I (· ∈ S.vars i)) (fun j => y j.1 (a j)) 0)

theorem selected (x : I → Fin N) (y : Table I N) (i : Fin p) :
    S.negative y i (S.history x i) ↔ S.bad i (readTable x y) := by
  let z := Function.extend (@Subtype.val I (· ∈ S.vars i)) (fun j => y j.1 (S.history x i j)) 0
  have e : ∀ j ∈ S.vars i, z j = readTable x y j := fun j hj =>
    Function.Injective.extend_apply Subtype.val_injective _ _ ⟨j,hj⟩
  exact ⟨S.localBad i z _ e,S.localBad i _ z (fun j hj => (e j hj).symm)⟩

def count (x : Bits I) := (univ.filter fun i => S.bad i x).card

theorem selected_count (x : I → Fin N) (y : Table I N) :
    (violations (S.negative y) (S.history x)).card = S.count (readTable x y) := by
  simp [violations,count,selected]

theorem coherent (x : I → Fin N) :
    violations (S.positive x) (S.history x) = ∅ := by simp [violations,positive]

theorem total (ht : ∀ x, 0 < S.count x) (J : Type) : Total (padded S J) := by
  intro x
  obtain ⟨i,hi⟩ := card_pos.mp (ht (x ∘ Sum.inl))
  exact ⟨i,(mem_filter.mp hi).2⟩

variable [Fintype W]

/-- A family of negative tables implementing arbitrary independent tables
on chosen, possibly variable-dependent, alphabets. -/
theorem circuit (L : GGKS) (G : Circuit (S.Tuple N) W) (hp : 0 < p) (hd : 6 ≤ d)
    (ht : ∀ x, 0 < S.count x) (hu : Fintype.card I ≤ v)
    (hv : L.threshold ≤ v) (hm : m = v ^ L.C)
    (e : I → Fin m → Fin N) (Y : Table I m → Table I N)
    (he : ∀ y i a, Y y i (e i a) = y i a)
    (hP : ∀ x, G.accepts (S.positive x)) (hQ : ∀ y, ¬ G.accepts (S.negative (Y y))) :
    (v : ℝ) ^ (L.c * (d/3 : ℕ)) ≤ Fintype.card W := by
  let J := Fin (v - Fintype.card I)
  let A := I ⊕ J
  let X : (A → Fin m) → (I → Fin N) := fun x i => e i (x (.inl i))
  let Z : Table A m → Table I N := fun y => Y (fun i => y (.inl i))
  have hcard : Fintype.card A = v := by
    simp only [A,J,Fintype.card_sum,Fintype.card_fin]
    omega
  refine L.lift hcard hv hm (S.total ht J) (width S hd J)
    (fun w x => G.val w (S.positive (X x))) (fun w y => G.val w (S.negative (Z y)))
    (G.triangles hp (fun x => S.positive (X x)) (fun y => S.negative (Z y))
      (fun _ => hP _) (fun _ => hQ _) _ ?_)
  intro i a x y ha hb
  have eq : a = S.history (X x) i := not_not.mp ha
  subst a
  have r : readTable (X x) (Z y) = readTable x y ∘ Sum.inl := funext fun j => he _ _ _
  change S.bad i (readTable x y ∘ Sum.inl)
  rw [← r]
  exact (S.selected _ _ _).mp hb

/-- The ordinary lifting construction extends the smaller table by zeros. -/
theorem gap_circuit (L : GGKS) (G : Circuit (S.Tuple N) W)
    (hp : 0 < p) (hd : 6 ≤ d) (ht : ∀ x, 0 < S.count x)
    (hu : Fintype.card I ≤ v) (hv : L.threshold ≤ v) (hm : v ^ L.C ≤ N)
    {opt : Invalid (S.Tuple N) → ℝ} {K ρ : ℝ} (hg : G.Gap opt K ρ)
    (hP : ∀ x, opt (S.positive x) ≤ K) (hQ : ∀ y, ρ*K < opt (S.negative y)) :
    (v : ℝ) ^ (L.c * (d/3 : ℕ)) ≤ Fintype.card W := by
  let e := Fin.castLE hm
  have he : Function.Injective e := Fin.castLE_injective hm
  exact S.circuit L G hp hd ht hu hv rfl (fun _ => e)
    (fun y i => Function.extend e (y i) 0) (fun y i a => he.extend_apply _ _ a)
    (fun x => hg.1 _ (hP x)) (fun y => hg.2 _ (hQ _))

end Blocks
end DirectedSteiner.Lower

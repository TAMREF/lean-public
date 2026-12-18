import DirectedSteiner.Lower.WaitRows

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} (G : Layered X Empty) (t : T ↪ X)

def extendAny (a : Option (Var X T) → ℝ) : Option (Var (V G) T) → ℝ
  | none => a none
  | some (i,e) =>
    if e = arc G (e.1.1,e.2.1) then a (some (i,(e.1.1,e.2.1)))
    else if ∀ j, i = some j → e.1.1 = t j then a none else 0

def takeOld (S : Finset (Var (V G) T)) :=
  (S.filter (fun v => v.2 = arc G (v.2.1.1,v.2.2.1))).image
    (fun v => (v.1,(v.2.1.1,v.2.2.1)))

def survives (S : Finset (Var (V G) T)) :=
  ∀ v ∈ S, v.2 ≠ arc G (v.2.1.1,v.2.2.1) → ∀ j, v.1 = some j → v.2.1.1 = t j

def inflate (y : Moments X T) (S : Finset (Var (V G) T)) :=
  if survives G t S then y (takeOld G S) else 0

private theorem survives_insert [DecidableEq (Var (V G) T)] (i : Option T) (e : V G × V G)
    (S : Finset (Var (V G) T)) :
    survives G t (insert (i,e) S) ↔
      (e ≠ arc G (e.1.1,e.2.1) → ∀ j, i = some j → e.1.1 = t j) ∧ survives G t S := by
  simp only [survives,Finset.forall_mem_insert]

private theorem old_insert [DecidableEq (Var (V G) T)] (i : Option T) (e : V G × V G)
    (S : Finset (Var (V G) T)) (he : e = arc G (e.1.1,e.2.1)) :
    takeOld G (insert (i,e) S) = insert (i,(e.1.1,e.2.1)) (takeOld G S) := by
  unfold takeOld
  rw [filter_insert,ite_eq_left he,image_insert]

theorem any_eq [Fintype T] (a : Option (Var X T) → ℝ) :
    extendAny G t a = extendRow G t a := by
  funext v
  rcases v with _ | ⟨i,e⟩
  · rfl
  rw [extendAny,extendRow]
  split_ifs <;> rfl

theorem inflate_row (y : Moments X T) (S : Finset (Var (V G) T)) :
    positive (inflate G t y) S = if survives G t S then
      extendAny G t (positive y (takeOld G S)) else 0 := by
  funext v
  rcases v with _ | ⟨i,e⟩
  · by_cases h : survives G t S <;> simp [positive,inflate,h,extendAny]
  rw [positive,inflate,survives_insert]
  by_cases h : survives G t S
  · rw [ite_eq_left h,extendAny]
    by_cases he : e = arc G (e.1.1,e.2.1)
    · rw [ite_eq_left he,ite_eq_left ⟨fun hne => (hne he).elim,h⟩,positive]
      rw [old_insert]
      exact he
    · rw [ite_eq_right he]
      by_cases hj : ∀ j, i = some j → e.1.1 = t j
      · rw [ite_eq_left hj,ite_eq_left ⟨fun _ => hj,h⟩,positive]
        unfold takeOld
        rw [filter_insert,ite_eq_right he]
      · rw [ite_eq_right hj,ite_eq_right (fun a => hj (a.1 he))]
  · rw [ite_eq_right h,ite_eq_right (fun a => h a.2)]
    rfl

theorem inflate_unit (y : Moments X T) : inflate G t y ∅ = y ∅ := by
  simp [inflate,survives,takeOld]

theorem inflate_single (y : Moments X T) (e : X × X) :
    inflate G t y {(none,arc G e)} = y {(none,e)} := by
  rw [inflate,ite_eq_left (by simp [survives]),takeOld,filter_singleton,
    ite_eq_left (by rfl),image_singleton]
  rfl

end DirectedSteiner.Lower.Flow.Early

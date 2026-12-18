import DirectedSteiner.Lower.ResidualClause

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s : ℕ} (F : Formula s)

def restricted (a : Formula.Assignment s) (k : ℕ) : Formula s where
  size c := (clause F a k c).card
  width := residual_width F a k
  name v := (lit F a k v.1 v.2).val.1
  sign v := (lit F a k v.1 v.2).val.2

def answer (w : ℕ → Formula s → Bool) : ℕ → Formula.Assignment s
  | 0 => fun _ => 0
  | k+1 =>
    let a := answer w k
    if w k (restricted F a (k+1)) then a
    else fun i => if i.val = k then 1 else a i

def exactAnswer (_ : ℕ) (F : Formula s) := decide F.Sat

def queryAt (i : Fin (3*s)) :=
  restricted F (answer F exactAnswer i.val) (i.val+1)

private theorem splice_next {k : ℕ} (a b c : Formula.Assignment s)
    (h : ∀ i, i.val < k → c i = a i) (t : ∀ i, i.val = k → c i = b i) :
    splice c (k+1) b = splice a k b := by
  funext i
  by_cases hi : i.val < k
  · simp [splice,hi,Nat.lt_succ_of_lt hi,h i hi]
  by_cases he : i.val = k
  · simp [splice,he,t i he]
  simp [splice,hi,show ¬i.val < k+1 by omega]

theorem restricted_iff (a b : Formula.Assignment s) (k : ℕ) :
    (restricted F a k).Satisfies b ↔ F.Satisfies (splice a k b) := by
  exact forall_congr' fun c => residual_sat F a k b c

theorem reconstruct (hf : F.Sat) (w : ℕ → Formula s → Bool)
    (h : ∀ i : Fin (3*s), w i.val (queryAt F i) = decide (queryAt F i).Sat) :
    F.Satisfies (answer F w (3*s)) := by
  have same (k : ℕ) (hk : k ≤ 3*s) : answer F w k = answer F exactAnswer k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hw : w k (restricted F (answer F exactAnswer k) (k+1)) =
          exactAnswer k (restricted F (answer F exactAnswer k) (k+1)) :=
        h ⟨k,hk⟩
      rw [answer,answer,ih (by omega)]
      simp only [hw]
  have extendible (k : ℕ) (hk : k ≤ 3*s) :
      (∀ i : Fin (3*s), k ≤ i.val → answer F exactAnswer k i = 0) ∧
      ∃ b, F.Satisfies (splice (answer F exactAnswer k) k b) := by
    induction k with
    | zero =>
      obtain ⟨b,hb⟩ := hf
      refine ⟨fun _ _ => rfl,b,?_⟩
      have he : splice (answer F exactAnswer 0) 0 b = b :=
        funext fun i => ite_eq_right (Nat.not_lt_zero i.val)
      rwa [he]
    | succ k ih =>
      obtain ⟨hz,b,hb⟩ := ih (by omega)
      let a := answer F exactAnswer k
      change F.Satisfies (splice a k b) at hb
      rw [answer]
      by_cases hs : (restricted F a (k+1)).Sat
      · have hyes : exactAnswer k (restricted F a (k+1)) = true := decide_eq_true hs
        simp only [show answer F exactAnswer k = a from rfl,hyes,ite_true]
        obtain ⟨c,hc⟩ := hs
        exact ⟨fun i hi => hz i (by omega),c,(restricted_iff F a c (k+1)).mp hc⟩
      have hno : exactAnswer k (restricted F a (k+1)) = false := decide_eq_false hs
      simp only [show answer F exactAnswer k = a from rfl,hno,Bool.false_eq_true,ite_false]
      have hbit (i : Fin (3*s)) (hi : i.val = k) : b i = 1 := by
        have bits : ∀ v : Bit, v = 0 ∨ v = 1 := by decide
        rcases bits (b i) with h₀|h₁
        · exfalso
          refine hs ⟨b,(restricted_iff F a b (k+1)).mpr ?_⟩
          have he : splice a (k+1) b = splice a k b := by
            apply splice_next a b a (fun _ _ => rfl)
            intro j hj
            have hji : j = i := Fin.ext (hj.trans hi.symm)
            subst j
            exact (hz i hi.ge).trans h₀.symm
          rwa [he]
        exact h₁
      refine ⟨?_,b,?_⟩
      · intro i hi
        rw [ite_eq_right (by omega : i.val ≠ k)]
        exact hz i (by omega)
      · let c : Formula.Assignment s := fun i => if i.val = k then 1 else a i
        have he : splice c (k+1) b = splice a k b := by
          apply splice_next
          · intro i hi
            exact ite_eq_right (ne_of_lt hi)
          · intro i hi
            simp [c,hi,hbit i hi]
        rwa [he]
  rw [same _ le_rfl]
  obtain ⟨b,hb⟩ := (extendible (3*s) le_rfl).2
  have hsplice : splice (answer F exactAnswer (3*s)) (3*s) b = answer F exactAnswer (3*s) :=
    funext fun i => ite_eq_left i.isLt
  rwa [hsplice] at hb

end DirectedSteiner.SAT.Decide

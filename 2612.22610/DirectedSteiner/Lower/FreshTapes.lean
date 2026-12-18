import DirectedSteiner.Lower.Majority

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {s : ℕ}

abbrev Coins (s : ℕ) (Ω : Type) := Fin (3*s) → Fin (repeats s) → Ω

def vote (d : Ω → Bool) (w : Fin (repeats s) → Ω) :=
  decide (repeats s < 2*(univ.filter (fun i => d (w i) = true)).card)

private theorem count_mono {I : Type} [Fintype I] {p q : I → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ i, p i → q i) :
    (univ.filter p).card ≤ (univ.filter q).card :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩

omit [Fintype Ω] [Nonempty Ω] in
private theorem wrong_vote (d : Ω → Bool) (b : Bool) (w : Fin (repeats s) → Ω)
    (h : vote (s:=s) d w ≠ b) : fail (repeats s) (fun r => d r = b) w := by
  unfold fail
  unfold vote at h
  cases b with
  | false =>
    have hle : repeats s ≤ 2 * (univ.filter fun i => d (w i) = true).card :=
      le_of_not_ge (fun hle => h (decide_eq_false (not_lt.mpr hle)))
    apply hle.trans
    apply Nat.mul_le_mul_left
    refine @count_mono (Fin (repeats s)) inferInstance _ _ ?_ ?_ ?_
    intro i hi
    simp [hi]
  | true =>
    have hc := card_filter_add_card_filter_not (s:=univ) (fun i => d (w i) = true)
    rw [card_univ,Fintype.card_fin] at hc
    have hn : ¬ repeats s < 2 * (univ.filter fun i => d (w i) = true).card :=
      fun he => h (decide_eq_true he)
    have hle : repeats s ≤ 2 * (univ.filter fun i => ¬d (w i) = true).card := by omega
    apply hle.trans
    apply Nat.mul_le_mul_left
    refine @count_mono (Fin (repeats s)) inferInstance _ _ ?_ ?_ ?_
    exact fun _ hi => hi

omit [Nonempty Ω] in
private theorem tape_count (i : Fin (3*s)) (A : Finset (Fin (repeats s) → Ω))
    (hA : 12*s*A.card ≤ Fintype.card (Fin (repeats s) → Ω)) :
    12*s*(Fintype.piFinset (fun j : Fin (3*s) => if i = j then A else univ)).card ≤
      Fintype.card (Coins s Ω) := by
  let B := Fin (repeats s) → Ω
  let E := fun j : Fin (3*s) => if i = j then A else univ
  have he : ∏ j ∈ univ.erase i, (E j).card = ∏ _j ∈ univ.erase i, Fintype.card B := by
    apply prod_congr rfl
    intro j hj
    simp [E,Ne.symm (mem_erase.mp hj).1,B]
  change 12*s*(Fintype.piFinset E).card ≤ Fintype.card (∀ _ : Fin (3*s), B)
  rw [Fintype.card_piFinset,Fintype.card_pi,← mul_prod_erase _ (fun j => (E j).card)
    (mem_univ i),he,← mul_prod_erase _ (fun _ => Fintype.card B) (mem_univ i),← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [show E i = A by simp [E]]
  exact hA

theorem many_votes (hs : 0 < s) (d : Fin (3*s) → Ω → Bool) (truth : Fin (3*s) → Bool)
    (h : ∀ i, Tradeoff.Often (fun r => d i r = truth i)) :
    3*Fintype.card (Coins s Ω) ≤
      4*(univ.filter (fun w : Coins s Ω => ∀ i, vote (s:=s) (d i) (w i) = truth i)).card := by
  let bad := fun i => univ.filter (fail (repeats s) (fun r => d i r = truth i))
  let event := fun i => Fintype.piFinset (fun j : Fin (3*s) =>
    if i = j then bad i else univ)
  let correct := fun w : Coins s Ω => ∀ i, vote (s:=s) (d i) (w i) = truth i
  have hsub : univ.filter (fun w => ¬ correct w) ⊆ univ.biUnion event := by
    intro w hw
    obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact mem_filter.mpr ⟨mem_univ _,wrong_vote _ _ _ hi⟩
    · rw [ite_eq_right he]
      exact mem_univ _
  have hcount : 12*s*(univ.filter fun w => ¬ correct w).card ≤
      3*s*Fintype.card (Coins s Ω) := by
    calc
      _ ≤ 12*s*∑ i, (event i).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ i, 12*s*(event i).card := mul_sum _ _ _
      _ ≤ ∑ _ : Fin (3*s), Fintype.card (Coins s Ω) :=
        sum_le_sum fun i _ => tape_count i (bad i) (amplify _ (h i) hs)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have hsmall : 4*(univ.filter fun w => ¬ correct w).card ≤ Fintype.card (Coins s Ω) := by
    apply Nat.le_of_mul_le_mul_left (c:=3*s) _ (by omega)
    rw [← mul_assoc,show 3*s*4 = 12*s by omega]
    exact hcount
  have hsplit := card_filter_add_card_filter_not (s:=univ) correct
  rw [card_univ] at hsplit
  change 3*Fintype.card (Coins s Ω) ≤ 4*(univ.filter correct).card
  omega

end DirectedSteiner.SAT.Decide

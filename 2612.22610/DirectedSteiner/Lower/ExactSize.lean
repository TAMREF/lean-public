import DirectedSteiner.Reopt.Threshold

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt.Exact
open Protocol Frame

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Nonempty W] [Fintype C] [Nonempty C]
variable [Fintype Z] [Nonempty Z] [Fintype B] [∀ i, Fintype (V i)]

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem stage_card {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] :
    Fintype.card (Stage X Y J) ≤ Fintype.card X + (Fintype.card Y + Fintype.card J) := by
  let f : X ⊕ Y ⊕ J → Stage X Y J := Sum.elim Stage.state (Sum.elim Stage.pay Stage.port)
  have hf : Function.Surjective f := by
    rintro (x|y|j)
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr (.inl y),rfl⟩
    · exact ⟨.inr (.inr j),rfl⟩
  simpa only [Fintype.card_sum] using Fintype.card_le_of_surjective f hf

private theorem step_card {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] :
    Fintype.card (StepIn X Y J) ≤ 1 + (Fintype.card X + (Fintype.card Y + Fintype.card J)) := by
  let f : Unit ⊕ X ⊕ Y ⊕ J → StepIn X Y J :=
    Sum.elim (fun _ => .start) (Sum.elim StepIn.pay (Sum.elim StepIn.code StepIn.port))
  have hf : Function.Surjective f := by
    rintro (_|x|y|j)
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr (.inl x),rfl⟩
    · exact ⟨.inr (.inr (.inl y)),rfl⟩
    · exact ⟨.inr (.inr (.inr j)),rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_le_of_surjective f hf

private theorem bounded_sum {I : Type} [Fintype I] {f : I → ℕ} {m n : ℕ}
    (hm : Fintype.card I ≤ m) (hn : ∀ i, f i ≤ n) :
    ∑ i, f i ≤ m * n := by
  apply (sum_le_card_nsmul univ f n (fun i _ => hn i)).trans
  rw [card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hm

private theorem prefix_count {X : Type} [Fintype X] [Nonempty X] {h n N : ℕ}
    (hx : Fintype.card X ^ h ≤ N) (hn : n ≤ h) :
    Fintype.card (Fin n → X) ≤ N := by
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.pow_le_pow_right Fintype.card_pos hn).trans hx

private theorem states_count {X : Type} [Fintype X] [Nonempty X] {h N : ℕ}
    (hx : Fintype.card X ^ h ≤ N) (hu : h ≤ N) :
    Fintype.card (State h X) ≤ (N+1)*N := by
  simp only [State,Fintype.card_sigma]
  exact bounded_sum (by rw [Fintype.card_fin]; omega)
    (fun i => prefix_count hx (Nat.le_of_lt_succ i.isLt))

private theorem total_size {N : ℕ} (hn : 4 ≤ N) :
    expandedSize N (2*N+2) (N^7) N ≤ N^40 := by
  have hp : 0 < N := by omega
  have bound (i : ℕ) (hi : i ≤ 24) : N^i ≤ N^24 := Nat.pow_le_pow_right hp hi
  calc
    _ ≤ 256*N^24 := by
      unfold expandedSize
      ring_nf
      have := bound 7 (by decide)
      have := bound 8 (by decide)
      have := bound 9 (by decide)
      have := bound 10 (by decide)
      have := bound 14 (by decide)
      have := bound 15 (by decide)
      have := bound 16 (by decide)
      have := bound 17 (by decide)
      have := bound 23 (by decide)
      omega
    _ ≤ N^4 * N^24 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 4)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hp (by decide)

theorem exact_size (R : Reader P) {N Γ : ℕ} (hn : 4 ≤ N) (hh : 0 < h) (hu : h ≤ N)
    (hw : Fintype.card W ^ h ≤ N) (hz : Fintype.card Z ^ h ≤ N)
    (hc : Fintype.card C ≤ N) (hb : Fintype.card B ≤ N)
    (hv : ∀ i, Fintype.card (V i) ≤ N) (hg : Γ ≤ N) :
    (layout R).footprint ≤ N^7 ∧
    Fintype.card (Ends P) ≤ Fintype.card W ^ h * (Fintype.card C + Fintype.card C * (Fintype.card B + 1)) ∧
    Fintype.card ((layout R).Network Γ) ≤ N^40 := by
  have hrep : Fintype.card (Reply P) ≤ Fintype.card C * Fintype.card B := by
    simp only [Reply,Fintype.card_sigma]
    exact bounded_sum le_rfl (fun _ => Fintype.card_subtype_le _)
  have hports : ports P ≤ Fintype.card C * (Fintype.card B + 1) := by
    have : 0 < Fintype.card C := Fintype.card_pos
    rw [ports,mul_add,mul_one]
    omega
  have hports' : ports P ≤ N * (N + 1) := hports.trans (by gcongr)
  have hends : Fintype.card (Ends P) ≤ Fintype.card W ^ h *
      (Fintype.card C + Fintype.card C * (Fintype.card B + 1)) := by
    rw [terminals]
    gcongr
  have hsum : Fintype.card (Ends P) ≤ N * (N+N*(N+1)) := by
    rw [terminals]
    gcongr
  have hport (X : Type) [Fintype X] (hx : Fintype.card X ^ h ≤ N) :
      Fintype.card (Port P X) ≤ N * (N * (N+1)) := by
    simp only [Port,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul hx hports'
  have hinit : Fintype.card (Initial h W) ≤ N*N := by
    simp only [Initial,Fintype.card_sigma]
    exact bounded_sum (by rw [Fintype.card_fin]; exact hu)
      (fun i => prefix_count hw i.isLt.le)
  have hdec : Fintype.card (Decision V Z) ≤ N*(N*N) := by
    simp only [Decision,Fintype.card_sigma]
    apply bounded_sum (by rw [Fintype.card_fin]; exact hu)
    intro i
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (prefix_count hz i.isLt.le) (hv i)
  have hZ : Fintype.card Z ≤ N := by
    simpa only [pow_one] using (Nat.pow_le_pow_right
      (show 0 < Fintype.card Z from Fintype.card_pos) (show 1 ≤ h from hh)).trans hz
  have hallow : Fintype.card (Allowed P) ≤ N*(N*N)*N := by
    simp only [Allowed,Fintype.card_sigma]
    exact bounded_sum hdec (fun _ => (Fintype.card_subtype_le _).trans hZ)
  have hgiven : Fintype.card (Given P) ≤ (N+1)*N + (N*N + N*(N*(N+1))) :=
    stage_card.trans (Nat.add_le_add (states_count hw hu) (Nat.add_le_add hinit (hport W hw)))
  have hactual : Fintype.card (Actual P) ≤ (N+1)*N + (N*(N*N) + N*(N*(N+1))) :=
    stage_card.trans (Nat.add_le_add (states_count hz hu) (Nat.add_le_add hdec (hport Z hz)))
  have hroute : Fintype.card (Route P) ≤ 1 + (N*(N*N) + (N*(N*N)*N + N*(N*(N+1)))) :=
    step_card.trans (Nat.add_le_add_left
      (Nat.add_le_add hdec (Nat.add_le_add hallow (hport Z hz))) 1)
  have hlast : Fintype.card (Last P) ≤ N*(N*N) + N*(N*(N+1)) := by
    simp only [Last,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.add_le_add (Nat.mul_le_mul hz (hrep.trans (Nat.mul_le_mul hc hb))) (Nat.mul_le_mul hz hports')
  have hfoot : (layout R).footprint ≤ N^7 := by
    unfold Frame.footprint
    apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hgiven hactual) hroute) hsum) hlast) 1).trans
    have hp : 0 < N := by omega
    calc
      _ ≤ 64*N^4 := by
        ring_nf
        have h1 : N ≤ N^4 := by simpa using (Nat.pow_le_pow_right hp (show 1 ≤ 4 by decide))
        have h2 : N^2 ≤ N^4 := Nat.pow_le_pow_right hp (by decide)
        have h3 : N^3 ≤ N^4 := Nat.pow_le_pow_right hp (by decide)
        omega
      _ ≤ N^3 * N^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
      _ = _ := by rw [← pow_add]
  refine ⟨hfoot,hends,?_⟩
  have ht : ∀ i, (layout R).toll i ≤ N := by
    intro i
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      change price h W i ≤ N
      unfold price
      split
      · exact (Nat.pow_le_pow_right Fintype.card_pos (by omega : h-1-i/2 ≤ h)).trans hw
      · exact Nat.zero_le _
  have hd : (layout R).depth ≤ 2*N+2 := by change 2*h+2 ≤ _; omega
  exact ((layout R).size Γ N ht).trans
    ((expandedSize_mono hg hd hfoot le_rfl).trans (total_size hn))

end DirectedSteiner.Reopt.Exact

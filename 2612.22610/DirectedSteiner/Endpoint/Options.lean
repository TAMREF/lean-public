import DirectedSteiner.Endpoint.Menu

/-! Count alternatives separately from their sizes. Copying a previous system at every unfinished branch multiplies its size by at most 2^s per alternative. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type}

theorem uniform_sum {I : Type} (A : Finset I) (f : I → ℕ) {n : ℕ} (h : ∀ a ∈ A, f a ≤ n) :
    ∑ a ∈ A, f a ≤ A.card * n :=
  (sum_le_sum h).trans_eq (by rw [sum_const,smul_eq_mul])

theorem menu_size {F : Finset (System V)} {n : ℕ} (h : ∀ a ∈ F, a.size+1 ≤ n) :
    (System.menu F).size + 1 ≤ 2 + F.card * n := by
  have hh : ∀ L : List (System V), (∀ a ∈ L, a.size+1 ≤ n) →
      (System.listChoice L).size + 1 ≤ 2 + L.length * n := by
    intro L hl
    induction L with
    | nil => simp [System.listChoice,System.size]
    | cons a L ih =>
      have ha := hl a List.mem_cons_self
      have hi := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      rw [System.listChoice,System.size,List.length_cons,Nat.succ_mul]
      omega
  simpa [System.menu] using hh F.toList (fun a ha => h a (mem_toList.mp ha))

def fan (n d : ℕ) := 2+n+n*2^d
theorem fan_two (n d : ℕ) : 2 ≤ fan n d := by unfold fan; omega

variable [Fintype V] {v : V} {Y : Finset V} {d s : ℕ}

theorem edges_card (v : V) (Y : Finset V) : (edges v Y).card ≤ Fintype.card V :=
  card_image_le.trans ((card_filter_le ..).trans_eq card_univ)

theorem option_count (sub : Sub V) (h : Y.card+s ≤ d) :
    (options sub s v Y).card ≤ fan (Fintype.card V) d ^ (2^s-1) := by
  let n := Fintype.card V
  let B := fan n d
  induction s generalizing v Y with
  | zero => simp [options]
  | succ s ih =>
    let X := B^(2^s-1)
    have hp : 1 ≤ X*X := by
      have hb : 0 < B := (show 0 < 2 by decide).trans_le (fan_two n d)
      exact Nat.one_le_iff_ne_zero.mpr (by unfold X; positivity)
    rw [options]
    apply (card_union_le ..).trans
    apply le_trans _ (show n + n * (2^d * (X*X)) ≤ B^(2^(s+1)-1) by
      have hs : 0 < (2:ℕ)^s := by positivity
      rw [show 2^(s+1)-1 = (2^s-1)+(2^s-1)+1 by rw [pow_succ]; omega,
        pow_succ',pow_add]
      change n + n * (2^d * (X*X)) ≤ (2+n+n*2^d)*(X*X)
      rw [add_mul,← mul_assoc]
      exact add_le_add ((Nat.le_mul_of_pos_right _ hp).trans
        (Nat.mul_le_mul_right _ (by omega))) le_rfl)
    apply add_le_add (edges_card ..)
    apply card_biUnion_le.trans
    rw [show n = (univ : Finset V).card from card_univ.symm]
    apply uniform_sum
    intro z _
    apply card_biUnion_le.trans
    apply (uniform_sum _ _ (n:=X*X) ?_).trans
    · rw [card_powerset]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    intro W hW
    have hl := card_le_card (mem_powerset.mp hW)
    have hx := card_insert_le z W
    have hy : (Y \ W).card ≤ Y.card := card_le_card sdiff_subset
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (ih (by omega)) (ih (by omega))

theorem option_size {sub : Sub V} {N : ℕ} (hn : 2 ≤ N)
    (h : ∀ x W, W.card ≤ Y.card+s → (sub x W).size+1 ≤ N)
    {E : System V} (he : E ∈ options sub s v Y) : E.size+1 ≤ 2^s*N := by
  induction s generalizing v Y E with
  | zero =>
    rw [options,mem_singleton] at he
    rw [he,pow_zero,one_mul]
    exact h v Y (by omega)
  | succ s ih =>
    rcases option_cases.mp he with he|⟨z,W,hW,a,ha,b,hb,rfl⟩
    · obtain ⟨w,_,rfl⟩ := in_edges.mp he
      exact hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hl := card_le_card (mem_powerset.mp hW)
    have hx := card_insert_le z W
    have hy : (Y \ W).card ≤ Y.card := card_le_card sdiff_subset
    have hu := ih (Y:=insert z W) (fun x U hu => h x U (by omega)) ha
    have hv := ih (Y:=Y \ W) (fun x U hu => h x U (by omega)) hb
    rw [System.size,pow_succ',mul_assoc]
    omega

end DirectedSteiner.Rounding.Endpoint

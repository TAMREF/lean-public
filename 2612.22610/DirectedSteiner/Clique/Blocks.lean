import DirectedSteiner.Clique.Names
import DirectedSteiner.Powers

/-! Independence across blocks and the exponential moment bound.
A block has at most one perfect setting and none at a sampled conflict. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique.Blocks


variable {w q : ℕ} {A B : Type} [Fintype A] [Fintype B]

def sigma (q : ℕ) := two (-((q:ℝ)+5))

theorem sigma_pos (q : ℕ) : 0 < sigma q := two_pos _

theorem price (q : ℕ) : (2:ℝ)^q * sigma q = 1/32 := by
  rw [sigma,← two_nat,← two_add,show (q:ℝ) + -((q:ℝ)+5) = -5 by ring,two_neg,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,two_nat]
  norm_num

theorem quarter : (25:ℝ)/32 ≤ two (-(1:ℝ)/4) := by
  by_contra! h
  have hs := pow_lt_pow_left₀ h (two_nonneg _) (show 4 ≠ 0 by decide)
  rw [two_pow,show (-(1:ℝ)/4)*((4:ℕ):ℝ) = -1 by norm_num,two_neg,two_one] at hs
  norm_num at hs

variable (ok : Fin w → A → B → Prop)

def bad (i : Fin w) (t : A) (a : B) : ℕ := if ok i t a then 0 else 1

def mistakes (c : Fin w → A) (b : Fin w → B) := ∑ i, bad ok i (c i) (b i)

def moment (q : ℕ) (i : Fin w) (t : A) (a : B) := sigma q ^ bad ok i t a

def blockSum (q : ℕ) (i : Fin w) := ∑ t, ∑ a, moment ok q i t a

theorem factorize (q : ℕ) :
    ∑ c : Fin w → A, ∑ b : Fin w → B, sigma q ^ mistakes ok c b =
      ∏ i, blockSum ok q i := by
  unfold blockSum
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro c _
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun b _ => (prod_pow_eq_pow_sum _ _ _).symm

variable (conflict : Fin w → A → Prop)

structure Conditions : Prop where
  unique : ∀ i t b b', ok i t b → ok i t b' → b = b'
  disagree : ∀ i t, conflict i t → ∀ b, ¬ok i t b
  distance : w * Fintype.card A ≤ 4 * ∑ i, (univ.filter (conflict i)).card

variable {conflict ok}

theorem one_entry (H : Conditions ok conflict) (hb : Fintype.card B = 2^q) (i : Fin w) (t : A) :
    (∑ a, moment ok q i t a) + (if conflict i t then 1 else 0) ≤ 1 + 1/32 := by
  have hp : ∑ _ : B, sigma q = 1/32 := by
    rw [sum_const,card_univ,nsmul_eq_mul,hb,Nat.cast_pow,Nat.cast_ofNat,price]
  have hl (a : B) : moment ok q i t a ≤ (if ok i t a then 1 else 0) + sigma q := by
    unfold moment bad
    split
    · rw [pow_zero]; exact le_add_of_nonneg_right (sigma_pos q).le
    · rw [pow_one,zero_add]
  have hc := sum_le_sum (s:=univ) (fun a _ => hl a)
  rw [sum_add_distrib,hp,sum_boole] at hc
  have h1 : (((univ.filter (ok i t)).card:ℝ)) + (if conflict i t then 1 else 0) ≤ 1 := by
    split
    · rename_i hm
      have hz : univ.filter (ok i t) = ∅ := filter_eq_empty_iff.mpr fun b _ => H.disagree i t hm b
      rw [hz,card_empty,Nat.cast_zero,zero_add]
    · rw [add_zero]
      exact Nat.cast_le_one.mpr (card_le_one.mpr fun b h b' h' =>
        H.unique i t b b' (mem_filter.mp h).2 (mem_filter.mp h').2)
  linarith only [hc,h1]

theorem total (H : Conditions ok conflict) (hb : Fintype.card B = 2^q) :
    ∑ i, blockSum ok q i ≤ (Fintype.card (Fin w):ℝ) * (Fintype.card A * (25/32:ℝ)) := by
  have h (i : Fin w) :
      blockSum ok q i + ((univ.filter (conflict i)).card:ℝ) ≤ Fintype.card A * (1+1/32:ℝ) := by
    have hm := sum_le_sum (s:=univ) (fun t _ => one_entry H hb i t)
    rw [sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul] at hm
    exact hm
  have he := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,← Nat.cast_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at he
  have hd : (w:ℝ)*Fintype.card A ≤ 4*((∑ i, (univ.filter (conflict i)).card:ℕ):ℝ) :=
    by exact_mod_cast H.distance
  rw [Fintype.card_fin]
  linarith only [hd,he]

theorem weighted [Nonempty A] (H : Conditions ok conflict) (hb : Fintype.card B = 2^q) :
    ∑ c : Fin w → A, ∑ b : Fin w → B, sigma q ^ mistakes ok c b ≤
      (Fintype.card (Fin w → A):ℝ) * two (-(w:ℝ)/4) := by
  rw [factorize]
  have hn (i : Fin w) : 0 ≤ blockSum ok q i :=
    sum_nonneg fun t _ => sum_nonneg fun a _ => pow_nonneg (sigma_pos _).le _
  apply (product_mean _ hn (by positivity) (total H hb)).trans
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := pow_le_pow_left₀ (by norm_num) quarter w
  rw [two_pow,show (-(1:ℝ)/4)*w = -(w:ℝ)/4 by ring] at he
  exact he

end DirectedSteiner.Clique.Blocks

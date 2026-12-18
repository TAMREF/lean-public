import GroupSteiner.RecursiveSearch.Records

/-! Enumerating all records and the geometric grid of guesses. The list
generator is only used below the large-graph cutoff. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {α V G E : Type*} {h : ℕ} {P : Params} {D : DAG V E}

def lists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((S ×ˢ lists S n).image (fun p => p.1::p.2))

theorem lists_mem {S : Finset α} {n : ℕ} {l : List α} (hl : l.length ≤ n)
    (hs : ∀ x ∈ l, x ∈ S) : l ∈ lists S n := by
  induction n generalizing l with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [he,lists]
  | succ n ih =>
    cases l with
    | nil => simp [lists]
    | cons x l =>
      rw [lists]
      exact mem_insert_of_mem (mem_image.mpr ⟨(x,l),mem_product.mpr
        ⟨hs _ List.mem_cons_self,ih (Nat.le_of_succ_le_succ hl)
          (fun i hi => hs _ (List.mem_cons_of_mem _ hi))⟩,rfl⟩)

theorem lists_count (S : Finset α) (n : ℕ) : (lists S n).card ≤ (S.card+1)^n := by
  induction n with
  | zero => simp [lists]
  | succ n ih =>
    rw [lists,pow_succ']
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le _).trans
    rw [card_product,add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

variable [Fintype E]

def options (P : Params) (E : Type*) [Fintype E] : Finset (E × ℕ) :=
  univ ×ˢ range (P.Q+P.r+1)

def records (P : Params) (D : DAG V E) : Finset (Plan E) :=
  (lists (options P E) P.r).filter (Valid P D)

theorem records_valid {l : Plan E} (h : l ∈ records P D) : Valid P D l :=
  (mem_filter.mp h).2

theorem mem_records (bd : D.Bounds P h) {l : Plan E} (v : Valid P D l) :
    l ∈ records P D := by
  have hl := bd.short v.path
  rw [List.length_map] at hl
  refine mem_filter.mpr ⟨lists_mem hl ?_,v⟩
  intro z hz
  have hb : z.2 ≤ waits l := List.single_le_sum
    (fun _ _ => Nat.zero_le _) z.2 (List.mem_map_of_mem (f:=Prod.snd) hz)
  exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (hb.trans v.total))⟩

theorem options_bound (bd : D.Bounds P h) :
    (options P E).card + 1 ≤ 2^(67*h) := by
  have hp := P.hp.trans bd.lower
  have hl : P.Q+P.r+1 ≤ 2^(34*h) := by
    apply le_trans _ (P.T_bound bd.lower)
    have := P.two_r_le_Q
    unfold Params.T
    omega
  rw [options,card_product,card_univ,card_range]
  have hm := Nat.mul_le_mul bd.arcs hl
  rw [← pow_add] at hm
  have hi : 0 < 2^(32*h+34*h) := by positivity
  calc
    _ ≤ 2^(32*h+34*h+1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

def passes (P : Params) := 101 * P.b + 1

theorem records_count (bd : D.Bounds P h) (small : h < P.q) :
    (records P D).card < 2^passes P := by
  have hr : h * P.r ≤ P.q * (P.q+2) :=
    Nat.mul_le_mul_right _ small.le
  have hb : 67*h * P.r ≤ 101*P.b := by
    have hq := P.q_ge
    unfold Params.b
    nlinarith
  calc
    _ ≤ _ := card_filter_le _ _
    _ ≤ _ := lists_count _ _
    _ ≤ (2^(67*h))^P.r := Nat.pow_le_pow_left (options_bound bd) _
    _ = 2^(67*h*P.r) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hb)

def guesses (P : Params) (k : ℕ) :=
  (((range (2*P.L)) ×ˢ range (Nat.log 2 k + 1)).image
    fun z => (z.1+1) * 2^z.2).filter (· ≤ k)

theorem guess_bounds {k u : ℕ} (h : u ∈ guesses P k) : 0 < u ∧ u ≤ k := by
  obtain ⟨hm,hk⟩ := mem_filter.mp h
  obtain ⟨⟨a,j⟩,_,rfl⟩ := mem_image.mp hm
  exact ⟨by dsimp; positivity,hk⟩

theorem guesses_count (P : Params) (k : ℕ) :
    (guesses P k).card ≤ 2 * P.L * (Nat.log 2 k + 1) := by
  unfold guesses
  apply (card_filter_le _ _).trans
  simpa only [card_product,card_range] using
    (card_image_le (s:=range (2*P.L) ×ˢ range (Nat.log 2 k + 1))
      (f:=fun z => (z.1+1) * 2^z.2))

theorem good_guess {n k x : ℕ} (hn : 0 < n) (hk : n ≤ k) (hx : x ≤ P.L) :
    ∃ U ∈ guesses P k, U ≤ n ∧ x*n ≤ (x+1)*U := by
  let c := 27+2*P.p
  let j := Nat.log 2 n - c
  let d := 2^j
  have hd : 0 < d := pow_pos (by decide) _
  have he : P.L = 2^c := P.L_pow
  have hj : j ≤ Nat.log 2 n := Nat.sub_le _ _
  have hsmall : d ≤ n := Nat.pow_le_of_le_log hn.ne' hj
  have hl : n < 2 * P.L * d := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    apply hh.trans_le
    rw [he,show 2 * 2^c * d = 2^(c+1+j) by rw [pow_add _ (c+1),pow_succ']]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
  have ht : 0 < n/d := Nat.div_pos hsmall hd
  have hbig := (Nat.div_lt_iff_lt_mul hd).mpr hl
  have hu : n/d*d ≤ n := Nat.div_mul_le_self _ _
  refine ⟨n/d*d,mem_filter.mpr ⟨mem_image.mpr ⟨(n/d-1,j),mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr
      (Nat.lt_succ_of_le (hj.trans (Nat.log_mono_right hk)))⟩,?_⟩,hu.trans hk⟩,hu,?_⟩
  · change (n/d-1+1)*d = _
    rw [Nat.sub_add_cancel ht]
  · by_cases hz : j = 0
    · have he' : d = 1 := by simp [d,hz]
      simpa [he'] using Nat.mul_le_mul_right n (Nat.le_succ x)
    have hh : P.L * d ≤ n := by
      rw [he,show d = 2^j from rfl,← pow_add]
      apply Nat.pow_le_of_le_log hn.ne'
      dsimp [j] at *
      omega
    have hu' : x*d ≤ n/d*d :=
      Nat.mul_le_mul_right _ (hx.trans ((Nat.le_div_iff_mul_le hd).mpr hh))
    have hc : n ≤ n/d*d+d := by
      have ha := Nat.div_add_mod n d
      rw [Nat.mul_comm d] at ha
      have hm := Nat.mod_lt n hd
      omega
    linarith only [hu',Nat.mul_le_mul_left x hc]

end GroupSteiner.Search

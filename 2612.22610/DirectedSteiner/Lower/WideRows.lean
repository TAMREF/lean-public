import DirectedSteiner.Models.Sparse

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity.Wide

abbrev Row (p b : ℕ) := Fin p × Fin b
abbrev Var (a q : ℕ) := Fin (4*a*q)
abbrev Draw (p b a q : ℕ) := Row p b × Fin (4*a) → Var a q

variable {p b a q k : ℕ}
def neighbors (π : Draw p b a q) (T : Finset (Row p b)) :=
  (T ×ˢ (univ : Finset (Fin (4*a)))).image π

def rows (π : Draw p b a q) (r : Row p b) : Bits (Var a q) :=
  fun v => ∑ i : Fin (4*a), if π (r,i) = v then 1 else 0

set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem choose_bound (n j : ℕ) (hj : 0 < j) :
    (n.choose j : ℝ) ≤ (3 * n / (j:ℝ))^j := by
  have h : (j:ℝ)^j / j.factorial ≤ (3 : ℝ)^j := by
    apply (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) j).trans
    rw [← mul_one (j:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ ≤ (n:ℝ)^j / j.factorial := Nat.choose_le_pow_div _ _
    _ = ((j:ℝ)^j / j.factorial) * ((n:ℝ)/j)^j := by
      rw [div_pow]
      have hx : (j:ℝ)^j ≠ 0 := by positivity
      field_simp
    _ ≤ (3:ℝ)^j * ((n:ℝ)/j)^j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← mul_pow,← mul_div_assoc]

private theorem series_bound (n : ℕ) :
    ∑ j ∈ range n, (1/4 : ℝ)^(j+1) < 1 := by
  have h := geom_sum_mul (1/4 : ℝ) (n+1)
  rw [sum_range_succ'] at h
  linarith [show 0 ≤ (1/4:ℝ)^(n+1) by positivity]

private theorem union_bound {α β : Type} [DecidableEq β] (S : Finset α) (F : α → Finset β)
    {c : ℝ} (h : ∀ i ∈ S, ((F i).card:ℝ) ≤ c) :
    ((S.biUnion F).card:ℝ) ≤ S.card * c := by
  calc
    _ ≤ ((∑ i ∈ S, (F i).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _i ∈ S, c := by rw [Nat.cast_sum]; exact sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]


private theorem partial_count {R V : Type} [Fintype R] [Fintype V] [DecidableEq R] [DecidableEq V]
    (S : Finset V) (hV : 0 < Fintype.card V) (U : Finset R) :
    ((univ.filter fun π : R → V => ∀ j ∈ U, π j ∈ S).card : ℝ) ≤
      (Fintype.card (R → V) : ℝ) * ((S.card : ℝ) / Fintype.card V)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    let good (W : Finset R) := univ.filter fun π : R → V => ∀ j ∈ W, π j ∈ S
    let send (z : (R → V) × V) := (Function.update z.1 i z.2,z.1 i)
    have invol : Function.Involutive send := by
      rintro ⟨π,y⟩
      simp [send]
    have hmap : Set.MapsTo send ↑(good (insert i U) ×ˢ (univ : Finset V))
        ↑(good U ×ˢ S) := by
      rintro ⟨π,y⟩ hm
      have hπ := (mem_filter.mp (mem_product.mp hm).1).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hπ i (mem_insert_self ..)⟩
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa only [send,Function.update_of_ne hji] using hπ j (mem_insert_of_mem hj)
    have hnat := card_le_card_of_injOn send hmap invol.injective.injOn
    rw [card_product,card_product,card_univ] at hnat
    have h : ((good (insert i U)).card:ℝ) * Fintype.card V ≤
        (good U).card * (S.card:ℝ) := by exact_mod_cast hnat
    rw [card_insert_of_notMem hi,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h

private theorem containment (T : Finset (Row p b)) (S : Finset (Var a q)) (ha : 0 < a)
    (hq : 0 < q) :
    ((univ.filter fun π : Draw p b a q => neighbors π T ⊆ S).card : ℝ) ≤
      (Fintype.card (Draw p b a q) : ℝ) * ((S.card : ℝ) / (4*a*q:ℕ))^(4*a*T.card) := by
  have h (π : Draw p b a q) : neighbors π T ⊆ S ↔
      ∀ z ∈ T ×ˢ (univ : Finset (Fin (4*a))), π z ∈ S := image_subset_iff
  simp_rw [h]
  have hv : 0 < Fintype.card (Var a q) := by rw [Fintype.card_fin]; positivity
  simpa only [card_product,card_univ,Fintype.card_fin,mul_comm T.card,Var,Draw] using
    partial_count S hv (T ×ˢ (univ : Finset (Fin (4*a))))

private theorem probability_bound {j : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hj : 0 < j) (hj' : j ≤ 2*k) (hfit : 4*(p*b)*(128*k)^a ≤ q^a) :
    ((p*b).choose j : ℝ) * ((4*a*q).choose (3*a*j) : ℝ) *
      ((↑(3*a*j:ℕ):ℝ)/(4*a*q:ℕ))^(4*a*j) ≤ (1/4:ℝ)^j := by
  have h₁ : ((p*b).choose j : ℝ) ≤ ((↑(p*b:ℕ):ℝ))^j := by
    exact_mod_cast Nat.choose_le_pow (p*b) j
  have h₂ : ((4*a*q).choose (3*a*j) : ℝ) ≤ (4*q/(j:ℝ))^(3*a*j) := by
    apply (choose_bound _ _ (by positivity)).trans_eq
    congr 1
    push_cast
    field_simp
  have h₃ : ((↑(3*a*j:ℕ):ℝ)/(4*a*q:ℕ))^(4*a*j) ≤ ((j:ℝ)/q)^(4*a*j) := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    field_simp
    norm_num
  apply (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans
  have hstep : (↑(p*b:ℕ):ℝ) * (64*j/q : ℝ)^a ≤ 1/4 := by
    have hn : 4*(p*b)*(64*j)^a ≤ q^a := by
      apply le_trans _ hfit
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),
      one_mul,mul_comm _ 4,← mul_assoc]
    exact_mod_cast hn
  have hid : (4*q/(j:ℝ))^3 * ((j:ℝ)/q)^4 = 64*j/q := by field_simp; ring
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hstep j)
  rw [← hid,mul_pow,mul_pow,← pow_mul,mul_pow,← pow_mul,← pow_mul]
  simp only [pow_mul,mul_assoc,le_refl]

private theorem support (π : Draw p b a q) (r : Row p b) :
    weight (rows π r) ≤ 4*a := by
  have h : (univ.filter fun v => rows π r v ≠ 0) ⊆
      univ.image (fun i : Fin (4*a) => π (r,i)) := by
    intro v hv
    by_contra hn
    apply (mem_filter.mp hv).2
    refine sum_eq_zero fun i _ => ?_
    exact ite_eq_right (fun h => hn (mem_image.mpr ⟨i,mem_univ _,h⟩))
  exact (card_le_card h).trans (card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin]))

private theorem unique_neighbors (π : Draw p b a q) (T : Finset (Row p b)) :
    2*(neighbors π T).card ≤ 4*a*T.card + weight (∑ r ∈ T, rows π r) := by
  let slots := T ×ˢ (univ : Finset (Fin (4*a)))
  let B (v : Var a q) := slots.filter fun z => π z = v
  let x := ∑ r ∈ T, rows π r
  have htotal : (∑ v, (B v).card) = 4*a*T.card := by
    simp only [B,card_filter]
    rw [sum_comm]
    simp [slots,mul_comm T.card]
  have hpos (v : Var a q) (hv : v ∈ neighbors π T) : 0 < (B v).card := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  have hone (v : Var a q) (h : (B v).card = 1) : x v ≠ 0 := by
    have he : x v = ∑ _i ∈ B v, (1:ZMod 2) := by
      simp only [x,Finset.sum_apply,rows,B,sum_filter,slots,sum_product]
    rw [he,sum_const,h,one_smul]
    exact one_ne_zero
  have hc (v : Var a q) (hv : v ∈ neighbors π T) :
      2 ≤ (B v).card + (if x v ≠ 0 then 1 else 0 : ℕ) := by
    have := hpos v hv
    by_cases he : (B v).card = 1
    · rw [ite_eq_left (hone v he),he]
    · omega
  calc
    _ = ∑ _v ∈ neighbors π T, (2:ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := (sum_le_sum hc).trans ((sum_le_sum_of_subset (subset_univ _)).trans_eq (by
      rw [sum_add_distrib,htotal,← card_filter]
      rfl))

theorem expanding (ha : 0 < a) (hq : 0 < q) (hk : 2*k ≤ q)
    (hfit : 4*(p*b)*(128*k)^a ≤ q^a) :
    ∃ π : Draw p b a q, ∀ T : Finset (Row p b), T.Nonempty →
      T.card ≤ 2*k → 3*a*T.card < (neighbors π T).card := by
  let m := 2*k
  let ts (j : ℕ) := (univ : Finset (Row p b)).powersetCard j
  let ss (j : ℕ) := (univ : Finset (Var a q)).powersetCard (3*a*j)
  let hit (T : Finset (Row p b)) (S : Finset (Var a q)) :=
    univ.filter fun π : Draw p b a q => neighbors π T ⊆ S
  let level (j : ℕ) := (ts j).biUnion (fun T => (ss j).biUnion (hit T))
  let D : ℝ := Fintype.card (Draw p b a q)
  let _ : Nonempty (Var a q) := ⟨⟨0, by positivity⟩⟩
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have level_le (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) :
      ((level j).card:ℝ) ≤ D * (1/4:ℝ)^j := by
    let r := 3*a*j
    have ht : (ts j).card = (p*b).choose j := by
      simp only [ts,Row,card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin]
    have hs : (ss j).card = (4*a*q).choose r := by
      simp only [ss,r,Var,card_powersetCard,card_univ,Fintype.card_fin]
    have hlevel (T : Finset (Row p b)) (hT : T ∈ ts j) :
        (((ss j).biUnion (hit T)).card : ℝ) ≤ (ss j).card * (D * ((r:ℝ)/(4*a*q:ℕ))^(4*a*j)) := by
      refine union_bound (ss j) (hit T) ?_
      intro S hS
      have et : T.card = j := (mem_powersetCard.mp hT).2
      have es : S.card = r := (mem_powersetCard.mp hS).2
      simpa only [et,es] using containment T S ha hq
    refine (union_bound (ts j) (fun T => (ss j).biUnion (hit T)) hlevel).trans ?_
    rw [ht,hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (probability_bound ha hq hj hj' hfit) hD.le)
    exact le_of_eq (by ring)
  have hsum : (((range m).biUnion (fun i => level (i+1))).card:ℝ) < D := by
    calc
      _ ≤ ((∑ i ∈ range m, (level (i+1)).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ i ∈ range m, D * (1/4:ℝ)^(i+1) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun i hi => level_le (i+1) (Nat.succ_pos _) (mem_range.mp hi)
      _ < _ := by rw [← mul_sum]; exact mul_lt_of_lt_one_right hD (series_bound m)
  by_contra! hn
  apply hsum.not_ge
  have hcover : (univ : Finset (Draw p b a q)) ⊆ (range m).biUnion (fun i => level (i+1)) := by
    intro π _
    obtain ⟨T,hT,hcard,hbad⟩ := hn π
    have hj := card_pos.mpr hT
    have hv : 3*a*T.card ≤ Fintype.card (Var a q) := by
      rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (hcard.trans hk)
    obtain ⟨S,hsub,hS⟩ := exists_superset_card_eq hbad hv
    refine mem_biUnion.mpr ⟨T.card-1,mem_range.mpr (by unfold m; omega),?_⟩
    rw [Nat.sub_add_cancel hj]
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,
      mem_filter.mpr ⟨mem_univ _,hsub⟩⟩
  exact Nat.cast_le.mpr ((card_univ.symm).trans_le (card_le_card hcover))

theorem wide_rows (ha : 0 < a) (hq : 0 < q) (hk : 2*k ≤ q)
    (hfit : 4*(p*b)*(128*k)^a ≤ q^a) :
    ∃ π : Draw p b a q, (∀ r, weight (rows π r) ≤ 4*a) ∧ Spread (rows π) k k := by
  obtain ⟨π,hπ⟩ := expanding ha hq hk hfit
  refine ⟨π,support π,?_,?_⟩
  · intro T ht he
    by_contra hn
    have hx := hπ T (ne_empty_iff_nonempty.mp hn) ht
    have h := unique_neighbors π T
    rw [he,show weight (0 : Bits (Var a q)) = 0 by simp [weight]] at h
    rw [Nat.mul_assoc] at hx
    rw [Nat.mul_assoc 4] at h
    omega
  · intro T hlo hhi
    have hx := hπ T (card_pos.mp (Nat.zero_le _ |>.trans_lt hlo)) hhi
    have h := unique_neighbors π T
    have hl := Nat.le_mul_of_pos_left T.card ha
    rw [Nat.mul_assoc] at hx
    rw [Nat.mul_assoc 4] at h
    omega

end DirectedSteiner.Models.Parity.Wide

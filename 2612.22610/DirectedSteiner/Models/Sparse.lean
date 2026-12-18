import DirectedSteiner.Models.System
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Section 15. Regular three-partite rows from permutations.
The neighborhood condition implies unique neighbors and parity expansion. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Parity.Sparse

abbrev Row (q b : ℕ) := Fin (6*b) × Fin q
abbrev Var (q : ℕ) := Fin 3 × Fin q
abbrev Draw (q b : ℕ) := Fin 3 × Fin (6*b) → Equiv.Perm (Fin q)

variable {q b : ℕ}

def edge (π : Draw q b) (r : Row q b) (i : Fin 3) : Var q :=
  (i, π (i,r.1) r.2)

def neighbors (π : Draw q b) (T : Finset (Row q b)) :=
  (T ×ˢ (univ : Finset (Fin 3))).image fun z => edge π z.1 z.2

def scale (b : ℕ) := 2 * (4*18*b*9^2*8)^4

def rows (π : Draw q b) (r : Row q b) : Bits (Var q) :=
  fun v => if edge π r v.1 = v then 1 else 0

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem expose (S : Finset (Var q)) (U : Finset (Row q b × Fin 3))
    (a : Row q b × Fin 3) (ha : a ∉ U) :
    let good (V : Finset (Row q b × Fin 3)) :=
      univ.filter fun π : Draw q b => ∀ j ∈ V, edge π j.1 j.2 ∈ S
    (good (insert a U)).card * q ≤ (good U).card * S.card := by
  intro good
  let key : Fin 3 × Fin (6*b) := (a.2,a.1.1)
  let swapAt (π : Draw q b) (x y : Fin q) : Draw q b :=
    fun l => if l = key then (π l).trans (Equiv.swap x y) else π l
  let send (p : Draw q b × Fin q) :=
    (swapAt p.1 (p.1 key a.1.2) p.2,edge p.1 a.1 a.2)
  have out (π : Draw q b) (y : Fin q) : (send (π,y)).1 key a.1.2 = y := by
    simp [send,swapAt]
  have restore (π : Draw q b) (y : Fin q) :
      swapAt (send (π,y)).1 (send (π,y)).2.2 ((send (π,y)).1 key a.1.2) = π := by
    rw [out]
    funext l
    apply Equiv.ext
    intro i
    by_cases he : l = key
    · subst l
      change swapAt (swapAt π (π key a.1.2) y) (π key a.1.2) y key i = π key i
      simp [swapAt]
    · simp [swapAt,he,send]
  have hinj : Function.Injective send := by
    rintro ⟨π,y⟩ ⟨σ,z⟩ he
    have hx : π = σ := by rw [← restore π y,he,restore]
    have hy : y = z := by rw [← out π y,he,out]
    rw [hx,hy]
  have hm : Set.MapsTo send ↑(good (insert a U) ×ˢ (univ : Finset (Fin q)))
      ↑(good U ×ˢ S) := by
    rintro ⟨π,y⟩ hp
    have hπ := (mem_filter.mp (mem_product.mp hp).1).2
    have hs : edge π a.1 a.2 ∈ S := hπ a (mem_insert_self ..)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hs⟩
    intro z hz
    have hgood := hπ z (mem_insert_of_mem hz)
    by_cases he : (z.2,z.1.1) = key
    · have hdiff : z.1.2 ≠ a.1.2 := by
        intro h
        have heq := Prod.mk.inj he
        have hza : z = a := Prod.ext (Prod.ext heq.2 h) heq.1
        exact ha (hza ▸ hz)
      have hne : π key z.1.2 ≠ π key a.1.2 := (π key).injective.ne hdiff
      have hi : z.2 = a.2 := (Prod.mk.inj he).1
      change (z.2,swapAt π (π key a.1.2) y (z.2,z.1.1) z.1.2) ∈ S
      rw [he]
      simp only [swapAt,ite_true,Equiv.trans_apply]
      by_cases hy : π key z.1.2 = y
      · rw [hy,Equiv.swap_apply_right,hi]
        exact hs
      · rw [Equiv.swap_apply_of_ne_of_ne hne hy,← he]
        exact hgood
    · simpa only [send,edge,swapAt,ite_eq_right he] using hgood
  have h := card_le_card_of_injOn send hm hinj.injOn
  simpa only [card_product,card_univ,Fintype.card_fin] using h

private theorem partial_count (S : Finset (Var q)) (hq : 0 < q)
    (U : Finset (Row q b × Fin 3)) :
    ((univ.filter fun π : Draw q b => ∀ j ∈ U, edge π j.1 j.2 ∈ S).card : ℝ) ≤
      (Fintype.card (Draw q b) : ℝ) * ((S.card : ℝ) / q)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    let good (V : Finset (Row q b × Fin 3)) :=
      univ.filter fun π : Draw q b => ∀ j ∈ V, edge π j.1 j.2 ∈ S
    have h : ((good (insert a U)).card:ℝ) * q ≤ (good U).card * (S.card:ℝ) := by
      exact_mod_cast (expose S U a ha)
    rw [card_insert_of_notMem ha,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h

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

private theorem small_power {j r : ℕ} {x y c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hc : 0 ≤ c)
    (hsmall : x * (4*c*9^2*8)^4 ≤ y) (hr : 4*r ≤ 7*j) :
    (c*y/x)^j * (9*y/x)^r * (2*x/y)^(3*j) ≤ (1/4 : ℝ)^j := by
  have hbase : 1 ≤ 9*y/x := by rw [le_div_iff₀ hx]; linarith
  have hstep : (c*y/x)^4 * (9*y/x)^7 * (2*x/y)^12 ≤ (1/4 : ℝ)^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 9*4^4*y by positivity)
    calc
      _ = x * (4*c*9^2*8)^4 := by field_simp; ring
      _ ≤ y := hsmall
      _ ≤ _ := by linarith
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  calc
    _ ≤ (c*y/x)^(j*4) * (9*y/x)^(7*j) * (2*x/y)^(3*j*4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hbase (by omega)) (by positivity)) (by positivity)
    _ = ((c*y/x)^4 * (9*y/x)^7 * (2*x/y)^12)^j := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
        Nat.mul_comm j 4,show 3*j*4 = 12*j by omega]
    _ ≤ ((1/4:ℝ)^4)^j := pow_le_pow_left₀ (by positivity) hstep j
    _ = _ := by rw [← pow_mul,Nat.mul_comm 4 j]

private theorem fit {j : ℕ} (hb : 0 < b) (hj : j ≤ 2*(q / scale b)) :
    j ≤ q ∧ j * (4*18*b*9^2*8)^4 ≤ q := by
  have h : j * (4*18*b*9^2*8)^4 ≤ q := by
    calc
      _ ≤ 2 * (q / scale b) * (4*18*b*9^2*8)^4 := Nat.mul_le_mul_right _ hj
      _ = q / scale b * scale b := by rw [mul_comm 2, mul_assoc]; rfl
      _ ≤ q := Nat.div_mul_le_self _ _
  exact ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans h,h⟩

private theorem probability_bound {j r : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hj : 0 < j) (hj' : j ≤ 2*(q / scale b)) (hr : r = 7*j/4) :
    ((6*b*q).choose j : ℝ) * ((3*q).choose r : ℝ) * ((r:ℝ)/q)^(3*j) ≤ (1/4:ℝ)^j := by
  obtain ⟨hle,hsmall⟩ := fit hb hj'
  have hjr : j ≤ r := by omega
  have h₁ : ((6*b*q).choose j : ℝ) ≤ (18*b*q/(j:ℝ))^j := by
    apply (choose_bound _ _ hj).trans_eq
    push_cast
    ring
  have h₂ : ((3*q).choose r : ℝ) ≤ (9*q/(j:ℝ))^r := by
    apply (choose_bound _ _ (hj.trans_le hjr)).trans
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    rw [show (3:ℝ)*(3*q) = 9*q by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hjr)
  have h₃ : ((r:ℝ)/q)^(3*j) ≤ (2*j/(q:ℝ))^(3*j) := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show r ≤ 2*j by omega)
  apply (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (by positivity) (by positivity)).trans
  refine small_power (by positivity) (by positivity) (Nat.cast_le.mpr hle)
    (by positivity) ?_ (by omega)
  rw [← mul_assoc 4]
  exact_mod_cast hsmall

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

private theorem row_mem (π : Draw q b) (r : Row q b) (v : Var q) :
    rows π r v ≠ 0 ↔ edge π r v.1 = v := by
  by_cases h : edge π r v.1 = v <;> simp [rows,h]

private theorem regularity (π : Draw q b) (v : Var q) :
    (univ.filter fun r => rows π r v ≠ 0).card = 6*b := by
  let f (c : Fin (6*b)) : Row q b := (c,(π (v.1,c)).symm v.2)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have he : (univ.filter fun r => rows π r v ≠ 0) = univ.image f := by
    ext r
    simp only [mem_filter,mem_univ,true_and,row_mem,mem_image]
    constructor
    · intro hr
      refine ⟨r.1,Prod.ext rfl ?_⟩
      change (π (v.1,r.1)).symm v.2 = r.2
      exact (π (v.1,r.1)).symm_apply_eq.mpr (congrArg Prod.snd hr).symm
    · rintro ⟨c,rfl⟩
      simp [f,edge]
  rw [he,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

private theorem support (π : Draw q b) (r : Row q b) :
    weight (rows π r) = 3 := by
  have hi : Function.Injective (edge π r) := fun _ _ h => congrArg Prod.fst h
  have he : (univ.filter fun v => rows π r v ≠ 0) = univ.image (edge π r) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,row_mem,mem_image]
    exact ⟨fun h => ⟨v.1,h⟩,by rintro ⟨i,rfl⟩; rfl⟩
  rw [weight,he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

private theorem unique_neighbors (π : Draw q b) (T : Finset (Row q b)) :
    2*(neighbors π T).card ≤ 3*T.card + weight (∑ r ∈ T, rows π r) := by
  let B (v : Var q) := T.filter fun r => rows π r v ≠ 0
  let x := ∑ r ∈ T, rows π r
  have htotal : (∑ v, (B v).card) = 3*T.card := by
    simp only [B,card_filter]
    rw [sum_comm]
    have h (r : Row q b) : (∑ v, if rows π r v ≠ 0 then 1 else 0 : ℕ) = 3 := by
      rw [← card_filter]
      exact support π r
    simp only [h,sum_const,smul_eq_mul,mul_comm T.card]
  have hpos (v : Var q) (hv : v ∈ neighbors π T) : 0 < (B v).card := by
    obtain ⟨⟨r,i⟩,hr,rfl⟩ := mem_image.mp hv
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨(mem_product.mp hr).1,(row_mem π r _).mpr rfl⟩⟩
  have hone (v : Var q) (h : (B v).card = 1) : x v ≠ 0 := by
    obtain ⟨r,hr⟩ := card_eq_one.mp h
    have hm : r ∈ B v := hr.symm ▸ mem_singleton_self _
    have he : x v = ∑ i ∈ B v, rows π i v := by
      simp only [x,Finset.sum_apply,B,sum_filter,ite_not]
      apply sum_congr rfl
      intro i _
      by_cases hz : rows π i v = 0 <;> simp [hz]
    rw [he,hr,sum_singleton]
    exact (mem_filter.mp hm).2
  have hc (v : Var q) (hv : v ∈ neighbors π T) :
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

theorem containment (T : Finset (Row q b)) (S : Finset (Var q)) (hq : 0 < q) :
    ((univ.filter fun π : Draw q b => neighbors π T ⊆ S).card : ℝ) ≤
      (Fintype.card (Draw q b) : ℝ) * ((S.card : ℝ) / q)^(3*T.card) := by
  have h (π : Draw q b) : neighbors π T ⊆ S ↔
      ∀ z ∈ T ×ˢ (univ : Finset (Fin 3)), edge π z.1 z.2 ∈ S := by
    exact image_subset_iff
  simp_rw [h]
  simpa only [card_product,card_univ,Fintype.card_fin,mul_comm T.card] using
    partial_count S hq (T ×ˢ (univ : Finset (Fin 3)))

theorem expanding (hb : 0 < b) (hq : 0 < q) :
    ∃ π : Draw q b, ∀ T : Finset (Row q b), T.Nonempty →
      T.card ≤ 2*(q / scale b) → 7*T.card < 4*(neighbors π T).card := by
  let m := 2*(q / scale b)
  let ts (j : ℕ) := (univ : Finset (Row q b)).powersetCard j
  let ss (j : ℕ) := (univ : Finset (Var q)).powersetCard (7*j/4)
  let hit (T : Finset (Row q b)) (S : Finset (Var q)) :=
    univ.filter fun π : Draw q b => neighbors π T ⊆ S
  let level (j : ℕ) := (ts j).biUnion (fun T => (ss j).biUnion (hit T))
  let D : ℝ := Fintype.card (Draw q b)
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have level_le (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) :
      ((level j).card:ℝ) ≤ D * (1/4:ℝ)^j := by
    let r := 7*j/4
    have ht : (ts j).card = (6*b*q).choose j := by
      simp only [ts,Row,card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin]
    have hs : (ss j).card = (3*q).choose r := by
      simp only [ss,r,Var,card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin]
    have hlevel (T : Finset (Row q b)) (hT : T ∈ ts j) :
        (((ss j).biUnion (hit T)).card : ℝ) ≤ (ss j).card * (D * ((r:ℝ)/q)^(3*j)) := by
      refine union_bound (ss j) (hit T) ?_
      intro S hS
      have et : T.card = j := (mem_powersetCard.mp hT).2
      have es : S.card = r := (mem_powersetCard.mp hS).2
      simpa only [et,es] using containment T S hq
    refine (union_bound (ts j) (fun T => (ss j).biUnion (hit T)) hlevel).trans ?_
    rw [ht,hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (probability_bound hb hq hj hj' (r:=r) rfl) hD.le)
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
  have hcover : (univ : Finset (Draw q b)) ⊆ (range m).biUnion (fun i => level (i+1)) := by
    intro π _
    obtain ⟨T,hT,hcard,hbad⟩ := hn π
    have hj := card_pos.mpr hT
    have hle := (fit hb hcard).1
    have hs : (neighbors π T).card ≤ 7*T.card/4 := by omega
    have hv : 7*T.card/4 ≤ Fintype.card (Var q) := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      omega
    obtain ⟨S,hsub,hS⟩ := exists_superset_card_eq hs hv
    refine mem_biUnion.mpr ⟨T.card-1,mem_range.mpr (by unfold m; omega),?_⟩
    rw [Nat.sub_add_cancel hj]
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,
      mem_filter.mpr ⟨mem_univ _,hsub⟩⟩
  exact Nat.cast_le.mpr ((card_univ.symm).trans_le (card_le_card hcover))

theorem sparse (hb : 0 < b) (hq : 0 < q) :
    ∃ π : Draw q b,
      (∀ v : Var q, (univ.filter fun r => rows π r v ≠ 0).card = 6*b) ∧
      (∀ r : Row q b, weight (rows π r) = 3) ∧
      Spread (rows π) (q / scale b) (4*((q / scale b)/8)) := by
  obtain ⟨π,hπ⟩ := expanding hb hq
  refine ⟨π,regularity π,support π,?_,?_⟩
  · intro T ht he
    by_contra hn
    have hx := hπ T (ne_empty_iff_nonempty.mp hn) ht
    have h := unique_neighbors π T
    rw [he,show weight (0 : Bits (Var q)) = 0 by simp [weight]] at h
    omega
  · intro T hlo hhi
    have hx := hπ T (card_pos.mp (Nat.zero_le _ |>.trans_lt hlo)) hhi
    have h := unique_neighbors π T
    omega

end DirectedSteiner.Models.Parity.Sparse

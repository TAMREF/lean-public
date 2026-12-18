import DirectedSteiner.Lower.CompactEstimate
import DirectedSteiner.Lower.CompactReaders

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Filter Tradeoff Fixed.Binary.Design Decoding.Fast
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

private theorem either_lengths {p : ℕ} (hx : 512 ≤ SAT.bits p) :
    let d := 4*SAT.bits p
    let t := SAT.bits (4*(d*2+1))
    let l := 2*t
    let μ := (2^t)^3
    (2^l)^d*l ≤ compactTable p ∧ ∀ z, Fixed.loss d l μ z ≤ compactCost p z := by
  intro d t l μ
  let x := SAT.bits p
  have hx' : 0 < x := by unfold x; omega
  have hxx : 512*x ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hx
  have hd : d ≤ x^2 := by unfold d; change 4*x ≤ x^2; omega
  have ht : 2^t ≤ x^2 := by
    have hu : 2^t < 8*(4*(d*2+1)) := SAT.order_upper (by positivity)
    have he : d = 4*x := rfl
    omega
  have hl : l ≤ x^3 := by
    have hf : t ≤ x^2 := Nat.lt_two_pow_self.le.trans ht
    exact (Nat.mul_le_mul (by unfold x; omega : 2 ≤ x) hf).trans_eq (pow_succ' x 2).symm
  have hm : μ ≤ x^6 := (Nat.pow_le_pow_left ht 3).trans_eq (pow_mul x 2 3).symm
  constructor
  · calc
      _ ≤ (2^l)^d*2^l := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(l*d+l) := by rw [pow_add,pow_mul 2 l d]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h₁ : l*d ≤ x^5 := (Nat.mul_le_mul hl hd).trans_eq (pow_add x 3 2).symm
        have h₂ : l ≤ x^5 := hl.trans (Nat.pow_le_pow_right hx' (by decide))
        have h₃ : 2*x^5 ≤ x^6 :=
          (Nat.mul_le_mul_right _ (by unfold x; omega : 2 ≤ x)).trans_eq (pow_succ' x 5).symm
        exact (by omega : l*d+l ≤ x^6).trans (Nat.pow_le_pow_right hx' (by decide))
  intro z
  have h₀ : 2 + d*l + μ*l ≤ x^256 := calc
    _ ≤ 2 + x^2*x^3 + x^6*x^3 := by gcongr
    _ ≤ 3*x^9 := by
      linarith only [Nat.pow_le_pow_right hx' (by decide : 5 ≤ 9),
        Nat.le_self_pow (by decide : 9 ≠ 0) x,show 512 ≤ x from hx]
    _ ≤ x*x^9 := Nat.mul_le_mul_right _ (by unfold x; omega)
    _ = x^10 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hx' (by decide)
  have h₁ : μ*l*(8*l) ≤ x^256 := calc
    _ ≤ x^6*x^3*(x*x^3) := Nat.mul_le_mul (Nat.mul_le_mul hm hl)
      (Nat.mul_le_mul (by unfold x; omega) hl)
    _ = x^13 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hx' (by decide)
  change 2 + d*l + μ*l + z*(μ*l*(8*l)) ≤ x^256 * (1+z)
  rw [mul_add (x^256),mul_one,mul_comm (x^256) z]
  exact Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)

private theorem either_window {A : ℝ} (ha : 1 ≤ A) :
    ∀ᶠ p : ℕ in atTop, 256 ≤ rapidLoss A p ∧
      rapidLoss A p ≤ stageLoss A p ∧ rapidLoss A p ≤ expense ⌈A⌉₊ (p^4) := by
  have hl : Tendsto (fun p : ℕ => lg p) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (8:ℝ)),eventually_ge_atTop (4:ℕ),
    hl.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=3)).bound
      (by norm_num : (0:ℝ) < 1/16))] with p hx hp h₃
  let x := lg p
  let y := lg x
  let z := lg (lg (4*(p:ℝ)))
  change 8 ≤ x at hx
  have hy : 3 ≤ y := by
    apply (two_le (by linarith : 0 < x)).mp
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,two_nat]
    norm_num
    exact hx
  have hlow : x ≤ lg (4*(p:ℝ)) := log_mono (by positivity)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) p])
  have hz : 3 ≤ z := hy.trans (log_mono (by linarith) hlow)
  have hhigh : z ≤ 2*y := by
    have he : 4*(p:ℝ) ≤ (p:ℝ)^2 := by
      nlinarith only [show (4:ℝ) ≤ p by exact_mod_cast hp]
    apply (le_two (by linarith only [hx,hlow] : 0 < lg (4*(p:ℝ)))).mp
    apply le_trans _ (two_mono.monotone (show 1+y ≤ 2*y by linarith))
    rw [two_add,two_one,two_log (by linarith : 0 < x)]
    apply (log_mono (by positivity) he).trans_eq
    unfold x lg
    rw [Real.logb_pow]
    norm_num
  have ha' := zero_lt_one.trans_le ha
  refine ⟨?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    have he : (↑(256:ℕ):ℝ) = two 8 := by
      rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,two_nat]
      norm_num
    rw [he]
    exact two_mono.monotone ((by nlinarith only [hz] : 8 ≤ z^2).trans
      (le_mul_of_one_le_left (sq_nonneg _) ha))
  · change ‖y^3‖ ≤ 1/16 * ‖x‖ at h₃
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h₃
    apply Nat.ceil_mono
    apply two_mono.monotone
    apply mul_le_mul_of_nonneg_left _ ha'.le
    apply (Real.le_sqrt (sq_nonneg z) (by positivity : 0 ≤ x*y)).mpr
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ z) hhigh 4
    linarith only [hu,mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ y)]
  · apply Nat.ceil_mono
    apply two_mono.monotone
    have hp' : (p:ℝ) ≤ ↑(p^4:ℕ) := Nat.cast_le.mpr (Nat.le_self_pow (by decide) _)
    have hu : z ≤ lg (lg (4*↑(p^4:ℕ))) :=
      log_mono (by linarith only [hx,hlow]) (log_mono (by positivity)
        (mul_le_mul_of_nonneg_left hp' (by norm_num)))
    exact mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (by linarith : 0 ≤ z) hu 2)
      (sq_nonneg _) (Nat.cast_nonneg _)

private theorem either_slots {a b : ℕ} (src : Fixed.Compact.Source a b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ p : ℕ in atTop, ∀ U : ℕ, 0 < U →
      ∃ P : Setup ⌈A⌉₊ (p^4) U, p^4 ≤ 2^P.d ∧ Fixed.loss P.d P.l P.μ P.z ≤ rapidLoss A p ∧
      ∀ x i β, x i ≠ β → ((P.reader.entries x).image (P.reader.ask i β)).card * b =
        Fintype.card P.W * a := by
  obtain ⟨B,hB,reader⟩ := src
  obtain ⟨A,hA,estimate⟩ := compact_estimate B hB
  have ha : 1 ≤ A+1 := by linarith
  refine ⟨A+1,ha,?_⟩
  filter_upwards [either_window ha,eventually_ge_atTop (2:ℕ),
    SAT.bits_top.eventually (eventually_ge_atTop (512:ℝ))] with p hwin hp hx U hU
  let d := 4*SAT.bits p
  let t := SAT.bits (4*(d*2+1))
  let μ := (2^t)^3
  let l := 2*t
  let M := (2^l)^d*l
  have ht : 2 ≤ t := SAT.bits_lower (by positivity)
  have hl : 2 ≤ l := by unfold l; omega
  let K := GaloisField 2 l
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2^l := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 l (by omega)
  have hK₂ : Fintype.card K = (2^t)^2 := by
    rw [hK,← pow_mul,mul_comm t]
  have hq₂ : 16*(d*2+1) ≤ 2^t := by
    rw [show 16*(d*2+1) = 4*(4*(d*2+1)) by ring]
    exact SAT.order_lower _
  have hq' : 2 ≤ 2^t := by omega
  have hK' : 2*(d*2) ≤ Fintype.card K := by
    rw [hK₂]
    exact (by omega : 2*(d*2) ≤ 2^t).trans (Nat.le_self_pow (by decide) _)
  let f : ZMod 2 →+* K := algebraMap (ZMod 2) K
  obtain ⟨E⟩ : Nonempty (K ↪ Fixed.Vec Fixed.Bit l) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,hK]
  obtain ⟨tower⟩ := Fixed.all_spaces hq' hK₂
  obtain ⟨m,_,hm,⟨code⟩⟩ := Fixed.ag tower hq₂ hU
  let J := Fixed.Index K d l
  have hJ : Fintype.card J = M := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,hK]
  have hM : 2 ≤ M := hl.trans (Nat.le_mul_of_pos_left l (by positivity))
  obtain ⟨R,hfrac,hreader⟩ := reader J (hM.trans_eq hJ.symm)
  rw [hJ] at hreader
  obtain ⟨htable,hloss⟩ := either_lengths (p:=p) (by exact_mod_cast hx)
  have hc : Fixed.loss d l μ R.z ≤ rapidLoss (A+1) p := by
    apply ((hloss R.z).trans (estimate p M R.z hp hM htable hreader)).trans
    exact Nat.ceil_mono (two_mono.monotone (mul_le_mul_of_nonneg_right
      (by linarith : A ≤ A+1) (sq_nonneg _)))
  have hslots : p^4 ≤ 2^d := by
    unfold d
    rw [mul_comm 4,pow_mul]
    exact Nat.pow_le_pow_left ((by omega : p ≤ 4*p).trans (SAT.order_lower p)) _
  exact ⟨{
    K := K, Z := R.Z, W := R.W, d := d, m := m, l := l, μ := μ, z := R.z,
    f := f, code := code, enc := E, reader := R.R, hl := by omega
    hq := hK', slots := hslots.trans (Nat.le_mul_of_pos_right _ hU),
    length := hm, alphabet := R.length, cost := hc.trans hwin.2.2 },hslots,hc,hfrac⟩

theorem either_supply {a b : ℕ} (hr : (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 9)) :
    ∃ (D : ℕ) (A : ℝ), 0 < A ∧ 1 ≤ D ∧
      ∀ᶠ p : ℕ in atTop, 256 ≤ rapidLoss A p ∧ 2*rapidLoss A p ≤ p ∧
        rapidLoss A p ≤ stageLoss A p ∧
        ∀ U : ℕ, 0 < U → ∃ P : Setup D (p^4) U,
          p^4 ≤ 2^P.d ∧ Fixed.loss P.d P.l P.μ P.z ≤ rapidLoss A p ∧
          ∀ x i β, x i ≠ β → ((P.reader.entries x).image (P.reader.ask i β)).card * b =
            Fintype.card P.W * a := by
  have src : Fixed.Compact.Source a b := by
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Fixed.Compact.binary_source
    · exact Fixed.Compact.odd_source
  obtain ⟨A,hA,get⟩ := either_slots src
  have ha := zero_lt_one.trans_le hA
  refine ⟨⌈A⌉₊,A,ha,Nat.ceil_pos.mpr ha,?_⟩
  filter_upwards [either_window hA,compact_small ha,get] with p hw hs hp
  exact ⟨hw.1,hs.2,hw.2.1,hp⟩

end DirectedSteiner.Lower

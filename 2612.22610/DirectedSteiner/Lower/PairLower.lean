import DirectedSteiner.Lower.PairExpansion
import DirectedSteiner.Lower.ParityStrategy
import DirectedSteiner.Clique.Polynomial

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models Models.Singleton

set_option maxHeartbeats 16000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

variable {p d L a w : ℕ} {I : Type} [Fintype I] (S : Blocks I p d) {η : ℝ}

private theorem pair_margin (hη : η < 1) (hmargin : (a:ℝ) + 4 ≤ η * p) :
    (2-η)*(p+2) ≤ 2*p-(a:ℝ) := by
  rw [mul_comm]
  exact (le_div_iff₀ (by linarith : (0:ℝ) < 2-η)).mp (singlemargin hη hmargin)

private theorem site_size (hp : 1 ≤ p) (hvars : ∀ i, (S.vars i).card ≤ w) :
    3 ≤ Ports.n (Site S.vars (Fin (2^L))) ∧
    Ports.n (Site S.vars (Fin (2^L))) ≤ ((p+1)*(2^L)^w)^6 := by
  let C := Choice S.vars (Fin (2^L))
  let n := (p+1)*(2^L)^w
  have hn : p+1 ≤ n := Nat.le_mul_of_pos_right _ (by positivity)
  have hn' : 2 ≤ n := by omega
  have point : 1 ≤ Fintype.card C := by
    let i : Fin p := ⟨0,hp⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨i,fun _ => 0⟩⟩
  have choices : Fintype.card C ≤ n := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : Fin p, (2^L)^w := by
        apply sum_le_sum
        intro i _
        rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
        exact Nat.pow_le_pow_right (by positivity) (hvars i)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have conflicts : Fintype.card {e : C × C // Conflict e.1 e.2} ≤ n^2 := by
    apply (Fintype.card_le_of_injective _ Subtype.val_injective).trans
    rw [Fintype.card_prod,← sq]
    exact Nat.pow_le_pow_left choices _
  rw [Ports.n,Fintype.card_option,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  change 1 ≤ Fintype.card (Choice S.vars (Fin (2^L))) at point
  refine ⟨by omega,?_⟩
  have hp' : p ≤ n^2 := (by omega : p ≤ n).trans (Nat.le_self_pow (by decide) _)
  apply le_trans _ (Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 5 ≤ 6))
  apply Clique.sum_power hn' (k:=4)
  · apply Clique.sum_power hn' (k:=3)
    · exact choices.trans (Nat.le_self_pow (by decide) _)
    · exact Clique.sum_power hn' hp' conflicts
  · exact Nat.one_le_pow _ n (by omega)

theorem pair_size (hp : 1 ≤ p) (hvars : ∀ i, (S.vars i).card ≤ w) :
    Fintype.card (Ports.Vertex (pairGraph S.vars (Fin (2^L)))) ≤ ((p+1)*(2^L)^w)^60 := by
  obtain ⟨h₀,h₁⟩ := S.site_size (L:=L) hp hvars
  have cheap (i : ℕ) : (pairGraph S.vars (Fin (2^L))).price i ≤ Ports.n (Site S.vars (Fin (2^L))) := by
    change (if i = 0 then 1 else 0) ≤ _
    split <;> omega
  apply (Ports.vertices _ cheap).trans
  apply (Clique.port_size h₀).trans
  exact (Nat.pow_le_pow_left h₁ 10).trans_eq (pow_mul _ 6 10).symm

theorem pair_floor (hs : ∀ x, p ≤ S.count x + a)
    (y : Table I (2^L)) (U : Finset (PairWire S.vars (Fin (2^L))))
    (ho : (unitPair S.vars (Fin (2^L))).Valid U)
    (hc : (unitPair S.vars (Fin (2^L))).Spans U) :
    (pairScale S.vars (Fin (2^L)):ℝ) * (2*p-(a:ℝ)) ≤ unitBill (S.negative y) U := by
  let G := pairGraph S.vars (Fin (2^L))
  let Z := purchases (Ports.project G U)
  have hc' : covers Z :=
    pair_cover (Ports.projected G) (fun t => Ports.project_reaches G ho (hc t))
  have hb : 2*p ≤ Singleton.bill (S.negative y) Z + a := by
    apply Models.Singleton.singleton hc'
    intro x
    have h := card_filter_add_card_filter_not (s:=univ)
      (fun i => S.negative y i (S.history x i))
    rw [card_univ,Fintype.card_fin] at h
    have hh := hs (readTable x y)
    rw [← S.selected_count x y,violations] at hh
    change (univ.filter fun i => ¬ S.negative y i (S.history x i)).card ≤ a
    omega
  apply le_trans _ (pair_project _ U)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hb)

theorem pair_circuit {W : Type} [Fintype W] (hp : 0 < p)
    (hd : 1 ≤ d) (hu : d ≤ Fintype.card I)
    (hL : 1000 ≤ L) (hv : Fintype.card I ≤ 2^(L/1000))
    (hs : ∀ x, p ≤ S.count x + a) (hη : η < 1) (hmargin : (a:ℝ) + 4 ≤ η * p)
    (D : ArcCircuit (Ports.Vertex (pairGraph S.vars (Fin (2^L)))) W)
    (hD : DiscountGap (unitPair S.vars (Fin (2^L))) D (pairScale S.vars (Fin (2^L))*(p+1)) 2 (2-η)) :
    2^((L/1000)*d) < Fintype.card W := by
  obtain ⟨G,hG⟩ := wired_circuit D (pair_wired (s:=S.vars) (X:=Fin (2^L)))
  let c := pairScale S.vars (Fin (2^L))
  have hc : (0:ℝ) < c := Nat.cast_pos.mpr (Ports.factor_pos (pairGraph S.vars (Fin (2^L))))
  apply S.lifted hp hd hu hL hv G
  · intro x
    rw [hG]
    apply (hD _).1
    obtain ⟨U,Δ,ht,hsU,_,_,hΔ,hbill⟩ := pair_expanded (s:=S.vars) x
    refine ⟨U,ht.1,hsU,?_⟩
    change unitBill (S.positive x) U ≤ ((c*(p+1):ℕ):ℝ)
    rw [hbill]
    change (c:ℝ)*(p + ((violations (S.positive x) (S.history x)).card:ℝ) + Δ) ≤ _
    rw [S.coherent,card_empty,Nat.cast_zero,add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hΔ _) hc.le
  · intro y
    rw [hG]
    apply (hD _).2
    intro U ho hU
    apply lt_of_lt_of_le _ (S.pair_floor hs y U ho hU)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_left_comm]
    apply mul_lt_mul_of_pos_left _ hc
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) (by linarith))
      (pair_margin hη hmargin)

theorem pair_rank {r E : Type} [Fintype r] [AddCommGroup E] [Module ℝ E]
    (hp : 0 < p) (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hN : Fintype.card I * (max 65536 ⌈2*(p:ℝ)*2^Fintype.card I⌉₊)^8 ≤ 2^L)
    (hs : ∀ x, p ≤ S.count x + a) (hη : η < 1) (hmargin : (a:ℝ) + 4 ≤ η * p)
    (H : HasFormulation (unitPair S.vars (Fin (2^L))) 2 (2-η) r E) :
    (2^L)^d ≤ (Fintype.card r + 1)^20 := by
  have hr : 0 < 2-η := by linarith
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hc : ∀ x, 3 ≤ S.count x := by
    have ha : a+4 < p := by
      have : (a:ℝ)+4 < p := hmargin.trans_lt (by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hη hp')
      exact_mod_cast this
    intro x
    have := hs x
    omega
  obtain ⟨M,z,Y,hY⟩ := H
  let c := pairScale S.vars (Fin (2^L))
  have hscale : (0:ℝ) < c := Nat.cast_pos.mpr (Ports.factor_pos (pairGraph S.vars (Fin (2^L))))
  let bad (y : Bits (Fin (2^L))) := S.negative (fun _ => y)
  let price₂ (y : Bits (Fin (2^L))) (e : PairWire S.vars (Fin (2^L))) : ℝ :=
    if discounts (bad y) e then 1 else 2
  have prices (y e) : price₂ y e = 1 ∨ price₂ y e = 2 := by
    unfold price₂
    split <;> simp
  choose f u rep bound using fun y => hY (price₂ y) (prices y)
  choose T Δ ht hs' hmin hΔ₀ hΔ₁ hcost using fun e : I ↪ Fin (2^L) => pair_expanded (s:=S.vars) e
  have hrep (e : I ↪ Fin (2^L)) (y : Bits (Fin (2^L))) :=
    rep y (T e) (ht e) (hs' e) (hmin e)
  have lower (y : Bits (Fin (2^L))) (X : Mat r) (hx : X.PosSemidef) (he : M X = z) :
      (c:ℝ) * (p+2) ≤ f y X + u y := by
    apply le_of_mul_le_mul_left _ hr
    apply bound y X hx he
    intro A ok span
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (pair_margin hη hmargin) hscale.le).trans
      (S.pair_floor hs (fun _ => y) A ok span)
  obtain ⟨Q,R,hQ,hR,hval⟩ := factor M z (fun e => Y (T e))
    (fun e => (hrep e 0).1) (fun e => (hrep e 0).2.1) f u (fun _ => (c:ℝ)*(p+2)) lower
  let V (y : Bits (Fin (2^L))) := ((c:ℝ)*p)⁻¹ • Q y
  have hv (y) : (V y).PosSemidef := (hQ y).smul (by positivity)
  have trace_eq (e : I ↪ Fin (2^L)) (y : Bits (Fin (2^L))) :
      (R e * V y).trace = S.slack 2 (Δ e) (y ∘ e) := by
    unfold V
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,trace_mul_comm,hval,(hrep e y).2.2]
    change _ * (unitBill (bad y) (T e) - _) = _
    rw [hcost]
    change ((c:ℝ)*p)⁻¹ * (c*(p + ((violations (S.negative (fun _ => y))
      (S.history e)).card:ℝ) + Δ e) - _) = _
    rw [S.selected_count]
    change _ = (S.count (readTable e (fun _ => y)):ℝ) / p - (2-Δ e) / ((p:ℝ)*(2-1))
    norm_num
    field_simp
    ring
  have hN' : Fintype.card I * (max 65536 ⌈2*(p:ℝ)*(2-1)*2^Fintype.card I⌉₊)^8 ≤ 2^L := by
    norm_num
    exact hN
  simpa only [Fintype.card_option] using RankBound.power_lower S hp hc hd hu
    (le_refl (2:ℝ)) hN' Δ (fun e => ⟨hΔ₀ e,hΔ₁ e⟩) R V hR hv trace_eq

end DirectedSteiner.Lower.Blocks

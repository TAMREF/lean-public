import DirectedSteiner.Lower.Variable
import DirectedSteiner.Lower.Diagonal
import DirectedSteiner.Lower.Scales

/-! A size bound for common LP and SDP lifts. The price condition
uses an integer power to express the range in terms of the graph
order. The same constant works for all positive window exponents. -/
noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower
open SAT Geometry

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 32768


private theorem rank_power {k q N r : ℕ} (hq : k < q) (hN : 2 ≤ N)
    (hr : N^q ≤ (r+1)^k) : N^(6*q) ≤ r^(12*k) := by
  have htwo : 2 ≤ r := by
    by_contra! h
    have hbad : 2^q ≤ (2:ℕ)^k :=
      (Nat.pow_le_pow_left hN q).trans (hr.trans (Nat.pow_le_pow_left (by omega) k))
    exact (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) hq).not_ge hbad
  have hs : r+1 ≤ r^2 := by nlinarith
  rw [mul_comm 6,pow_mul]
  apply Nat.pow_le_pow_left (hr.trans (Nat.pow_le_pow_left hs _)) 6 |>.trans_eq
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

private theorem allowed {p L k W U N : ℕ} {γ : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hw : 0 < W)
    (hL : L ≤ 8*(U/4)*p*W) (hn : N ≤ (2^L)^k)
    (hγ : γ^(12*k*p*W) ≤ N) : γ ≤ (fuel U : ℝ) := by
  apply le_of_pow_le_pow_left₀ (show 12*k*p*W ≠ 0 by positivity) (by positivity)
  apply hγ.trans
  have hh : L*k ≤ U/4*(12*k*p*W) := by
    calc
      _ ≤ 8*(U/4)*p*W*k := Nat.mul_le_mul_right _ hL
      _ = 8*(U/4*p*W*k) := by ring
      _ ≤ 12*(U/4*p*W*k) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have h : N ≤ (fuel U)^(12*k*p*W) := by
    apply hn.trans
    rw [fuel,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh
  exact_mod_cast h

private theorem nonempty_range {p d W L C : ℕ} (hC : C ≤ W)
    (hl : p^(d+1) ≤ L^d) (hw : W^(2*d+2) ≤ L) : C*p*W ≤ L := by
  calc
    _ ≤ W*p*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
    _ = p*W^2 := by ring
    _ ≤ L := by
      apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero d)).mp
      rw [mul_pow,← pow_mul,show 2*(d+1) = 2*d+2 by ring,pow_succ L]
      exact Nat.mul_le_mul hl hw

theorem two_prices {ξ : ℝ} (hx : 0 < ξ) (hu : ξ ≤ 1/2) :
    ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ᶠ q : ℕ in atTop,
    ∀ L : ℕ, (6*q)^(d+1) ≤ L^d →
      let p := 6*q
      let W := overhead (p*p*L)
      C*p*W ≤ L ∧ W^(2*d+2) ≤ L ∧
      ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T) (G : Layered X T),
        letI : Fintype X := fx
        letI : Fintype T := ft
        2^L ≤ Fintype.card X ∧ Fintype.card X ≤ (2^L)^C ∧
        2^(repeats p L) ≤ Fintype.card T ∧ (∀ x, G.degree x ≤ 3) ∧ G.Spans G.arcs ∧
        ∀ γ : ℝ, 2 ≤ γ → γ^(C*p*W) ≤ Fintype.card X →
        ∀ (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
          (HasFormulation G γ ((1-ξ)*γ) n E ∨ HasLinearFormulation G γ ((1-ξ)*γ) n E) →
          (Fintype.card X)^p ≤ (Fintype.card n)^C := by
  obtain ⟨k,hk,hg⟩ := variable_interval hx hu
  refine ⟨12*k,by positivity,?_⟩
  intro d hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp (admissible hd)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Tradeoff.base_top.eventually
    (eventually_ge_atTop ((12*k:ℕ):ℝ)))
  filter_upwards [hg,eventually_gt_atTop k,eventually_ge_atTop N,eventually_ge_atTop M]
    with q hq hqk hqn hqm L hL
  let p := 6*q
  let W := overhead (p*p*L)
  let U := repeats p L
  have hp : 0 < p := by unfold p; omega
  have hpl : p ≤ L := (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.pow_le_pow_right hp (Nat.le_succ d)).trans hL)
  have hs : p ≤ p*p*L := (Nat.le_mul_of_pos_left _ hp).trans
    (Nat.le_mul_of_pos_right _ (hp.trans_le hpl))
  have hw : 12*k ≤ W := Nat.cast_le (α:=ℝ) |>.mp (hM _ ((by unfold p; omega : M ≤ p).trans hs))
  have hw' : 0 < W := by omega
  obtain ⟨hu₁,hu₂,hu₃,hwL⟩ := hN p (by unfold p; omega) L hL
  refine ⟨nonempty_range hw hL hwL,hwL,?_⟩
  obtain ⟨X,T,fx,ft,G,_,hn,hn',ht,hd₃,hsp,hbound⟩ := hq L U hu₁ hu₂
  let : Fintype X := fx
  let : Fintype T := ft
  refine ⟨X,T,fx,ft,G,hn,hn'.trans (Nat.pow_le_pow_right (by positivity) (by omega)),
    ht,hd₃,hsp,?_⟩
  intro γ hl hu' n E _ _ _ H
  have hγ := allowed hp hk hw' hu₃ hn' hu'
  have hn₂ : 2 ≤ Fintype.card X := le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L from hp.trans_le hpl)) hn
  exact rank_power hqk hn₂ (hbound γ hl hγ n E (H.elim id diagonal_lift))

end DirectedSteiner.Lower

import DirectedSteiner.Lower.PrizeAttach

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem trial_estimate {D W q P X Y b : ℝ}
    (hd : 0 < D) (hq : 0 < q) (hy : 0 ≤ Y) (hgain : q ≤ 2 * X)
    (hcost : b ≤ P * W / q * X) (hattach : X ≤ (1 + 2 * b / D) * Y) :
    q ≤ (2 + 2 * P * W / D) * Y := by
  have hx : 0 < X := by linarith
  have hb : q * b ≤ P * W * X := by
    rw [div_mul_eq_mul_div] at hcost
    rw [mul_comm q]
    exact (le_div_iff₀ hq).mp hcost
  have hfactor : q * (1 + 2 * b / D) ≤ (2 + 2 * P * W / D) * X := by
    calc
      _ = q + 2 * (q * b) / D := by ring
      _ ≤ 2 * X + 2 * (P * W * X) / D :=
        add_le_add hgain (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb (by norm_num)) hd.le)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hx
  calc
    q * X ≤ q * ((1 + 2 * b / D) * Y) := mul_le_mul_of_nonneg_left hattach hq.le
    _ = q * (1 + 2 * b / D) * Y := by ring
    _ ≤ (2 + 2 * P * W / D) * X * Y := mul_le_mul_of_nonneg_right hfactor hy
    _ = _ := by ring

theorem trial_bound {p : V → ℕ} {v : V} {A : Arcs V} {D R W q : ℝ} {k : ℕ}
    (hj : 0 < j) (hk : G.terminals.card ≤ k) (hw : 0 < W) (hq : 0 < q)
    (hd : 0 < D) (hv : inside G c R v)
    (ha : A ⊆ (ball G c R v).arcs) (hc : c.bill A ≤ W)
    (hp : q ≤ value (ball G c R v) (fun t => p t) A) :
    let B := trial G c p k j v R W D q
    B ⊆ G.arcs ∧ c.bill B ≤ R + D ∧
    q ≤ (2 + 2 * priceFactor k j * W / D) * value G (fun t => p t) B := by
  let f := fun t => (p t : ℝ)
  let H := ball G c R v
  let C := dense H c f k j W q
  obtain ⟨hleg,hgain,hcost⟩ := density_bound (G:=H) (p:=p) hj hk hw hq ha hc hp
  have hpos : 0 < value H f C := by
    change q ≤ 2 * value H f C at hgain
    linarith only [hgain,hq]
  obtain ⟨hs,hbill,hattach⟩ := attach_bound (p:=f) (fun _ _ => Nat.cast_nonneg _) hd hv hleg hpos
  refine ⟨hs,hbill,?_⟩
  exact trial_estimate hd hq (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hgain hcost hattach

end DirectedSteiner.Rounding.Prize

import DirectedSteiner.Lower.Targets
import DirectedSteiner.Lower.IntegralLower

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

theorem both_heights {X T : Type} [Fintype X] [Fintype T] (G : Layered X T)
    {p g L k C M : ℕ} {b : ℝ}
    (hp : 0 < p) (hg : 0 < g) (hL : 0 < L) (hk : 0 < k) (hc : 64*k*k ≤ C)
    (hlo : 2^L ≤ Fintype.card X) (hhi : Fintype.card X ≤ (2^L)^k)
    (hm : 1 ≤ M) (hM : M ≤ (2^L)^k) (hheight : G.height = 2*p+1)
    (hpL : p ≤ 2^L) (hG : G.Spans G.arcs)
    (hb : 1 ≤ b) (hprice : ((2:ℝ)^L)^(48*k) ≤ b^(C*p*g))
    (bound : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ b →
      ∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        BoundedFormulation G M ρ r E → (2^L)^p ≤ (Fintype.card r)^k) :
    Heights p g L C := by
  let N := 2^L
  have hn : 2 ≤ N := Nat.le_self_pow hL.ne' 2
  have hpos : 0 < N := by omega
  have hn' : N ≤ N^k := Nat.le_self_pow hk.ne' _
  have he : 64*k ≤ C := (Nat.le_mul_of_pos_right _ hk).trans hc
  have hrank : k*(48*k) ≤ C := by
    calc
      _ = 48*k*k := by ring
      _ ≤ 64*k*k := by gcongr; norm_num
      _ ≤ C := hc
  have transfer {Y : Type} [Fintype Y] (H : Layered Y T) (m : ℕ)
      (hsize : Fintype.card Y ≤ N^(48*k))
      (pull : ∀ (ρ : ℝ) (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        BoundedFormulation H m ρ r E → BoundedFormulation G M ρ r E) :
      HardPrices H m p g C := by
    intro ρ hρ hρ' r E _ _ _ h
    have hb' : ρ ≤ b := by
      by_contra! hh
      have lt : b^(C*p*g) < ρ^(C*p*g) :=
        pow_lt_pow_left₀ hh (by linarith only [hb]) (by
          have : 0 < C := by omega
          positivity)
      have hu : (Fintype.card Y:ℝ) ≤ ((2:ℝ)^L)^(48*k) := by exact_mod_cast hsize
      exact lt.not_ge (hρ'.trans (hu.trans hprice))
    have hsize' := bound ρ hρ hb' r E (pull ρ r E (h.elim id bounded_diagonal))
    have hr : 0 < Fintype.card r := by
      by_contra! hr
      rw [Nat.eq_zero_of_le_zero hr,zero_pow hk.ne'] at hsize'
      exact (pow_pos hpos p).not_ge hsize'
    apply (Nat.pow_le_pow_left hsize p).trans
    rw [← pow_mul,mul_comm (48*k),pow_mul]
    exact (Nat.pow_le_pow_left hsize' (48*k)).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right hr hrank)
  have hsmall : N^(48*k) ≤ N^C := Nat.pow_le_pow_right hpos (by omega)
  have hlim : Fintype.card X ≤ N^(48*k) := hhi.trans (Nat.pow_le_pow_right hpos (by omega))
  intro binary
  cases binary with
  | false =>
    refine ⟨X,T,inferInstance,inferInstance,G,M,hlo,hlim.trans hsmall,hG,hm,?_,
      hheight,transfer G M hlim (fun _ _ _ _ _ _ h => h)⟩
    exact hM.trans ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  | true =>
    obtain ⟨Y,fy,H,hy,hsize,hspan,hHt,hpull⟩ := subdivide G hG hm
    change M ≤ N^k at hM
    change Fintype.card X ≤ N^k at hhi
    have hlow : N ≤ Fintype.card Y := hlo.trans hy
    have htwo : 2 ≤ N^k := hn.trans hn'
    have hfactor : 2*N^k + 2 ≤ (N^k)^4 := by
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < N^k) (by decide : 3 ≤ 4))
      have hsq : 4 ≤ (N^k)^2 := Nat.pow_le_pow_left htwo 2
      calc
        _ ≤ 4*N^k := by omega
        _ ≤ (N^k)^2*N^k := Nat.mul_le_mul_right _ hsq
        _ = _ := by ring
    have hy' : Fintype.card Y ≤ N^(48*k) := by
      apply hsize.trans
      apply (Nat.pow_le_pow_left (show Fintype.card X + M + 2 ≤ (N^k)^4 from
        (by omega : Fintype.card X + M + 2 ≤ 2*N^k + 2).trans hfactor) 12).trans_eq
      rw [← pow_mul,← pow_mul]
      congr 1
      ring
    refine ⟨Y,T,fy,inferInstance,H,1,hlow,hy'.trans hsmall,hspan,le_rfl,
      Nat.one_le_pow _ _ (by omega),⟨rfl,?_⟩,transfer H 1 hy' hpull⟩
    apply hHt.trans
    have hl : G.height+1 ≤ (N^k)^4 := (by omega : G.height+1 ≤ 2*N^k + 2).trans hfactor
    have hm' : M+2 ≤ (N^k)^4 := (by omega : M+2 ≤ 2*N^k + 2).trans hfactor
    apply (Nat.mul_le_mul hl hm').trans
    rw [← pow_add,← pow_mul]
    exact (Nat.pow_le_pow_left hlow _).trans (Nat.pow_le_pow_right (by omega) (by omega))

end DirectedSteiner.Lower

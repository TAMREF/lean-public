import DirectedSteiner.Lower.PairLower
import DirectedSteiner.Lower.SavingClaims

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models Models.Singleton

set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

variable {p d L a w n S : ℕ} {I : Type} [Fintype I] (B : Blocks I p d) {η : ℝ}

theorem pair_limits (hp : 0 < p) (hd : 2 ≤ d) (hu : d ≤ Fintype.card I)
    (hL : 2000 ≤ L) (hv : Fintype.card I ≤ 2^(L/1000))
    (hs : ∀ x, p ≤ B.count x + a) (hη : η < 1) (hmargin : (a:ℝ) + 4 ≤ η*p)
    (hw : ∀ i, (B.vars i).card ≤ w)
    (hn : ((p+1)*(2^L)^w)^60 ≤ n)
    (suff : (FormAt n S 2 (2-η) ∧
        Fintype.card I * (max 65536 ⌈2*(p:ℝ)*2^Fintype.card I⌉₊)^8 ≤ 2^L) ∨
      CircuitAt n S 2 (2-η)) :
    (L:ℝ)*d / 2000 ≤ lg S := by
  let X := Ports.Vertex (pairGraph B.vars (Fin (2^L)))
  let T := Target B.vars (Fin (2^L))
  let G := unitPair B.vars (Fin (2^L))
  have hvx : Fintype.card X ≤ n := (B.pair_size hp hw).trans hn
  have ht : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨.inl ⟨0,hp⟩⟩
  have hg : ∀ v, G.degree v ≤ 3 := Ports.degree _
  have hf : G.Spans G.arcs := by
    obtain ⟨U,_,hU,hsp,_⟩ := pair_expanded (s:=B.vars) (fun _ => (0 : Fin (2^L)))
    exact fun t => (hsp t).mono (G.valid_iff.mp hU.1)
  let j := (L/1000)*d
  have hj : 2^j ≤ S := by
    rcases suff with ⟨H,hr⟩|H
    · obtain ⟨r,E,fr,ae,me,hsize,F⟩ := H X T G hvx ht hg hf
      let _ := fr
      let _ := ae
      let _ := me
      have h := B.pair_rank hp hd hu hr hs hη hmargin (F.elim id diagonal_lift)
      by_contra! hlt
      have hle : Fintype.card r + 1 ≤ 2^j := Nat.succ_le_iff.mpr (hsize.trans_lt hlt)
      have hbad := h.trans (Nat.pow_le_pow_left hle _)
      rw [← pow_mul,← pow_mul] at hbad
      apply (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) _).not_ge hbad
      unfold j
      rw [Nat.mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · obtain ⟨W,fw,D,hsize,hD⟩ := H X T G hvx ht hg hf (pairScale B.vars (Fin (2^L))*(p+1))
      let _ := fw
      exact (B.pair_circuit hp (by omega) hu (by omega) hv hs hη hmargin D hD).le.trans hsize
  have hs' : (0:ℝ) < S := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hj)
  apply (two_le hs').mp
  have hfloor : (L:ℝ) ≤ 2000 * (↑(L/1000):ℝ) := by
    exact_mod_cast (show L ≤ 2000*(L/1000) by omega)
  have hbound : (L:ℝ)*d / 2000 ≤ j := by
    unfold j
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hfloor (Nat.cast_nonneg (α:=ℝ) d)]
  apply (two_mono.monotone hbound).trans
  rw [two_nat]
  exact_mod_cast hj

end DirectedSteiner.Lower

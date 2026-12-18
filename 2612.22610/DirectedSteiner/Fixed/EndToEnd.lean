import DirectedSteiner.Fixed.Batch

/-! Appendix C and Section 13. The approximation algorithm runs on actual
unit graphs. The tower and the numerical parameters are fixed before the
input size, the individual code before the lists or the syndrome. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer
open Tradeoff

variable {K Z W : Type} [Field K] [Fintype K] [Fintype W] [DecidableEq W] [Fintype Z]
    {p d b L a C q z : ℕ} {ν β : ℝ} {B : Bounds}
    (T : Tower K q) (E : K ↪ Vec Bit L) (R : Reader (Index K d L) Z W)
    (S : Algorithm B)
    (hp : 2 ≤ p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K)
    (hs : p^4 ≤ b^d) (hz : Fintype.card Z ≤ 2^z)
    (ha : 6 ≤ a) (hν : 0 < ν)
    (ht : ∀ n k : ℕ, 0 < n → two (B.tau n k) ≤ ((C*n^a:ℕ):ℝ))
    (hr : ∀ n k : ℕ, 0 < n → B.ratio n k ≤ ratio a ν n)

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

include T hs hz ha hν ht hr

theorem integer_transfer [Fact q.Prime] (f : ZMod q →+* K)
    (hprime : 4*p*p^40 < q) (hfield : 8*(d*b+1) ≤ q-1) (htime : 2412*a ≤ p)
    (hG : loss d L (68*(d*b+1)^2) z ≤ p)
    (hgap : 804*(p:ℝ)*loss d L (68*(d*b+1)^2) z < (a:ℝ)^(1+ν)) :
    ∀ᶠ N : ℕ in atTop,
      let w := width p (loss d L (68*(d*b+1)^2) z) N
      ∃ (m : ℕ) (A : Code K (d*b) w m) (hslots : digits p N ≤ b^d*w),
        ∀ {V : Fin p → Type} [∀ i, Fintype (V i)], (∀ i, Fintype.card (V i) ≤ N) →
        ∀ (x : ∀ i, V i → ℤ) (t : ℤ), (∀ i v, |x i v| ≤ (N:ℤ)^p) →
          |t| ≤ (p:ℤ)*N^p →
          let X := fun (j : Integer.Trial p (digits p N)) (i : Fin p) (v : V i) =>
            pad f hslots (Integer.vector (p^40) q (by omega : 0 < p)
              (t + (p:ℤ)*N^p).toNat j i (x i v + (N:ℤ)^p).toNat)
          let D := trials A E R S X N hp hl hq
          solves (∃ v : History V, (∑ i, x i (v i)) = t) D ∧
          (S.Deterministic → D.Deterministic) ∧ ∀ t, (D.steps t)^3 ≤ N^p := by
  let G := loss d L (68*(d*b+1)^2) z
  have hg : 1 ≤ G := by unfold G loss; omega
  let k := (q-1)*q^2+1
  filter_upwards [fit hp hg hG ha hν hgap,integer_time htime ha C,
    eventually_ge_atTop (2^(k*(p*G)) : ℕ)] with N hfit hcost hlarge
  intro w
  obtain ⟨hw,hsize,hdig,_,hratio⟩ := hfit
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hlarge
  have hkw : k ≤ w := (Nat.le_div_iff_mul_le (show 0 < p*G by positivity)).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge)
  have hu : (q-1)*q^2 < 8*(d*b+1)*w :=
    lt_of_lt_of_le (show (q-1)*q^2 < w from hkw)
      (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨m,_,hm,⟨A⟩⟩ := shortened T hfield hw hu
  have hslots : digits p N ≤ b^d*w := fits hs hdig
  refine ⟨m,A,hslots,?_⟩
  intro V inst hv x t hx htarget X D
  obtain ⟨hsolve,hdet,hsteps⟩ := batch A E R S hp hl hq X (fun _ => hv) hN hm hz hsize
    hratio ht hr
  refine ⟨?_,hdet,fun u => (Nat.pow_le_pow_left (hsteps u) 3).trans hcost.2⟩
  have hiff : (∃ j, ∃ v : History V, (∑ i, X j i (v i)) = 0) ↔
      ∃ v : History V, (∑ i, x i (v i)) = t := by
    rw [exists_comm]
    refine exists_congr fun v => ?_
    have he := Integer.integer_lists (by omega) (by positivity) hprime (N^p) hcost.1 x t
      (by simpa only [Nat.cast_pow] using hx) (by simpa only [Nat.cast_pow] using htarget) v
    simp only [Nat.cast_pow] at he
    refine Iff.trans ?_ he.symm
    exact exists_congr fun j => pad_sum f hslots fun i =>
      Integer.vector (p^40) q (by omega : 0 < p) (t + (p:ℤ)*N^p).toNat j i
        (x i (v i) + (N:ℤ)^p).toNat
  rw [← hiff]
  exact hsolve

theorem syndrome_transfer (f : ZMod 2 →+* K)
    (hfield : 16*(d*b+1) ≤ q) (htime : 804*(a:ℝ) < β*p)
    (hG : loss d L (q^3) z ≤ p)
    (hgap : 804*(p:ℝ)*loss d L (q^3) z < (a:ℝ)^(1+ν)) :
    ∀ᶠ s : ℕ in atTop,
      let l := (s+p-1)/p
      let N := 2^l
      let w := width p (loss d L (q^3) z) N
      ∃ (m : ℕ) (A : Code K (d*b) w m) (g : Fin s → Fin p),
        (∀ i, (Syndrome.part g i).card ≤ l) ∧
        ∀ r : ℕ, r ≤ s → ∃ hslots : r ≤ b^d*w,
        ∀ (v : ℕ) (Y : Fin s → Vec (ZMod 2) r) (t : Vec (ZMod 2) r),
          let X := fun (u : ↥(Syndrome.weights g v)) (i : Fin p) (D : ↥(Syndrome.choices g u.val i)) =>
            pad f hslots (Syndrome.entry Y t (by omega : 0 < p) i D.val)
          let D := trials A E R S X N hp hl hq
          solves (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = t) D ∧
          (S.Deterministic → D.Deterministic) ∧ ∀ t, (D.steps t : ℝ) ≤ two (β*s) := by
  have hg : 1 ≤ loss d L (q^3) z := by unfold loss; omega
  obtain ⟨k,hfit⟩ := eventually_atTop.1 (fit hp hg hG ha hν hgap)
  filter_upwards [syndrome_time hp ha htime C,eventually_ge_atTop (k*p)] with s hcost hlarge
  intro l N w
  have hp₀ : 0 < p := by omega
  have hkl : k ≤ l := (Nat.le_div_iff_mul_le hp₀).mpr (by omega)
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨hw,hsize,_,hwidth,hratio⟩ := hfit N (hkl.trans Nat.lt_two_pow_self.le)
  have hdim : s ≤ p*Nat.log 2 N := by
    rw [show Nat.log 2 N = l from Nat.log_pow (by decide) _]
    have := Nat.mod_add_div (s+p-1) p
    have := Nat.mod_lt (s+p-1) hp₀
    unfold l
    omega
  obtain ⟨m,_,hm,⟨A⟩⟩ := ag T hfield hw
  obtain ⟨g,hparts⟩ := Syndrome.balanced hp₀ s
  refine ⟨m,A,g,hparts,?_⟩
  intro r hrange
  have hslots : r ≤ b^d*w := fits hs (hrange.trans (hdim.trans hwidth))
  refine ⟨hslots,?_⟩
  intro v Y t X D
  have hv (u : ↥(Syndrome.weights g v)) (i : Fin p) :
      Fintype.card ↥(Syndrome.choices g u.val i) ≤ N := by
    rw [Fintype.card_coe]
    exact (Syndrome.enumeration g v l hparts).2 u.val i
  obtain ⟨hsolve,hdet,hsteps⟩ := batch A E R S hp hl hq X hv hN hm hz hsize hratio ht hr
  refine ⟨?_,hdet,?_⟩
  · have hiff : (∃ u, ∃ z : History (fun i => ↥(Syndrome.choices g u.val i)),
        (∑ i, X u i (z i)) = 0) ↔
        ∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = t := by
      rw [Syndrome.decoding g hp₀ v Y t]
      constructor
      · rintro ⟨u,z,hz⟩
        exact ⟨u.val,u.property,fun i => (z i).val,fun i => (z i).property,
          (pad_sum f hslots (fun i => Syndrome.entry Y t hp₀ i (z i).val)).mp hz⟩
      · rintro ⟨u,hu,z,hmem,hz⟩
        exact ⟨⟨u,hu⟩,fun i => ⟨z i,hmem i⟩,
          (pad_sum f hslots (fun i => Syndrome.entry Y t hp₀ i (z i))).mpr hz⟩
    rw [← hiff]
    exact hsolve
  · intro u
    have hb := hsteps u
    rw [Fintype.card_coe] at hb
    apply le_trans _ (hcost g v hparts)
    exact_mod_cast hb

end DirectedSteiner.Fixed.Transfer

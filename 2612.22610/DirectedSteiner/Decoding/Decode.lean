import DirectedSteiner.Decoding.Rate
import DirectedSteiner.Decoding.Schedule
import DirectedSteiner.Decoding.Trial

/-! Product transfer for binary syndrome decoding. The procedure runs every
admissible pair, with bounded time on every tape. Its only tuning parameter
is a threshold for exhaustive search on finitely many small dimensions. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Decoding
open Tradeoff Fixed.Syndrome

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {s r : ℕ} {B : Bounds} (A : Algorithm B)
  (hr : r ≤ s) (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2)

def test (t : Pair s) :=
  Decision.combine fun w : ↥(weights (partition t) v) =>
    attempt A t (vectors hr Y b t w.val) (cutoff s)

def batch := Decision.combine fun i : candidates s => test A hr v Y b (select i)

def brute : Decision where
  Tape := Unit
  finite := inferInstance
  nonempty := inferInstance
  accept _ := (univ.filter fun U : Finset (Fin s) => U.card ≤ v ∧ (∑ j ∈ U, Y j) = b).Nonempty
  steps _ := 2^s * (s+1)^3

def solve (s₀ : ℕ) := if s₀ ≤ s then batch A hr v Y b else brute v Y b

private theorem combine_often {J : Type} [Fintype J] [DecidableEq J]
    {D : J → Decision} (j : J) (hj : Often (D j).accept) :
    Often (Decision.combine D).accept := by
  let T (i : J) := univ.filter fun t => i = j → (D i).accept t
  have sub : Fintype.piFinset T ⊆ univ.filter (fun t => (Decision.combine D).accept t) := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,j,(mem_filter.mp (Fintype.mem_piFinset.mp ht j)).2 rfl⟩
  have rest : ∏ i ∈ univ.erase j, (T i).card =
      ∏ i ∈ univ.erase j, Fintype.card (D i).Tape := by
    refine prod_congr rfl fun i hi => ?_
    simp [T,(mem_erase.mp hi).1]
  unfold Often
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card sub))
  change 2 * Fintype.card (∀ i, (D i).Tape) ≤ 3 * (Fintype.piFinset T).card
  rw [Fintype.card_piFinset,Fintype.card_pi,
    ← mul_prod_erase _ (fun i => (T i).card) (mem_univ j),rest,
    ← mul_prod_erase _ (fun i => Fintype.card (D i).Tape) (mem_univ j),
    ← mul_assoc,← mul_assoc,show T j = univ.filter (D j).accept by simp [T]]
  exact Nat.mul_le_mul_right _ hj

private theorem test_spec (t : Pair s) (hz : 0 < cutoff s) (hf : fits t) :
    let R := test A hr v Y b t
    let yes := ∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b
    (∀ w, R.accept w → yes) ∧ (A.Deterministic → R.Deterministic) ∧
    (∀ w, R.steps w ≤ 2^(7251*cutoff s)) ∧
    (covers B t → yes → Often R.accept) := by
  obtain ⟨hw,hc⟩ := weights_bound t hf v
  let J := ↥(weights (partition t) v)
  let R (j : J) := attempt A t (vectors hr Y b t j.val) (cutoff s)
  have H (j : J) := trial A t (vectors hr Y b t j.val) hz (hc j.val) hf.1 hf.2.1
  refine ⟨?_,fun ha => Decision.deterministic (R:=R) (fun j => (H j).2.1 ha),?_,?_⟩
  · rintro w ⟨j,hj⟩
    exact (original hr v Y b t).mpr ⟨j,(H j).1 (w j) hj⟩
  · intro w
    apply (Decision.combine_cost (R:=R) (fun j => (H j).2.2.1) w).trans
    have hj : Fintype.card J ≤ 2^cutoff s := by simpa only [J,Fintype.card_coe] using hw
    exact (Nat.mul_le_mul_right _ hj).trans_eq (by rw [← pow_add]; congr 1; omega)
  · intro he hy
    obtain ⟨j,hj⟩ := (original hr v Y b t).mp hy
    exact combine_often (D:=R) j ((H j).2.2.2 he hj)

theorem batch_bound (hs : 0 < s) (hz : SAT.bits s ≤ cutoff s)
    (ht : ∃ t : Pair s, fits t ∧ covers B t) :
    let R := batch A hr v Y b
    Fixed.Transfer.solves (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b) R ∧
    (A.Deterministic → R.Deterministic) ∧ ∀ w, R.steps w ≤ 2^(10000*cutoff s) := by
  obtain ⟨hn,hf,ha⟩ := listing hs hz
  have hpos : 0 < cutoff s := by have := SAT.bits_lower hs; omega
  let R (i : candidates s) := test A hr v Y b (select i)
  have H (i : candidates s) := test_spec A hr v Y b (select i) hpos (hf i)
  refine ⟨⟨?_,?_⟩,fun h => Decision.deterministic (R:=R) (fun i => (H i).2.1 h),?_⟩
  · rintro w ⟨i,hi⟩
    exact (H i).1 (w i) hi
  · intro hy
    obtain ⟨t,ht,he⟩ := ht
    obtain ⟨i,rfl⟩ := ha t ht
    exact combine_often (D:=R) i ((H i).2.2.2 he hy)
  · intro w
    apply (Decision.combine_cost (R:=R) (fun j => (H j).2.2.1) w).trans
    rw [Fintype.card_coe]
    apply (Nat.mul_le_mul_right _ hn).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sdproduct {θ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 1) (H : Product B θ) :
    ∃ s₀ : ℕ,
      (∀ s r : ℕ, ∀ hr : r ≤ s, ∀ (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2),
        let R := solve A hr v Y b s₀
        Fixed.Transfer.solves (∃ U : Finset (Fin s), U.card ≤ v ∧ (∑ j ∈ U, Y j) = b) R ∧
        (A.Deterministic → R.Deterministic)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℕ in atTop, ∀ r : ℕ, ∀ hr : r ≤ s,
        ∀ (v : ℕ) (Y : Fin s → Fin r → ZMod 2) (b : Fin r → ZMod 2),
          let R := solve A hr v Y b s₀
          ∀ w, (R.steps w:ℝ) ≤ two (δ*s) := by
  let P : Saving := ⟨θ,θ,hθ,le_rfl,hu⟩
  have ready : ∀ᶠ s : ℕ in atTop, 0 < s ∧ SAT.bits s ≤ cutoff s ∧
      ∃ t : Pair s, fits t ∧ covers B t := by
    filter_upwards [successful P B,rate P H,subexp (δ:=1) zero_lt_one,
      eventually_gt_atTop (0:ℕ)] with s h hr hz hs
    exact ⟨hs,hz.1,h hr⟩
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp ready
  refine ⟨s₀,?_,?_⟩
  · intro s r hr v Y b
    dsimp only [solve]
    split
    · rename_i h
      obtain ⟨hp,hz,ht⟩ := hs₀ s h
      have hc := batch_bound A hr v Y b hp hz ht
      exact ⟨hc.1,hc.2.1⟩
    · refine ⟨⟨?_,?_⟩,fun _ => inferInstanceAs (Subsingleton Unit)⟩
      · rintro _ ⟨U,hU⟩
        exact ⟨U,(mem_filter.mp hU).2⟩
      · rintro ⟨U,hU⟩
        have ha (w : (brute v Y b).Tape) : (brute v Y b).accept w :=
          ⟨U,mem_filter.mpr ⟨mem_univ _,hU⟩⟩
        unfold Often
        rw [filter_true_of_mem (fun w _ => ha w),card_univ]
        omega
  · intro δ hd
    filter_upwards [subexp hd,eventually_ge_atTop s₀] with s hb hs r hr v Y b
    have he : solve A hr v Y b s₀ = batch A hr v Y b := ite_eq_left hs
    let ok (Z : Decision) := ∀ w, (Z.steps w:ℝ) ≤ two (δ*s)
    change ok (solve A hr v Y b s₀)
    rw [he]
    intro w
    obtain ⟨hp,hz,ht⟩ := hs₀ s hs
    apply le_trans _ (two_mono.monotone hb.2)
    rw [show (10000:ℝ)*↑(s / slack s) = (↑(10000*cutoff s:ℕ):ℝ) by
      rw [Nat.cast_mul,Nat.cast_ofNat]; rfl,two_nat]
    exact_mod_cast (batch_bound A hr v Y b hp hz ht).2.2 w

end DirectedSteiner.Decoding

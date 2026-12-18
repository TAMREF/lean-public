import DirectedSteiner.Decoding.Vectors
import DirectedSteiner.Fixed.Batch

/-! A time-capped run on a vector-sum instance in the curve construction. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Decoding
open Tradeoff VectorTest SAT

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {s : ℕ} {B : Bounds} (A : Algorithm B) (t : Pair s)
  {V : Fin t.h → Type} [∀ i, Fintype (V i)] (X : ∀ i, V i → Fin s → ZMod 2)

def attempt (z : ℕ) : Decision :=
  let P := VectorTest.game t.data X
  let R := A.operate P.unitGraph ⟨Ports.degree _, Ports.unit_cost _, P.unit_feasible,
    (VectorTest.laws t.data X t.positive t.input).terminals⟩
  R.inspect (fun D => (P.inspect (P.denormalize D)).Nonempty)
    (VectorTest.work t.data X) (some (2^z))

private theorem time_bound {n w z : ℕ} (hz : 0 < z) (hn : 0 < n) (hw : 0 < w)
    (hn' : lg n ≤ 1207*(z:ℝ)) (hw' : lg w ≤ 1207*(z:ℝ)) :
    w + n^6 + 2^z ≤ 2^(7250*z) := by
  have bound (m : ℕ) (hm : 0 < m) (h : lg m ≤ 1207*(z:ℝ)) : m ≤ 2^(1207*z) := by
    have he := two_mono.monotone h
    rw [two_log (by positivity),show 1207*(z:ℝ) = (↑(1207*z:ℕ):ℝ) by push_cast; ring,
      two_nat] at he
    exact_mod_cast he
  have hsum : w+n^6 ≤ 2^(7242*z+1) := by
    apply Clique.sum_power (by decide)
    · exact (bound w hw hw').trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Nat.pow_le_pow_left (bound n hn hn') 6).trans_eq
        (by rw [← pow_mul]; congr 1; omega)
  exact (Clique.sum_power (by decide) hsum
    (Nat.pow_le_pow_right (by decide) (by omega : z ≤ 7242*z+1))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem recover {ρ : ℝ} (hr : 0 ≤ ρ) (hg : 3*((t.h:ℝ)+1)*ρ < 2^t.u)
    {D : Finset (VectorTest.game t.data X).UnitEdge}
    (hd : (VectorTest.game t.data X).unitGraph.Approx ρ D)
    (v : History V) (hv : (∑ i, X i (v i)) = 0) :
    ((VectorTest.game t.data X).inspect ((VectorTest.game t.data X).denormalize D)).Nonempty := by
  have H := VectorTest.laws t.data X t.positive t.input
  obtain ⟨T,ht,hs,hc⟩ := Protocol.unit_complete H ((VectorTest.identity t.data X v).mpr hv)
  have hcmp := hd.compare ht hs
  rw [Protocol.unitGraph,Ports.unit_cost,Ports.unit_cost] at hcmp
  have : Nonempty (t.data.Sinks t.h) := Fintype.card_pos_iff.mp H.terminals
  have he := SAT.threshold (h:=t.h) (K:=t.data.K) (U:=t.u) (vars_pos s) (degree_pos s) H.pos
  rw [t.data.field] at he
  apply Protocol.partial_recovery H hd.1
  rw [Layered.full _ hd.2.1,he]
  apply (hcmp.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hr)).trans_lt
  exact full_ratio (Protocol.budget_pos H) t.data.loss_bound.1 t.data.loss_bound.2 hr hg

theorem trial {z : ℕ} (hz : 0 < z)
    (hv : ∀ i, Fintype.card (V i) ≤ 2^(3*blocks s t.h))
    (h1 : s ≤ t.h*z) (h2 : t.h*t.u*overhead s ≤ z) :
    let R := attempt A t X z
    (∀ w, R.accept w → ∃ v : History V, (∑ i, X i (v i)) = 0) ∧
    (A.Deterministic → R.Deterministic) ∧
    (∀ w, R.steps w ≤ 2^(7250*z)) ∧
    ((∀ n k : ℕ, 0 < n → 0 < k → lg n ≤ t.timeExponent → lg k ≤ t.termExponent →
       B.tau n k ≤ z ∧ lg (3*((t.h:ℝ)+1)) + B.lam n k < t.u) →
      (∃ v : History V, (∑ i, X i (v i)) = 0) → Often R.accept) := by
  let P := VectorTest.game t.data X
  let n := Fintype.card P.UnitNode
  let k := Fintype.card (t.data.Sinks t.h)
  have hu : UnitInstance P.unitGraph := ⟨Ports.degree _,Ports.unit_cost _,P.unit_feasible,
    (VectorTest.laws t.data X t.positive t.input).terminals⟩
  let run := A.operate P.unitGraph hu
  obtain ⟨_,hk,hkn,hw,hterm,hcost⟩ := VectorTest.bounds t.data X t.positive t.size hv
  have hn : 0 < n := hk.trans_le hkn
  obtain ⟨hvn,hvw⟩ := max_le_iff.mp hcost
  refine ⟨?_,fun ha => ha P.unitGraph hu,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv⟩ := hw.2.2.2
    exact ⟨v,(VectorTest.identity t.data X v).mp
      (Protocol.verified (P:=P) (A:=P.denormalize (run.output w)) (v:=v) hv).1⟩
  · intro w
    have hlim : t.timeExponent ≤ 1207*(z:ℝ) := by
      have hs : (s:ℝ)/t.h ≤ z := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr t.positive),mul_comm]
        exact_mod_cast h1
      have hu : t.termExponent ≤ z := by unfold Pair.termExponent; exact_mod_cast h2
      unfold Pair.timeExponent
      linarith
    exact (Run.limited run (test:=fun D => (P.inspect (P.denormalize D)).Nonempty)
      (work:=VectorTest.work t.data X) (t:=2^z) w).trans
        (time_bound hz hn hw (hvn.trans hlim) (hvw.trans hlim))
  · rintro h ⟨v,hv⟩
    obtain ⟨ht,hg⟩ := h n k hn hk hvn hterm
    have hcut : two (B.tau n k) ≤ (↑(2^z:ℕ):ℝ) := by
      have he := two_mono.monotone ht
      rw [two_nat] at he
      exact_mod_cast he
    apply run.good.mono
    intro w hw
    refine ⟨min_eq_right (Nat.cast_le.mp ((run.worst w).trans hcut)),hw.1,hw.2.1,?_⟩
    exact recover t X (B.ratio_pos n k).le (B.ratio_gap hg) hw v hv

end DirectedSteiner.Decoding

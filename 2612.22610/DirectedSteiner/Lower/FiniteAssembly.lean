import DirectedSteiner.Lower.TestProjection
import DirectedSteiner.Lower.CopyTests
import DirectedSteiner.Lower.EndpointTests
import DirectedSteiner.Lower.BaseTests

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

variable {j s : ℕ}

def RoundsTo (G : Net V) (ρ : ℝ) (x : Vector V) :=
  ∀ c : Cost V, ∃ A, G.Tree A ∧ c.bill A ≤ ρ * c.value x G.arcs

private theorem room (a b t : ℕ) :
    a^2 + (2*a^2*(1+b) + (rowSpace a*t + a^2)) ≤ rowSpace a*(1 + b + t) := by
  unfold rowSpace
  ring_nf
  omega

set_option linter.unusedSectionVars false in
theorem Represents.imp {m n : ℕ} {P Q : Vector V → Prop}
    (h : Represents G m P) (hs : m ≤ n) (hq : ∀ x, P x → Q x) :
    Represents G n Q := by
  obtain ⟨J,E,f,a,m,hj,L,b,Y,π,hY,hZ⟩ := h
  exact ⟨J,E,f,a,m,hj.trans hs,L,b,Y,π,hY,fun z hz he => hq _ (hZ z hz he)⟩

theorem basic_lp (hk : 2 ≤ G.terminals.card) (hj : 0 < j) :
    Represents G (sequenceSpace G j 1)
      (fun x => (∃ C, Basic G hj x C) ∧ RoundsTo G
        (((j:ℝ)+1) * (batches G.terminals.card * (2*j*
          (⌈(G.terminals.card:ℝ)^(j:ℝ)⁻¹⌉₊ : ℝ))) + 1) x) := by
  let n := Fintype.card V
  let k := G.terminals.card
  let m := 2*n^2*(1+k) + rowSpace n * indices V j
  have h : Represents G (n^2 + m) (fun x => ∃ C, Basic G hj x C) := by
    refine project ?_
    intro J _ A ha
    choose C hc _ using fun i => basic_exact (ha i) (card_pos.mp (by omega)) hj
    have hb := base_tests fun i => (hc i).1
    have ht := copy_tests fun i => (hc i).2
    exact (hb.both ht).imp le_rfl fun w _ hh => ⟨combo w C,hh.1,hh.2⟩
  refine h.imp ?_ ?_
  · unfold sequenceSpace
    rw [one_mul]
    exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right ..) _) _).trans
      (room n k (indices V j))
  · rintro x ⟨C,hC⟩
    exact ⟨⟨C,hC⟩,fun c => ⟨_,up hk hj hC c⟩⟩

theorem uniform_lp (hk : 2 ≤ G.terminals.card) (hj : 0 < j) :
    Represents G (sequenceSpace G j (batches G.terminals.card))
      (fun x => (∃ C, Uniform G hj x C) ∧ RoundsTo G
        (25*(j:ℝ)^3*(G.terminals.card:ℝ)^(j:ℝ)⁻¹) x) := by
  let n := Fintype.card V
  let k := G.terminals.card
  let m := 2*n^2*(1+k) + batches k * (rowSpace n * indices V j)
  have h : Represents G (n^2 + m) (fun x => ∃ C, Uniform G hj x C) := by
    refine project ?_
    intro J _ A ha
    choose C hc _ using fun i => uniform_exact (ha i) (card_pos.mp (by omega)) hj
    have hb := base_tests fun i => (hc i).1
    have ht := Tests.all (n:=rowSpace n * indices V j) (range (batches k))
      (fun b w => (combo w (fun i => C i b)).Constraints G (blend w (fun i => incidence (A i)))
        (varying k hj b))
      (fun b h => copy_tests fun i => (hc i).2 b (mem_range.mp h))
    rw [card_range] at ht
    exact (hb.both ht).imp le_rfl fun w _ hh =>
      ⟨fun b => combo w (fun i => C i b),hh.1,fun b hl => hh.2 b (mem_range.mpr hl)⟩
  refine h.imp ?_ ?_
  · unfold m
    rw [mul_left_comm (batches k)]
    exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right ..) _) _).trans
      (room n k (batches k * indices V j))
  · rintro x ⟨C,hC⟩
    exact ⟨⟨C,hC⟩,fun c => ⟨_,uniformup hk hj hC c⟩⟩

theorem endpoint_lp (hk : 0 < G.terminals.card) (hs : 0 < s) :
    Represents G (endpointSpace G s)
      (fun x => (∃ p, Endpoint.LP G s x p) ∧ RoundsTo G
        (((Endpoint.groups G.terminals.card s:ℝ)+1)*batches G.terminals.card+1) x) := by
  let n := Fintype.card V
  let k := G.terminals.card
  let m := 2*n^2*(1+k) + (rowSpace n * (Endpoint.system G s).size + n^2)
  have h : Represents G (n^2 + m) (fun x => ∃ p, Endpoint.LP G s x p) := by
    refine project ?_
    intro J _ A ha
    choose p hp _ using fun i => Endpoint.represents (ha i) (card_pos.mp hk) hs
    have hb := base_tests fun i => (hp i).base
    exact (hb.both (endpoint_tests hp)).imp le_rfl fun w _ hh => ⟨combineRows w p,hh.2 hh.1⟩
  refine h.imp (room n k (Endpoint.system G s).size) ?_
  rintro x ⟨p,hp⟩
  exact ⟨⟨p,hp⟩,fun c => ⟨_,Endpoint.endupper hp c⟩⟩

end DirectedSteiner.Rounding.FiniteLP

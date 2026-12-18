import DirectedSteiner.Rounding.Traversal
import DirectedSteiner.Weights.Fast
import DirectedSteiner.Endpoint.Endpoint

/-! Finite row and traversal counts. One node row accommodates the capacity, label vector, arc flow, bounds, conservation tests and the parent equations. Traversals count summary visits rather than bit operations. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type} [Fintype V] {G : Net V} {j s : ℕ}

def rowSpace (n : ℕ) := 8 + 8*n + 4*n^2
def indices (V : Type) [Fintype V] (j : ℕ) := ∑ i ∈ range (j+1), (words V i).card

def sequenceSpace (G : Net V) (j a : ℕ) :=
  rowSpace (Fintype.card V) * (1 + G.terminals.card + a*indices V j)

def endpointSpace (G : Net V) (s : ℕ) :=
  rowSpace (Fintype.card V) * (1 + G.terminals.card + (Endpoint.system G s).size)

theorem arc_count (G : Net V) : G.arcs.card ≤ Fintype.card V ^ 2 := by
  simpa [Fintype.card_prod,pow_two] using (card_le_univ G.arcs)

theorem batches_le (G : Net V) : batches G.terminals.card ≤ Fintype.card V :=
  Nat.clog_le_of_le_pow ((card_le_univ _).trans Nat.lt_two_pow_self.le)

theorem sequence_size {a : ℕ} (ha : a ≤ Fintype.card V) (hj : j ≤ batches G.terminals.card) :
    sequenceSpace G j a ≤ rowSpace (Fintype.card V) *
      (1+Fintype.card V+Fintype.card V*(Fintype.card V+1)) * Fintype.card V^j := by
  let : Nonempty V := ⟨G.root⟩
  have hj' := hj.trans (batches_le _)
  have ht := card_le_univ G.terminals
  have hp : 0 < Fintype.card V ^ j := pow_pos Fintype.card_pos _
  rw [sequenceSpace,mul_assoc,add_mul]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · exact (Nat.add_le_add_left ht _).trans (Nat.le_mul_of_pos_right _ hp)
  · rw [mul_assoc]
    exact Nat.mul_le_mul ha ((layers _).trans (Nat.mul_le_mul_right _ (by omega)))

theorem endpoint_size (hk : 0 < G.terminals.card) (hs : 0 < s)
    (hu : s ≤ Endpoint.depth G.terminals.card) :
    endpointSpace G s ≤ rowSpace (Fintype.card V) * (1 + Fintype.card V +
      (Fintype.card V+1)^(48*2^s*Endpoint.groups G.terminals.card s)) := by
  have he := Endpoint.nodes hk hs hu
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_left (card_le_univ _) _)
    ((Nat.le_add_right ..).trans he))

theorem endpoint_scan (G : Net V) (c : Cost V) (s : ℕ) (p : Endpoint.Point V) :
    (Endpoint.trial G c s p).visits ≤ (Endpoint.system G s).size ^ 2 := by
  have hh (a : Gamble V) : a.height ≤ a.nodes := by
    induction a with
    | pure => exact le_rfl
    | joint a b ih jh | mix _ _ _ a b ih jh =>
      rw [Gamble.height,Gamble.nodes]; omega
  have eq : ∀ E : Endpoint.System V, ∀ q, (E.draw G c q).nodes = E.size := by
    intro E q
    induction E generalizing q <;> simp [Endpoint.System.draw,Endpoint.System.size,
      Gamble.select,Gamble.skip,Gamble.nodes, *]
  apply (Gamble.visit_bound _).trans
  rw [sq,← eq _ p]
  exact Nat.mul_le_mul_left _ (hh _)

end DirectedSteiner.Rounding

import DirectedSteiner.SAT.Vertices

/-! A dense scan model. Test ordered pairs of ordinary vertices against
local assignment slots or test-response pairs. For each such item allow
an eight-fold table scan and a coordinate scan. The port graph and
recovery use a fourth-power scan of the unit vertices. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


def scan (m t h x c a v n : ℕ) :=
  m^8*(t+1)*((h*x+c*a)*v^2) + n^4

theorem scan_le {m t h x c a v n P : ℕ}
    (hp : 2 ≤ P) (hm : m ≤ P^2) (ht : t ≤ m^76) (hh : h ≤ P) (hx : x ≤ P)
    (hc : c ≤ P) (ha : a ≤ P) (hv : v ≤ P^5) (hn : n ≤ P^50) :
    scan m t h x c a v n ≤ P^201 := by
  have h₁ : t+1 ≤ P^153 := Clique.sum_power hp
    (ht.trans ((Nat.pow_le_pow_left hm 76).trans_eq (pow_mul P 2 76).symm))
    (Nat.one_le_pow _ _ (by omega))
  have h₂ : h*x+c*a ≤ P^3 := Clique.sum_power hp
    ((Nat.mul_le_mul hh hx).trans_eq (sq _).symm) ((Nat.mul_le_mul hc ha).trans_eq (sq _).symm)
  apply Clique.sum_power hp (k:=200)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hm 8) h₁)
      (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left hv 2))).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · exact (Nat.pow_le_pow_left hn 4).trans_eq (pow_mul P 50 4).symm

set_option synthInstance.maxSize 1024
namespace Design

variable {s U h : ℕ} (B : Design s U)
variable (F : Formula s) (h : ℕ) [NeZero h]

def work := scan (tableSize s) (Fintype.card B.T) h (2^(3*blocks s h))
  (Fintype.card B.C) (Fintype.card (B.A h)) (Fintype.card (B.Vertices F h))
    (Fintype.card (B.Nodes₁ F h))

theorem work_bound (hs : h ≤ s) : B.work F h ≤ extent s h U ^ 201 := by
  have hh := NeZero.pos h
  have sp := hh.trans_le hs
  have he := B.lower_extent sp hh
  have hc := (B.tests_le sp).trans (B.bounded_sinks sp hh)
  have ha := B.responses_le.trans (B.bounded_sinks sp hh)
  apply scan_le (by omega) (B.table_bound.trans (Nat.pow_le_pow_left hc 2)) _
    (by omega) (raw_choices ..) hc ha (B.ordinary F h hs) (B.unit_bound F h hs)
  rw [B.dim]
  exact Encoding.enumerable (table_large sp)

theorem work_pos (hs : 0 < s) : 0 < B.work F h := by
  have hn := (B.input_bound F h hs).trans (B.ports F h)
  have hp : 0 < Fintype.card (B.Nodes₁ F h) := by omega
  unfold work scan
  positivity

end Design
end DirectedSteiner.SAT

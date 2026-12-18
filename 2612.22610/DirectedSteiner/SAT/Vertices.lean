import DirectedSteiner.SAT.Size
import DirectedSteiner.Clique.Polynomial

/-! Count vertices before and after unit-cost conversion. The ordinary
network embeds in the unit network by selecting port zero. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


theorem vertex_count {h P x y k : ℕ} (hp : 2 ≤ P) (hh : 2*h+1 ≤ P)
    (hz : x ≤ P) (hv : y ≤ P) (hk : k ≤ P) :
    (h+1)*x + (h*(x*y)+k*(2*h+1)) ≤ P^5 := by
  have h₁ : h+1 ≤ P := by omega
  have h₂ : h ≤ P := by omega
  have h₃ := Nat.mul_le_mul hz hv
  have h₄ : P*P ≤ P^3 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  apply Clique.sum_power hp (k:=4)
  · exact ((Nat.mul_le_mul h₁ hz).trans h₄).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  apply Clique.sum_power hp (k:=3)
  · exact (Nat.mul_le_mul h₂ h₃).trans_eq (by ring)
  · exact (Nat.mul_le_mul hk hh).trans h₄

theorem raw_choices (s h U : ℕ) : 2^(3*blocks s h) ≤ extent s h U :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)

set_option synthInstance.maxSize 8192
namespace Design

variable {s U h : ℕ} (B : Design s U)
variable (F : Formula s) (h : ℕ) [NeZero h]

theorem ordinary (hs : h ≤ s) :
    Fintype.card (B.Vertices F h) ≤ extent s h U ^ 5 := by
  have hh := NeZero.pos h
  have sp := hh.trans_le hs
  have he := (B.lower_extent sp hh)
  have hz := (B.alphabet_pos sp).trans_le B.output
  refine (Protocol.vertices_bound (W:=B.W) (C:=B.C) (V:=F.Choice (h:=h))
    (fun i => F.choices i) hz).trans ?_
  exact vertex_count (by omega) (by omega) (B.bounded_states sp) (raw_choices ..)
    (B.bounded_sinks sp hh)

theorem terminals : Fintype.card (B.Sinks h) ≤ Fintype.card (B.Vertices F h) :=
  Fintype.card_le_of_injective _ (B.reduction F h).graph.term.injective

instance nodeFinite : Fintype (B.Nodes₁ F h) :=
  inferInstanceAs (Fintype (Ports.Vertex (B.reduction F h).graph))

theorem ports : Fintype.card (B.Vertices F h) ≤ Fintype.card (B.Nodes₁ F h) := by
  let f : B.Vertices F h → B.Nodes₁ F h := fun x => Ports.stop (B.reduction F h).graph x 0
  exact Fintype.card_le_of_injective f (fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).1)

theorem input_bound (hs : 0 < s) : 4*s ≤ Fintype.card (B.Vertices F h) :=
  B.lower.trans ((B.tests_le hs).trans (B.terminals F h))

theorem unit_bound (hs : h ≤ s) : Fintype.card (B.Nodes₁ F h) ≤ extent s h U ^ 50 := by
  have sp := (NeZero.pos h).trans_le hs
  have hn := B.input_bound F h sp
  apply (Protocol.bounded (B.laws F h sp)).2.1.trans
  apply (Clique.port_size (show 3 ≤ Fintype.card (B.Vertices F h) by omega)).trans
  exact (Nat.pow_le_pow_left (B.ordinary F h hs) 10).trans_eq (pow_mul _ 5 10).symm

theorem inspections (X : Finset (B.Edges F h)) :
    ((B.reduction F h).candidates ((B.reduction F h).denormalize X)).card ≤
      Fintype.card (B.Nodes₁ F h) :=
  (Protocol.inspections _ _).trans (B.ports F h)

end Design
end DirectedSteiner.SAT

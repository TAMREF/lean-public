import DirectedSteiner.Lower.ShortDesign

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Short

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s U : ℕ} (B : Model s U) (F : Formula s) (h : ℕ) [NeZero h] (hs : 0 < s)

theorem complete (hf : F.Sat) :
    ∃ X, (reduction B F h hs).unitGraph.Tree X ∧ (reduction B F h hs).unitGraph.Spans X ∧
      X.card ≤ (reduction B F h hs).budget := by
  obtain ⟨v,hv⟩ := (F.sat_iff h).mp hf
  exact Protocol.unit_complete (laws B F h hs) ((identity B F h hs v).mpr hv)

theorem correct (X : Finset (Edges B F h hs)) {a} (ha : a ∈ extract B F h hs X) :
    F.Satisfies a := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact F.verified ((identity B F h hs v).mp (Protocol.verified hv).1)

theorem recover {X : Finset (Edges B F h hs)} (ok : (reduction B F h hs).unitGraph.Valid X)
    (hc : (X.card:ℝ) < (reduction B F h hs).unitGraph.fraction X *
      (reduction B F h hs).budget / ((h+1:ℝ) * loss (bits s*2) (order s) U)) :
    (extract B F h hs X).Nonempty := by
  have H := laws B F h hs
  apply Finset.Nonempty.image
  apply Protocol.partial_recovery H ok
  have hl : 0 < bits s := by have := bits_lower hs; omega
  have ht := threshold (h:=h) (K:=B.K) (U:=U) hl B.N.pos H.pos
  have hK : Fintype.card B.K = order s := field_size B.E
  rw [hK] at ht
  rw [ht]
  exact hc

theorem gap {ρ : ℝ} (hp : 0 ≤ ρ) (hg : 3*((h:ℝ)+1)*ρ < 2^U)
    {X : Finset (Edges B F h hs)} (hx : (reduction B F h hs).unitGraph.Approx ρ X) :
    (extract B F h hs X).Nonempty ↔ F.Sat := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,correct B F h hs X ha⟩
  intro hf
  obtain ⟨T,ht,hs',hc⟩ := complete B F h hs hf
  have hv := hx.compare ht hs'
  rw [Protocol.unitGraph,Ports.unit_cost,Ports.unit_cost] at hv
  have hm := laws B F h hs
  have : Nonempty (Terminal h (W B) (C B)) := Fintype.card_pos_iff.mp hm.terminals
  apply recover B F h hs hx.1
  rw [Layered.full _ hx.2.1]
  apply (hv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp)).trans_lt
  have hh := B.N.half
  have hK : Fintype.card B.K = order s := field_size B.E
  rw [hK] at hh
  have he := cost_rate (U:=U) B.N.pos (by unfold order; positivity) hh
  exact full_ratio (Protocol.budget_pos hm) he.1 (he.2.1.trans he.2.2) hp hg

end DirectedSteiner.SAT.Short

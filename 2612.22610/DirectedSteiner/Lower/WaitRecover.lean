import DirectedSteiner.Lower.WaitGraph

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X Empty) (t : T ↪ X)

omit [Fintype X] [Fintype T] in
private theorem arc_inj : Function.Injective (arc G) := by
  intro e f h
  exact congrArg (fun a : V G × V G => (a.1.1,a.2.1)) h

omit [Fintype X] [Fintype T] in
private theorem cost_arc (c : Rounding.Cost X) (e : X × X) :
    (cost G c).val (arc G e) = c.val e := by
  simp [cost, arc, orig]

omit [Fintype T] in
private theorem arc_mem {e : X × X} :
    arc G e ∈ (network G t).arcs ↔ e ∈ G.arcs := by
  obtain ⟨u,v⟩ := e
  rw [arc, Layered.mem_arcs, Layered.mem_arcs]
  constructor
  · rintro (⟨_,_,h⟩ | ⟨hu,_,hw⟩)
    · exact h
    · change u = v at hu
      change G.rank v = G.rank u + 1 at hw
      rw [hu] at hw
      omega
  · exact fun h => Or.inl ⟨rfl,rfl,h⟩

set_option linter.unusedSectionVars false in
theorem padded_spans (hs : ∀ i, Reach G.root G.arcs (t i)) :
    (network G t).Spans (network G t).arcs := by
  intro i
  have liftreach (x : X) (hx : Reach G.root G.arcs x) :
      Reach (network G t).root (network G t).arcs (orig G x) := by
    induction hx with
    | root => exact .root
    | step _ he ih => exact .step ih ((arc_mem G t).mpr he)
  have extend (n : ℕ) (hn : G.rank (t i) ≤ n) :
      ∀ h : n ≤ G.height, Reach (network G t).root (network G t).arcs
        (t i,⟨n,Nat.lt_succ_of_le h⟩) := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => liftreach _ (hs i)
    | succ n hn ih =>
      intro h
      exact .step (ih (by omega)) (Layered.mem_arcs _ |>.mpr (Or.inr ⟨rfl,hn,rfl⟩))
  exact extend G.height (G.last _) le_rfl

set_option linter.unusedSectionVars false in
theorem wait_recovery {B : Arcs (V G)} (hv : (network G t).Valid B)
    (hs : (network G t).Spans B) (c : Rounding.Cost X) :
    G.Valid (project G B) ∧ (∀ i, Reach G.root (project G B) (t i)) ∧
    c.bill (project G B) ≤ (cost G c).bill B := by
  refine ⟨G.valid_iff.mpr (filter_subset _ _), ?_, ?_⟩
  · have back (v : V G) (hr : Reach (network G t).root B v) :
        Reach G.root (project G B) v.1 := by
      induction hr with
      | root => exact .root
      | @step u v _ he ih =>
        rcases hv he with ⟨hu,hv',h⟩ | hw
        · refine .step ih (mem_filter.mpr ⟨G.mem_arcs.mpr h, ?_⟩)
          change (orig G u.1, orig G v.1) ∈ B
          rw [← hu, ← hv']
          exact he
        · rw [← hw.1]
          exact ih
    exact fun i => back _ (hs i)
  · have hsub : (project G B).image (arc G) ⊆ B := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ha).2
    refine le_trans (le_of_eq ?_) ((cost G c).mono hsub)
    unfold Rounding.Cost.bill
    rw [sum_image (arc_inj G).injOn]
    exact sum_congr rfl fun e _ => (cost_arc G c e).symm

set_option linter.unusedSectionVars false in
theorem original_bill (y : Moments X T) (z : Moments (V G) T)
    (hz : ∀ e, z {(none,arc G e)} = y {(none,e)}) (c : Rounding.Cost X) :
    bill (network G t) z (cost G c).val = oldBill G y c := by
  have hsub : G.arcs.image (arc G) ⊆ (network G t).arcs := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (arc_mem G t).mpr ha
  unfold bill oldBill
  rw [← sum_subset hsub, sum_image (arc_inj G).injOn]
  · exact sum_congr rfl fun e _ => by rw [cost_arc, hz]
  · intro e he hne
    have h : e ≠ arc G (e.1.1,e.2.1) := by
      intro eq
      exact hne (mem_image.mpr ⟨_,(arc_mem G t).mp (eq ▸ he),eq.symm⟩)
    simp [cost,h]

end DirectedSteiner.Lower.Flow.Early

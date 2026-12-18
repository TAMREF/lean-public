import DirectedSteiner.Lower.TestCalculus

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem base_tests {x : I → Vector V} (h : ∀ i, G.Base (x i)) :
    Tests (2 * (Fintype.card V)^2 * (1 + G.terminals.card)) (fun w => G.Base (blend w x)) := by
  let n := Fintype.card V
  have b : Tests (G.arcs.card*2)
      (fun w => ∀ e ∈ G.arcs, 0 ≤ blend w x e ∧ blend w x e ≤ 1) := by
    refine Tests.all G.arcs (fun e w => 0 ≤ blend w x e ∧ blend w x e ≤ 1) ?_
    intro e he
    have hl := Tests.pos (fun i => x i e) (fun i => ((h i).bounds e he).1)
    have hu := Tests.le (fun i => x i e) (fun _ => 1) (fun i => ((h i).bounds e he).2)
    refine (hl.both hu).imp le_rfl ?_
    intro w hw hw'
    rw [mix_const w hw] at hw'
    exact hw'
  have r : Tests (G.terminals.card * (n^2 + G.arcs.card*1))
      (fun w => ∀ t ∈ G.terminals, ∃ y, G.Flow G.root t 1 y ∧ ∀ e ∈ G.arcs, y e ≤ blend w x e) := by
    refine Tests.all G.terminals
      (fun t w => ∃ y, G.Flow G.root t 1 y ∧ ∀ e ∈ G.arcs, y e ≤ blend w x e) ?_
    intro t ht
    choose y hy hz using fun i => (h i).repairs t ht
    have hf := Tests.flow hy
    have hl := Tests.all G.arcs (fun e w => blend w y e ≤ blend w x e)
      (fun e he => Tests.le (fun i => y i e) (fun i => x i e) (fun i => hz i e he))
    refine (hf.both hl).imp le_rfl ?_
    rintro w hw ⟨hflow,hcost⟩
    rw [mix_const w hw] at hflow
    exact ⟨_,hflow,hcost⟩
  refine (b.both r).imp ?_ (fun _ _ H => ⟨H.1,H.2⟩)
  calc
    _ ≤ n^2 * 2 + G.terminals.card * (n^2 + n^2 * 1) := by
      have hn : G.arcs.card ≤ n^2 := arc_count G
      gcongr
    _ = _ := by unfold n; ring

end DirectedSteiner.Rounding.FiniteLP

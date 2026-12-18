import DirectedSteiner.Lower.Circuits
import DirectedSteiner.Lower.Shatter

/-! Section 19. A shattered set provides disjoint positions for all the
independent tables required by index lifting, even though the circuit
only has to reject negative inputs from one shared string. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

variable {I W : Type} [Fintype I] [Fintype W] {p d v N M : ℕ}
    (S : Blocks I p d)

theorem few_rejections (L : GGKS) (G : Circuit (S.Tuple N) W)
    (hp : 0 < p) (hd : 6 ≤ d) (ht : ∀ x, 0 < S.count x)
    (hu : Fintype.card I ≤ v) (hv : L.threshold ≤ v)
    (hN : 2 ≤ N) (hM : 0 < M) (hfit : Fintype.card I * v ^ L.C ≤ M)
    (hsize : (Fintype.card W : ℝ) < (v : ℝ) ^ (L.c * (d/3 : ℕ)))
    (hP : ∀ x, G.accepts (S.positive x)) :
    (univ.filter fun x : Strings N => ¬ G.accepts (S.negative (fun _ => x))).card ≤ N ^ M := by
  apply few_strings _ hN hM
  intro incl ext hm he
  let e : I × Fin (v ^ L.C) ↪ Fin M :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact hfit)).some
  let fill (y : Table I (v ^ L.C)) : Strings M :=
    Function.extend e (fun z => y z.1 z.2) 0
  refine hsize.not_ge (S.circuit L G hp hd ht hu hv rfl
    (fun i a => incl (e (i,a))) (fun y _ => ext (fill y)) ?_ hP ?_)
  · intro y i a
    rw [he]
    exact e.injective.extend_apply (fun z => y z.1 z.2) 0 (i,a)
  · exact fun y => (mem_filter.mp (hm (fill y))).2

end DirectedSteiner.Lower.Blocks

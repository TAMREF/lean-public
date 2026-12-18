import DirectedSteiner.Weights.Loss
import DirectedSteiner.Weights.Learn
import DirectedSteiner.Rounding.Spend

/-! The adaptive expert algorithm on surviving leaves. Point masses on a tree's chosen leaves give a fixed comparison vector. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Market
variable {V : Type} [Fintype V] (M : Market V)

def normalize (w : Shares V) : Shares V := fun t => MW.prob (M.leaves t) (w t)

def game : MW.Experts V (List V) where
  labels := M.G.terminals
  arms := M.leaves
  loss w := M.loss (M.normalize w)

def learned := M.normalize (MW.run M.game M.j (Fintype.card V))
def atom (f : V → List V) : Shares V := fun t o => if f t = o then 1 else 0

variable {M}

theorem stable (h : M.Limits) : M.game.Stable :=
  fun _ _ _ _ _ ho => h.loss_bound _ ho

theorem normalized (hr : M.Ready) {w : Shares V} (hw : M.game.Good w) :
    M.Valid (M.normalize w) := by
  constructor
  · intro t o ho
    have ht := (M.mem.mp ho).2.1
    exact div_nonneg (hw t ht o ho).le ((hw t ht).total (hr t ht)).le
  · exact fun t ht => (hw t ht).mass (hr t ht)

theorem valid_learned (h : M.Limits) (hr : M.Ready) (ht : M.G.terminals.Nonempty) :
    M.Valid M.learned :=
  normalized hr (MW.run_good (stable h) h.depth (card_pos.mpr ht) _)

theorem fixed_income {f : V → List V} (hf : M.game.Fixed f) (w : Shares V) :
    M.game.benchmark w f = M.income (M.normalize w) (atom f) := by
  apply sum_congr rfl
  intro t ht
  have ho : f t ∈ M.leaves t := hf t ht
  simp [atom,ite_mul,ho,game]

theorem pointwise {A : Arcs V} {S : Shape} (H : Paths M.G A S)
    (hf : M.game.Fixed (H.node S.levels)) {p : List V} (hp : p.length ≤ S.levels) (t : V) :
    M.mass (atom (H.node S.levels)) p t ≤ H.assign.cap p := by
  by_cases ht : t ∈ M.G.terminals
  · have he : H.node S.levels t ∈ M.leaves t := hf t ht
    rw [mass,sum_eq_single_of_mem _ he,H.ancestor_node hp]
    · simp only [atom,ite_true,Paths.assign]
      split
      · rename_i hx
        rw [ite_eq_left (show H.used p from ⟨t,ht,hx⟩)]
      · split <;> norm_num
    · intro o _ hn
      simp [atom,Ne.symm hn]
  · rw [M.absent _ _ _ ht]
    simp only [Paths.assign]
    split <;> norm_num

theorem tree_bound (h : M.Limits) {A : Arcs V} {S : Shape} (H : Paths M.G A S)
    (ha : A ⊆ M.G.arcs) (hs : S.levels = M.j) (ht : M.G.terminals.Nonempty)
    (hf : M.game.Fixed (H.node S.levels)) (w : Shares V) :
    M.game.benchmark w (H.node S.levels) ≤ budget S M.q * M.c.bill A / M.norm := by
  rw [fixed_income hf,le_div_iff₀ h.pos,mul_comm,M.charges h]
  obtain ⟨C,he,hc⟩ := H.integral ha ht
  have hi := hc.phi M.c h.low
  rw [he,hs,M.G.objective M.c ha] at hi
  apply le_trans _ hi
  unfold Allocation.phi Allocation.layer
  simp only [mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro p hp
  rw [mul_left_comm (Allocation.price ..)]
  have he' := mem_range.mp hi
  have hp' := in_words.mp hp
  exact mul_le_mul_of_nonneg_right (pointwise H hf (p:=p) (by omega) _) (h.fee_nn i p)

theorem compete (h : M.Limits) {A : Arcs V} {S : Shape} (H : Paths M.G A S)
    (ha : A ⊆ M.G.arcs) (hc : M.c.bill A ≤ M.P) (hs : S.levels = M.j)
    (ht : M.G.terminals.Nonempty) :
    M.Valid M.learned ∧ M.value M.learned ≤ budget S M.q * M.c.bill A +
      M.P / (2*M.G.terminals.card) := by
  have hf : M.game.Fixed (H.node S.levels) := fun _ hv => M.comparator H ha hc hs hv
  have hr : M.Ready := fun t hi => ⟨_,hf t hi⟩
  refine ⟨valid_learned h hr ht,?_⟩
  have he : M.game.played (MW.run M.game M.j (Fintype.card V)) = M.income M.learned M.learned := rfl
  have hb := MW.regret (stable h) h.depth (card_pos.mpr ht)
    (fun t _ => M.size t) hf (fun w _ => tree_bound h H ha hs ht hf w)
  rw [he] at hb
  rw [← M.exact_loss h]
  apply (mul_le_mul_of_nonneg_left hb h.pos.le).trans_eq
  rw [mul_add,mul_div_cancel₀ _ h.pos.ne']
  have hj : (0:ℝ) < M.j := by exact_mod_cast h.depth
  have hk : (0:ℝ) < M.G.terminals.card := by exact_mod_cast card_pos.mpr ht
  change _ + M.norm * (1/(2*(M.j:ℝ)*M.G.terminals.card)) = _
  unfold norm
  field_simp

end Market
end DirectedSteiner.Rounding

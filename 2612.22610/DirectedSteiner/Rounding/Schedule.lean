import DirectedSteiner.Rounding.Fix

/-! Compute continuation prices backwards. Then fix the trials in
chronological order, and repair exactly the labels that were never hit. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


variable {V : Type} (G : Net V) (c : Cost V) (r : ℝ)

def credit : List (Gamble V) → V → ℝ
  | [], t => G.dist c G.root t
  | g::gs, t => g.mean.price (some t) + missRate r * credit gs t

def initial : List (Gamble V) → ℝ
  | [] => 0
  | g::gs => g.mean.price none + initial gs

def run : List (Gamble V) → Finset V → Arcs V
  | [], S => G.repair c S
  | g::gs, S =>
    let a := choose r S (credit G c r gs) g
    a.take S ∪ run gs (remain a S)

def estimate (q : ℝ) (L : List (Gamble V)) :=
  initial L + q * ∑ t ∈ G.terminals, credit G c r L t

def Safe (gs : List (Gamble V)) := ∀ g ∈ gs, Regular G c r g

variable {G c r} {L : List (Gamble V)}

theorem Safe.tail {g : Gamble V} (h : Safe G c r (g::L)) : Safe G c r L :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem Safe.positive (h : Safe G c r L) (hr : 1 ≤ r) (t : V) : 0 ≤ credit G c r L t := by
  induction L with
  | nil => exact G.distance_pos ..
  | cons g L ih =>
    rw [credit]
    exact add_nonneg (h g List.mem_cons_self |>.pos _)
      (mul_nonneg (rate_range hr).1 (ih h.tail))

theorem run_spec (h : Safe G c r L) (hr : 1 ≤ r) (hG : G.Feasible G.arcs)
    {S : Finset V} (hs : S ⊆ G.terminals) :
    run G c r L S ⊆ G.arcs ∧ (∀ t ∈ S, Reach G.root (run G c r L S) t) ∧
    c.bill (run G c r L S) ≤ initial L + ∑ t ∈ S, credit G c r L t := by
  induction L generalizing S with
  | nil =>
    rw [run,initial,zero_add]
    exact ⟨G.repair_valid ..,Net.repair_reaches hG c hs,G.repair_bill ..⟩
  | cons g L ih =>
    have hg := h g List.mem_cons_self
    let a := choose r S (credit G c r L) g
    have ha : a.Good G c G.root ∅ := choose_good hg _ _
    have hsub : remain a S ⊆ S := filter_subset _ _
    obtain ⟨hv,hc,hb⟩ := ih h.tail (hsub.trans hs)
    rw [run]
    refine ⟨union_subset (ha.legal S) hv,?_,?_⟩
    · intro t ht
      by_cases he : a.score t = 0
      · exact (hc t (mem_filter.mpr ⟨ht,he⟩)).mono subset_union_right
      · exact (ha.hits S t ht he).mono subset_union_left
    · have he := fix_bound hg hr hs (h.tail.positive hr)
      apply (c.union (a.take S) _).trans
      rw [initial]
      simp only [credit]
      dsimp only at he
      unfold a at hb ⊢
      linarith only [hb,he]

theorem run_full [Fintype V] (h : Safe G c r L) (hr : 1 ≤ r) (hG : G.Feasible G.arcs) :
    let S := G.prune (run G c r L G.terminals)
    G.Tree S ∧ c.bill S ≤ estimate G c r 1 L := by
  obtain ⟨hv,hc,hb⟩ := run_spec h hr hG (Subset.refl _)
  refine ⟨G.pruned _ ⟨hv,hc⟩,(G.prune_cost _ c).trans ?_⟩
  rw [estimate,one_mul]
  exact hb

end DirectedSteiner.Rounding

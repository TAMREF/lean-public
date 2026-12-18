import DirectedSteiner.Rounding.Score

/-! Independent gates at a single node. The proof adds variances for all children before charging one level for the square of the sum. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Gamble
variable {V I : Type} {G : Net V} {c : Cost V} {v w : V}
  {g : Gamble V} {r u : ℝ} {M : V → ℝ}

def allOf (f : I → Gamble V) : List I → Gamble V
  | [] => skip V
  | i::L => joint (f i) (allOf f L)

def bundle (S : Finset I) (f : I → Gamble V) := allOf f S.toList

theorem bundle_cost (S : Finset I) (f : I → Gamble V) (T : Finset V) (q : ℝ) :
    expected T q (bundle S f) = ∑ i ∈ S, expected T q (f i) := by
  have h : ∀ L : List I, expected T q (allOf f L) =
      (L.map fun i => expected T q (f i)).sum := by
    intro L
    induction L with
    | nil => simp [allOf]
    | cons _ _ ih => rw [allOf,sum_cost,ih,List.map_cons,List.sum_cons]
  rw [bundle,h,← List.sum_toFinset _ S.nodup_toList,toList_toFinset]

variable {S : Finset I} {f : I → Gamble V}

theorem bundle_pos (h : ∀ i ∈ S, (f i).Nonneg) : (bundle S f).Nonneg := by
  have ha : ∀ L : List I, (∀ i ∈ L, (f i).Nonneg) → (allOf f L).Nonneg := by
    intro L hl
    induction L with
    | nil => exact nonneg_skip
    | cons i L ih =>
      exact (hl i List.mem_cons_self).joint (ih fun j hj => hl j (List.mem_cons_of_mem i hj))
  exact ha _ (fun i hi => h i (mem_toList.mp hi))

theorem bundle_links (h : ∀ i ∈ S, (f i).Links G c v ∅) : (bundle S f).Links G c v ∅ := by
  have ha : ∀ L : List I, (∀ i ∈ L, (f i).Links G c v ∅) → (allOf f L).Links G c v ∅ := by
    intro L hl
    induction L with
    | nil => exact links_skip
    | cons i L ih =>
      exact (hl i List.mem_cons_self).both (ih fun j hj => hl j (List.mem_cons_of_mem i hj))
  exact ha _ (fun i hi => h i (mem_toList.mp hi))

theorem bundle_variance {m : I → V → ℝ} (hu : 0 ≤ u) (h : ∀ i ∈ S, (f i).Score r u (m i)) :
    (bundle S f).Variance r u (∑ i ∈ S, m i) := by
  have ha : ∀ L : List I, (∀ i ∈ L, (f i).Score r u (m i)) →
      (allOf f L).Variance r u (L.map m).sum := by
    intro L hl
    induction L with
    | nil =>
      rw [List.map_nil,List.sum_nil]
      exact zero_score.accumulate hu
    | cons i L ih =>
      rw [List.map_cons,List.sum_cons]
      exact ((hl i List.mem_cons_self).accumulate hu).join
        (ih fun j hj => hl j (List.mem_cons_of_mem i hj))
  have hh := ha S.toList (fun i hi => h i (mem_toList.mp hi))
  rw [← List.sum_toFinset _ S.nodup_toList,toList_toFinset] at hh
  exact hh

def enter (G : Net V) (c : Cost V) (v w : V) (g : Gamble V) :=
  joint (pure (Packet.step G c v w)) g

theorem enter_cost (G : Net V) (c : Cost V) (v w : V) (g : Gamble V) (T : Finset V) (q : ℝ) :
    expected T q (enter G c v w g) = G.dist c v w + expected T q g := by
  rw [enter,sum_cost]
  simp [expected,mean,Packet.stats,Packet.step]

theorem Score.enter (h : g.Score r u M) (G : Net V) (c : Cost V) (v w : V) :
    (Gamble.enter G c v w g).Score r u M := by
  constructor <;> intro t
  · simpa [Gamble.enter,mean,Moment.joint,Packet.step,Packet.stats] using h.first t
  · simpa [Gamble.enter,mean,Moment.joint,Packet.step,Packet.stats] using h.second t

theorem Nonneg.enter (h : g.Nonneg) (G : Net V) (c : Cost V) (v w : V) :
    (Gamble.enter G c v w g).Nonneg := by
  refine Nonneg.joint ?_ h
  intro i
  simp only [mean,Packet.step,Packet.stats]
  split
  · exact G.distance_pos ..
  · exact le_rfl

theorem Links.enter (h : g.Links G c w ∅) (he : Reach v G.arcs w) :
    (Gamble.enter G c v w g).Links G c v ∅ := by
  have hs : (pure (Packet.step G c v w)).Links G c v (insert w ∅) := by
    intro z hz
    cases hz
    exact Packet.step_good he
  simpa only [union_empty,Gamble.enter] using hs.append h

end Gamble
end DirectedSteiner.Rounding

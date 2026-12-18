import DirectedSteiner.Lower.BallAccess
import DirectedSteiner.Lower.CanopyWeight
import DirectedSteiner.Lower.TraceCore

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768


theorem slack_core {A : Arcs V} {S : Finset V} {B D : ℝ}
    (ha : A ⊆ G.arcs) (hc : c.bill A ≤ B)
    (hne : S.Nonempty) (hs : S ⊆ hits G A)
    (hl : ∀ t ∈ S, B - 2*D ≤ (subgraph G A).dist c G.root t)
    (hu : ∀ t ∈ S, (subgraph G A).dist c G.root t ≤ B - D) :
    ∃ v, inside G c (B-D) v ∧
      ∃ U ⊆ (ball G c (B-D) v).arcs, c.bill U ≤ 4*D ∧ covers v U S := by
  let A' := A ∩ (ball G c (B-D) G.root).arcs
  let H : Net V := ⟨G.root,S,A'⟩
  have hf : H.Feasible A' := by
    refine ⟨Subset.refl _,?_⟩
    intro t ht
    have h : Reach G.root A t := (mem_filter.mp (hs ht)).2
    obtain ⟨hpath,hr,_⟩ := (subgraph G A).route_spec c G.root t h
    have sub : (subgraph G A).route c G.root t ⊆ A := hpath
    exact (ball_access (sub.trans ha) hr (hu t ht)).mono (inter_subset_inter_right sub)
  obtain ⟨t,ht,hr,he,hthin,_⟩ := Canopy.compress hf hne
  change t.root = G.root at hr
  change t.sites = S at he
  have sub : A' ⊆ A := inter_subset_left
  have hlow : ∀ x ∈ t.sites, ∀ P ⊆ A', Reach t.root P x → B - 2 * D ≤ c.bill P := by
    rw [hr,he]
    intro x hx P hP hreach
    exact (hl x hx).trans ((subgraph G A).distance_bound c G.root x (hP.trans sub) hreach)
  have hpiece := trace_core c ht hthin (by rw [he]; exact hne) hlow
  rw [hr,he] at hpiece
  obtain ⟨v,U,hv,hU,hcost,hcover⟩ := hpiece
  have hb : walkCost c t ≤ B := (trace_cost c hthin).trans ((c.mono sub).trans hc)
  have hroot : inside G c (B-D) G.root := by
    obtain ⟨x,hx⟩ := hne
    refine ⟨.root,?_⟩
    rw [Net.self]
    exact ((subgraph G A).distance_pos c G.root x).trans (hu x hx)
  have hball : A' ⊆ (ball G c (B-D) G.root).arcs := inter_subset_right
  exact ⟨v,ball_closed hroot (hv.mono hball),U,hU.trans hball,
    by linarith only [hb,hcost],hcover⟩

end DirectedSteiner.Rounding.Prize

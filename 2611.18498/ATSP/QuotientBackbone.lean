import ATSP.QuotientFeasibility

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A J P : Type} [Fintype V] [Fintype A] [Fintype J] (G : Network V A)

noncomputable section

variable (D : G.StronglyLaminar) (W : Finset V) (B : G.Backbone)
variable (entry exit : J → {v // v ∈ W}) (mass : J → ℚ)

local notation "Q" => MissedQuotient D.family W (B.vertexFinset G) D.laminar
local notation "π" => missedPort D.family W (B.vertexFinset G) D.laminar
local notation "K" => G.missedNetwork D.family W (B.vertexFinset G) D.laminar
local notation "N(" mark ")" => pairedExterior (K) ((π) ∘ entry) ((π) ∘ exit) mark

/-- In the ordinary quotient every vertex outside the current region maps
to the common exterior. Vertices of the inherited backbone inside the
region retain their individual identities. -/
def ordinaryQuotientVertex (outside : ∀ v, v ∉ W → P) (v : V) : (Q) ⊕ P :=
  if h : v ∈ W then Sum.inl ((π) ⟨v, h⟩) else Sum.inr (outside v h)

omit [Fintype V] in
private theorem boundary_entry_present (a : A) (ht : G.tail a ∉ W) (hh : G.head a ∈ W) :
    0 < D.entryMass G W ⟨G.head a, hh⟩ := by
  unfold StronglyLaminar.entryMass
  apply Finset.sum_pos'
  · intro e _
    split
    · exact (D.support e).le
    · exact le_rfl
  · refine ⟨a, Finset.mem_univ _, ?_⟩
    simpa [enters, ht, hh] using D.support a

omit [Fintype V] in
private theorem boundary_exit_present (a : A) (ht : G.tail a ∈ W) (hh : G.head a ∉ W) :
    0 < D.exitMass G W ⟨G.tail a, ht⟩ := by
  unfold StronglyLaminar.exitMass
  apply Finset.sum_pos'
  · intro e _
    split
    · exact (D.support e).le
    · exact le_rfl
  · refine ⟨a, Finset.mem_univ _, ?_⟩
    simpa [enters, ht, hh] using D.support a

private theorem Backbone.walk_between (B : G.Backbone) {u v : V} (hu : u ∈ B.vertices)
    (hv : v ∈ B.vertices) : ∃ P : G.Walk u v, P.vertices ⊆ B.vertices := by
  have hreach (w : V) (hw : w ∈ B.vertices) : G.weakReach B.arcs B.root w := by
    rcases hw with rfl | ht
    · exact .refl
    · exact B.connected w ht
  have h : G.weakReach B.arcs u v := (G.weakReach_symm (hreach u hu)).trans (hreach v hv)
  have hd : G.directedReach B.arcs u v := by
    clear hu hv
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨a, ha, hforward | hreverse⟩ := he
      · exact ih.tail ⟨a, ha, hforward.1, hforward.2⟩
      · have hr := G.integral_arc_return B.balanced ha
        exact ih.trans (hreverse.1 ▸ hreverse.2 ▸ hr)
  obtain ⟨P, hp⟩ := Walk.exists_of_directedReach hd
  exact ⟨P, P.vertices_subset hv (fun a ha => Or.inr ⟨a, hp a ha, Or.inl rfl⟩)⟩

/-- The inherited backbone projects to an actual connected Eulerian
backbone for the single-exterior witness. A crossing label can be chosen
at each original port because the paired mass has that port's marginal. -/
theorem ordinary_quotient_backbone [Fintype P] [Subsingleton P]
    (mark : J → P) (outside : ∀ v, v ∉ W → P)
    (hin : ∀ u, (∑ j, if entry j = u then mass j else 0) = D.entryMass G W ⟨u.1, u.2⟩)
    (hout : ∀ u, (∑ j, if exit j = u then mass j else 0) = D.exitMass G W ⟨u.1, u.2⟩) :
    ∃ B' : (N(mark)).Backbone, B'.vertices = (G.ordinaryQuotientVertex D W B outside) '' B.vertices := by
  let f := G.ordinaryQuotientVertex D W B outside
  let S : Set ((Q) ⊕ P) := f '' B.vertices
  let s : Finset ((Q) ⊕ P) := Finset.univ.filter (· ∈ S)
  let R := (N(mark))
  let F (e : G.missedArcs D.family W (B.vertexFinset G) D.laminar ⊕ (J × Bool)) : ℕ :=
    if R.tail e ∈ S ∧ R.head e ∈ S then 1 else 0
  have hf (v : V) (hv : v ∈ B.vertices) : f v ∈ S := ⟨v, hv, rfl⟩
  have hArc (a : A) (ht : G.tail a ∈ B.vertices) (hh : G.head a ∈ B.vertices) :
      R.directedReach F (f (G.tail a)) (f (G.head a)) := by
    have make (e : _) (he₁ : R.tail e = f (G.tail a)) (he₂ : R.head e = f (G.head a)) :
        R.directedReach F (f (G.tail a)) (f (G.head a)) :=
      .single ⟨e, by simp [F, he₁, he₂, hf _ ht, hf _ hh], he₁, he₂⟩
    by_cases htW : G.tail a ∈ W <;> by_cases hhW : G.head a ∈ W
    · by_cases h : (π) ⟨G.tail a, htW⟩ = (π) ⟨G.head a, hhW⟩
      · have he : f (G.tail a) = f (G.head a) := by simp [f, ordinaryQuotientVertex, htW, hhW, h]
        rw [he]
        exact .refl
      · let e : G.missedArcs D.family W (B.vertexFinset G) D.laminar := ⟨a, htW, hhW, h⟩
        apply make (.inl e) <;> simp [R, f, ordinaryQuotientVertex, htW, hhW, pairedExterior, missedNetwork, e]
    · let u : {v // v ∈ W} := ⟨G.tail a, htW⟩
      have hp : 0 < ∑ j, if exit j = u then mass j else 0 := by
        rw [hout]
        exact G.boundary_exit_present D W a htW hhW
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
      have he : exit j = u := by
        by_contra hn
        simp [hn] at hj
      apply make (.inr (j, false)) <;> simp [R, f, ordinaryQuotientVertex, htW, hhW, pairedExterior, he, u]
      exact Subsingleton.elim ..
    · let u : {v // v ∈ W} := ⟨G.head a, hhW⟩
      have hp : 0 < ∑ j, if entry j = u then mass j else 0 := by
        rw [hin]
        exact G.boundary_entry_present D W a htW hhW
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
      have he : entry j = u := by
        by_contra hn
        simp [hn] at hj
      apply make (.inr (j, true)) <;> simp [R, f, ordinaryQuotientVertex, htW, hhW, pairedExterior, he, u]
      exact Subsingleton.elim ..
    · have he : f (G.tail a) = f (G.head a) := by
        simp only [f, ordinaryQuotientVertex, dif_neg htW, dif_neg hhW]
        exact congrArg Sum.inr (Subsingleton.elim ..)
      rw [he]
      exact .refl
  have hreach (u v : V) (hu : u ∈ B.vertices) (hv : v ∈ B.vertices) :
      ∃ walk : R.Walk (f u) (f v), walk.vertices ⊆ (↑s : Set ((Q) ⊕ P)) := by
    obtain ⟨P, hp⟩ := B.walk_between G hu hv
    have hr : R.directedReach F (f u) (f v) := P.map_reach f (fun e he =>
      let h := P.endpoints_mem he
      hArc e (hp h.1) (hp h.2))
    obtain ⟨P', hp'⟩ := Walk.exists_of_directedReach hr
    refine ⟨P', P'.vertices_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf v hv⟩) ?_⟩
    intro e he
    have hpos := hp' e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hn
    simp [F, hn] at hpos
  have hwalks (v : (Q) ⊕ P) (hv : v ∈ s) :
      ∃ (P : R.Walk (f B.root) v) (Q' : R.Walk v (f B.root)),
        P.vertices ⊆ (↑s : Set _) ∧ Q'.vertices ⊆ (↑s : Set _) := by
    obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨P, hp⟩ := hreach B.root u (Or.inl rfl) hu
    obtain ⟨Q', hq⟩ := hreach u B.root hu (Or.inl rfl)
    exact ⟨P, Q', hp, hq⟩
  obtain ⟨Y, hy, hins, hspan, -⟩ := R.zero_cost_spanning hwalks (fun _ _ _ => rfl)
  let root : R.Backbone := ⟨0, f B.root, by simp [Balanced, indegree, outdegree],
    fun _ ⟨a, ha, _⟩ => by simp at ha⟩
  obtain ⟨B', hr, harcs, hsub⟩ := root.add_inside hy hins
    (fun v hv => by simpa [root] using hspan v hv)
  refine ⟨B', Set.Subset.antisymm ?_ (fun v hv => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))⟩
  intro v hv
  rcases hv with he | ⟨a, ha, he⟩
  · rw [he, hr]
    exact hf B.root (Or.inl rfl)
  · rw [harcs] at ha
    change 0 < 0 + Y a at ha
    have h := hins a (by simpa using ha)
    exact he.elim (fun he => he ▸ (Finset.mem_filter.mp h.1).2)
      (fun he => he ▸ (Finset.mem_filter.mp h.2).2)

end
end ATSP.Network

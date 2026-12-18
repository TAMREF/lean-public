import ATSP.RegionCosts

open scoped BigOperators
open Classical

namespace ATSP.Network

noncomputable section

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] (G : Network V A)

local instance {U : Type} [Fintype U] (s : Set U) : Fintype ↥s := Fintype.ofFinite _

private theorem label_counts {U E F : Type} {K : Network U E} {Y : Network U (E ⊕ F)}
    {C : K.Circuit} {D : Y.Circuit} (h : C.2.arcs.map Sum.inl = D.2.arcs) :
    D.counts = Sum.elim C.counts (fun _ => 0) := by
  letI : DecidableEq (E ⊕ F) := fun _ _ => Classical.propDecidable _
  letI : BEq (E ⊕ F) := instBEqOfDecidableEq
  funext a
  simp only [Circuit.counts, Walk.counts, ← h]
  rcases a with a | a
  · exact List.count_map_of_injective _ _ Sum.inl_injective _
  · apply List.count_eq_zero.mpr
    rintro hm
    obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    cases he

private theorem Walk.count_cons_eq {U E : Type} {K : Network U E}
    (a e : E) {v : U} (P : K.Walk (K.head a) v) :
    (Walk.cons a P).counts e = P.counts e + (if a = e then 1 else 0) := by
  by_cases h : a = e
  · subst a
    simp [Walk.counts, Walk.arcs]
  · simp [Walk.counts, Walk.arcs, h]

private theorem Walk.project_count {U E : Type} {K : Network U E}
    {u v : U × Bool} (P : K.coverSplit.Walk u v) (e : E) :
    (P.projectCover K).counts e = P.counts (.inl (e, false)) + P.counts (.inl (e, true)) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rcases a with ⟨a, b⟩ | ⟨w, b⟩
    · cases b
      · change (Walk.cons a (P.projectCover K)).counts e =
          (Walk.cons (G := K.coverSplit) (.inl (a, false)) P).counts (.inl (e, false)) +
            (Walk.cons (G := K.coverSplit) (.inl (a, false)) P).counts (.inl (e, true))
        change @Walk.counts _ _ K (K.head a) _ (P.projectCover K) e = _ at ih
        rw [Walk.count_cons_eq, Walk.count_cons_eq, Walk.count_cons_eq, ih]
        simp [Nat.add_assoc, Nat.add_comm]
      · change (Walk.cons a (P.projectCover K)).counts e =
          (Walk.cons (G := K.coverSplit) (.inl (a, true)) P).counts (.inl (e, false)) +
            (Walk.cons (G := K.coverSplit) (.inl (a, true)) P).counts (.inl (e, true))
        change @Walk.counts _ _ K (K.head a) _ (P.projectCover K) e = _ at ih
        rw [Walk.count_cons_eq, Walk.count_cons_eq, Walk.count_cons_eq, ih]
        simp [Nat.add_comm, Nat.add_left_comm]
    · change (P.projectCover K).counts e =
        (Walk.cons (G := K.coverSplit) (.inr (w, b)) P).counts (.inl (e, false)) +
          (Walk.cons (G := K.coverSplit) (.inr (w, b)) P).counts (.inl (e, true))
      rw [Walk.count_cons_eq, Walk.count_cons_eq, ih]
      simp

private theorem projection_counts {U E : Type} (K : Network U E) (S : List K.coverSplit.Circuit) :
    ((S.map (fun C => (C.projectCover K).counts)).sum) = coverProjection (S.map Circuit.counts).sum := by
  induction S with
  | nil => funext e; rfl
  | cons C S ih =>
    funext e
    simp only [List.map_cons, List.sum_cons, ih, coverProjection, Pi.add_apply]
    have he := C.2.project_count e
    change (C.projectCover K).counts e = _ at he
    rw [he]
    unfold Circuit.counts
    omega

private theorem sum_extend {E F I : Type} (rows : List I) (cnt : I → E → ℕ) :
    (rows.map (fun row => Sum.elim (cnt row) (fun _ : F => 0))).sum =
    Sum.elim (rows.map cnt).sum (fun _ => 0) := by
  induction rows with
  | nil => funext e; cases e <;> rfl
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    funext e
    cases e <;> rfl

variable (D : G.StronglyLaminar) (P : G.LaminarPaths D.family)
variable (W : Finset V) (B : G.Backbone)
variable (entry exit : J → {v // v ∈ W})
variable (hW : W ∈ D.family ∨ W = Finset.univ)
variable (r : {v // v ∈ W}) (hr : r.1 ∈ B.vertices)

local notation "Qv" => MissedQuotient D.family W (Backbone.vertexFinset G B) D.laminar
local notation "π" => missedPort D.family W (Backbone.vertexFinset G B) D.laminar
local notation "Kq" => missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar
local notation "N" => pairedExterior (Kq) ((π) ∘ entry) ((π) ∘ exit) (id : J → J)
local notation "Pa" => (G.missedArcs D.family W (Backbone.vertexFinset G B) D.laminar ⊕ (J × Bool))
local notation "B₀" => privateBackboneVertices G (J := J) D W B

local notation "Y" => withVirtualBackbone
  (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J))
  (privateBackboneVertices G (J := J) D W B)
  (Sum.inl (missedPort D.family W (Backbone.vertexFinset G B) D.laminar r))

local notation "virt" => virtualBackbone
  (pairedExterior (missedNetwork G D.family W (Backbone.vertexFinset G B) D.laminar)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ entry)
    (missedPort D.family W (Backbone.vertexFinset G B) D.laminar ∘ exit) (id : J → J))
  (privateBackboneVertices G (J := J) D W B)
  (Sum.inl (missedPort D.family W (Backbone.vertexFinset G B) D.laminar r))
  (privateBackbone_root G D W B r hr)

abbrev RestoredRegionCircuit :=
  Σ C : (N).Circuit, G.RegionCircuitLift D P W B entry exit hW C

local notation "Row" => RestoredRegionCircuit G D P W B entry exit hW

variable (T : G.ChildTransports D P W B) (θ : ℝ)

def restoredPassagePrice (e : Pa × Pa) : ℝ :=
  G.childPassagePrice D P W B entry exit (Sum.inl ((π) r)) T θ (.inl e.1, .inl e.2)

omit [Fintype J] in
theorem restoredPassagePrice_none (e : Pa × Pa)
    (h : G.quotientChild D W B ((N).head e.1) = none) :
    G.restoredPassagePrice D P W B entry exit r T θ e = 0 := by
  unfold restoredPassagePrice childPassagePrice
  simp only [show (Y).head (.inl e.1) = (N).head e.1 from rfl, h]

omit [Fintype J] in
theorem restoredPassagePrice_some (e : Pa × Pa)
    (hadj : (N).head e.1 = (N).tail e.2)
    (L : ↥(children D.family W (B.vertexFinset G)))
    (h : G.quotientChild D W B ((N).head e.1) = some L)
    (u v : ↥(L.1 : Set V))
    (hu : u.1 = (pairedTarget (G.quotientTarget D W B) entry e.1).1)
    (hv : v.1 = (pairedSource (G.quotientSource D W B) entry exit e.2).1) :
    G.restoredPassagePrice D P W B entry exit r T θ e =
      2 * D.weight L.1 + max (θ * (T L.1 L.2).diameter)
        (P.augmentedCost G D ⟨L.1, Or.inl (missed_child_data L.2).1⟩ u v) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨q, hq, -⟩ := G.quotientChild_image D W B h
  have hq' : (N).tail e₂ = Sum.inl q := hadj.symm.trans hq
  have hhead : G.quotientHeadPort D W B entry (.inl e₁) = some u.1 := by
    rw [hu]
    rcases e₁ with a | ⟨j, b⟩
    · rfl
    · cases b
      · change (Sum.inr j : Qv ⊕ J) = Sum.inl q at hq
        cases hq
      · rfl
  have htail : G.quotientTailPort D W B exit (.inl e₂) = some v.1 := by
    rw [hv]
    rcases e₂ with a | ⟨j, b⟩
    · rfl
    · cases b
      · rfl
      · change (Sum.inr j : Qv ⊕ J) = Sum.inl q at hq'
        cases hq'
  unfold restoredPassagePrice childPassagePrice
  simp only [show (Y).head (.inl e₁) = (N).head e₁ from rfl, h, hhead, htail]
  split
  next hu' =>
    split
    next hv' =>
      cases u
      cases v
      rfl
    next hv' => exact (hv' v.2).elim
  next hu' => exact (hu' u.2).elim

/-- The actual circuit lists, with the original cover-and-merge bounds
expressed directly on their retained quotient labels. -/
structure MergedRegionCircuits (obj : Pa → ℝ) (rank : Qv → ℕ) (α comparison : ℝ) where
  localRows : List (Row)
  terminalRows : List (Row)
  localOutside : ∀ C ∈ localRows, ∀ v ∈ C.1.2.vertices, v ∉ (B₀)
  localNeutral : ∀ C ∈ localRows, ∀ e ∈ C.1.2.arcs,
    pairedExteriorRank rank ((N).tail e) = pairedExteriorRank rank ((N).head e)
  privateAttachment : ∀ C ∈ localRows ++ terminalRows, ∀ j b, Sum.inr (j, b) ∈ C.1.2.arcs →
    (C.2.circuit.2.vertices ∩ B.vertices).Nonempty
  terminalDegree : ∀ v ∈ contractedChildVertices G D W B,
    (N).indegree (terminalRows.map (fun C => C.1.counts)).sum v ≤ 4
  terminalCost : multisetCost obj (terminalRows.map (fun C => C.1.counts)).sum ≤ 2 * comparison
  connected : ∀ v, (Y).weakReach ((virt).arcs + Sum.elim
    ((localRows.map (fun C => C.1.counts)).sum + (terminalRows.map (fun C => C.1.counts)).sum)
    (fun _ => 0)) (virt).root v
  localCost : ∀ env : Qv ⊕ J → ℝ, (∀ v, G.childBaseline D P W B T θ v ≤ env v) →
    (∀ C ∈ localRows, ∀ e ∈ C.1.passages,
      G.restoredPassagePrice D P W B entry exit r T θ e ≤ env ((N).head e.1)) →
    (localRows.map (fun C => (C.1.passages.map (G.restoredPassagePrice D P W B entry exit r T θ)).sum)).sum ≤
      α * ∑ v, env v

theorem restored_region_lists
    (data : (Y).MergeCoverInput (virt)) (α comparison : ℝ)
    (out : G.RegionMerge D P W B entry exit (.inl ((π) r)) T θ
      (G.privateBackbone_root D W B r hr) data α comparison)
    (x : Pa → ℚ) (obj : Pa → ℝ) (rank : Qv → ℕ)
    (hx : data.x = Sum.elim x (fun _ => 0)) (hobj : data.objective = Sum.elim obj (fun _ => 0))
    (hrank : data.rank = pairedExteriorRank rank) :
    Nonempty (G.MergedRegionCircuits D P W B entry exit hW r hr T θ obj rank α comparison) := by
  obtain ⟨hL, hS⟩ := G.restore_region_merge D P W B entry exit hW r hr T θ α comparison data out x rank hx hrank
  let l (C : {C // C ∈ out.localCircuits}) :=
    Classical.choice (hL C.1 (List.mem_append_left _ C.2))
  let m (C : {C // C ∈ out.terminalLocal}) :=
    Classical.choice (hL C.1 (List.mem_append_right _ C.2))
  let s (C : {C // C ∈ out.terminalSplit}) := Classical.choice (hS C.1 C.2)
  let f (C : {C // C ∈ out.localCircuits}) : Row := ⟨(l C).quotient, (l C).lift⟩
  let g (C : {C // C ∈ out.terminalLocal}) : Row := ⟨(m C).quotient, (m C).lift⟩
  let h (C : {C // C ∈ out.terminalSplit}) : Row := ⟨(s C).quotient, (s C).lift⟩
  let H := out.localCircuits.attach.map f
  let L := out.terminalLocal.attach.map g
  let S := out.terminalSplit.attach.map h
  have houtside (C : (Y).Circuit) (hc : C ∈ out.localCircuits ++ out.terminalLocal)
      (R : G.RegionLocalLift D P W B entry exit hW r C) :
      ∀ v ∈ R.quotient.2.vertices, v ∉ (B₀) := by
    intro v hv
    rw [R.vertices] at hv
    have ha := (out.localValid C hc).2.2.1 v hv
    rwa [(N).virtualBackbone_vertices (B₀) _ (G.privateBackbone_root D W B r hr)] at ha
  have hlab {I : Type} (rows : List I) (fn : I → Row) (src : I → (Y).Circuit)
      (ha : ∀ i ∈ rows, (fn i).1.2.arcs.map Sum.inl = (src i).2.arcs) :
      ((rows.map src).map Circuit.counts).sum =
        Sum.elim (((rows.map fn).map (fun C : Row => C.1.counts)).sum) (fun _ => 0) := by
    rw [List.map_map, List.map_map]
    have hm : rows.map (Circuit.counts ∘ src) =
        rows.map (fun i => Sum.elim (fn i).1.counts (fun _ => 0)) :=
      List.map_congr_left (fun i hi => label_counts (ha i hi))
    rw [hm, sum_extend]
    rfl
  have heH : (out.localCircuits.map Circuit.counts).sum =
      Sum.elim ((H.map (fun C : Row => C.1.counts)).sum) (fun _ => 0) := by
    simpa only [List.attach_map_subtype_val, H] using hlab out.localCircuits.attach f Subtype.val
      (fun i _ => (l i).labels)
  have heL : (out.terminalLocal.map Circuit.counts).sum =
      Sum.elim ((L.map (fun C : Row => C.1.counts)).sum) (fun _ => 0) := by
    simpa only [List.attach_map_subtype_val, L] using hlab out.terminalLocal.attach g Subtype.val
      (fun i _ => (m i).labels)
  have heS : coverProjection (out.terminalSplit.map Circuit.counts).sum =
      Sum.elim ((S.map (fun C : Row => C.1.counts)).sum) (fun _ => 0) := by
    rw [← projection_counts (Y)]
    rw [← (List.attach_map_val (l := out.terminalSplit) (f := fun C => (C.projectCover (Y)).counts))]
    change (out.terminalSplit.attach.map (Circuit.counts ∘ fun i => i.1.projectCover (Y))).sum = _
    simpa only [List.map_map, S] using
      hlab out.terminalSplit.attach h (fun i => i.1.projectCover (Y)) (fun i _ => (s i).labels)
  have heT : coverProjection (out.terminalSplit.map Circuit.counts).sum +
      (out.terminalLocal.map Circuit.counts).sum =
      Sum.elim (((S ++ L).map (fun C : Row => C.1.counts)).sum) (fun _ => 0) := by
    rw [heS, heL, List.map_append, List.sum_append]
    funext e
    cases e <;> rfl
  refine ⟨⟨H, S ++ L, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro C hC
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    exact houtside i.1 (List.mem_append_left _ i.2) (l i)
  · intro C hC e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    have ha : Sum.inl e ∈ i.1.2.arcs := (l i).labels ▸ List.mem_map_of_mem he
    have hh := (out.localValid i.1 (List.mem_append_left _ i.2)).2.2.2 _ ha
    rw [hrank] at hh
    exact hh
  · intro C hC j b he
    have hn (X : (Y).Circuit) (hx : X ∈ out.localCircuits ++ out.terminalLocal)
        (R : G.RegionLocalLift D P W B entry exit hW r X) (hm : Sum.inr (j, b) ∈ R.quotient.2.arcs) : False := by
      have hv := R.quotient.2.endpoints_mem hm
      cases b
      · exact houtside X hx R (.inr j) hv.2 (Or.inr ⟨j, rfl⟩)
      · exact houtside X hx R (.inr j) hv.1 (Or.inr ⟨j, rfl⟩)
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
      exact (hn i.1 (List.mem_append_left _ i.2) (l i) he).elim
    · rcases List.mem_append.mp hC with hC | hC
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        exact (s i).attachment j b he
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
        exact (hn i.1 (List.mem_append_right _ i.2) (m i) he).elim
  · intro v hv
    have hh := out.terminalDegree v hv
    rw [heT] at hh
    simpa [indegree, Fintype.sum_sum_type, withVirtualBackbone] using hh
  · have hh := out.terminalCost
    rw [heT, hobj] at hh
    simpa [multisetCost, cost, Fintype.sum_sum_type] using hh
  · intro v
    have hh := out.connected v
    rw [heH, heT] at hh
    convert hh using 3
    funext e
    cases e <;> rfl
  · intro env hb hp
    have hprice (i : {C // C ∈ out.localCircuits}) :
        i.1.passages = ((f i).1.passages.map (fun p => (Sum.inl p.1, Sum.inl p.2))) :=
      (f i).1.passages_map_labels i.1 Sum.inl (l i).labels
    have hbound (C : (Y).Circuit) (hC : C ∈ out.localCircuits) (p : _ × _)
        (hp' : p ∈ C.passages) :
        G.childPassagePrice D P W B entry exit (.inl ((π) r)) T θ p ≤ env ((Y).head p.1) := by
      let i : {C // C ∈ out.localCircuits} := ⟨C, hC⟩
      have hi := hprice i
      change C.passages = _ at hi
      rw [hi] at hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      exact hp (f i) (List.mem_map_of_mem (List.mem_attach _ i)) q hq
    have hh := out.localCost env hb hbound
    have heq :
        (H.map (fun C : Row => (C.1.passages.map (G.restoredPassagePrice D P W B entry exit r T θ)).sum)).sum =
        (out.localCircuits.map ((Y).passageCost
          (G.childPassagePrice D P W B entry exit (.inl ((π) r)) T θ))).sum := by
      unfold H
      rw [List.map_map, ← (List.attach_map_val (l := out.localCircuits)
        (f := (Y).passageCost (G.childPassagePrice D P W B entry exit (.inl ((π) r)) T θ)))]
      congr 1
      apply List.map_congr_left
      intro i _
      unfold passageCost
      rw [hprice i, List.map_map]
      rfl
    rw [heq]
    exact hh

end
end ATSP.Network

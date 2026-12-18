import ATSP.CoverAssemble

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} (G : Network V A)

local notation "L" => (A × Bool) ⊕ (V × Bool)

/-- Suppress switches but keep the order and multiplicity of all original
arcs. A projected circuit uses the same ports as its split circuit. -/
def Walk.projectCover : {u v : V × Bool} → G.coverSplit.Walk u v → G.Walk u.1 v.1
  | _, _, .nil u => .nil u.1
  | _, _, .cons (.inl (a, b)) P => .cons a (projectCover (u := (G.head a, b)) P)
  | _, _, .cons (.inr (w, b)) P => projectCover (u := (w, !b)) P

theorem Walk.projectCover_arcs {u v : V × Bool} (P : G.coverSplit.Walk u v) :
    (P.projectCover G).arcs = P.arcs.filterMap (fun e : L => e.elim (some ∘ Prod.fst) (fun _ => none)) := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rcases e with ⟨a, b⟩ | ⟨w, b⟩
    · simp [Walk.projectCover, Walk.arcs]
      exact ih
    · simp [Walk.projectCover, Walk.arcs]
      exact ih

theorem Walk.projectCover_vertices {u v : V × Bool} (P : G.coverSplit.Walk u v) :
    (P.projectCover G).vertices = Prod.fst '' P.vertices := by
  induction P with
  | nil => simp [Walk.projectCover, Walk.vertices]
  | cons e P ih =>
    rcases e with ⟨a, b⟩ | ⟨w, b⟩
    · simp [Walk.projectCover, Walk.vertices, coverSplit, Set.image_insert_eq]
      exact congrArg (insert (G.tail a)) ih
    · change (P.projectCover G).vertices = Prod.fst '' insert (w, b) P.vertices
      rw [Set.image_insert_eq, ih]
      have hm : w ∈ Prod.fst '' P.vertices := ⟨(w, !b), P.start_mem, rfl⟩
      exact (Set.insert_eq_of_mem hm).symm

private theorem switch_in_walk {u v : V × Bool} (P : G.coverSplit.Walk u v)
    (h : u.2 = false) (h' : v.2 = true) : ∃ w, Sum.inr (w, false) ∈ P.arcs := by
  induction P with
  | nil => simp_all
  | cons e P ih =>
    rcases e with ⟨a, b⟩ | ⟨w, b⟩
    · obtain ⟨w, hw⟩ := ih h h'
      exact ⟨w, List.mem_cons_of_mem _ hw⟩
    · have hb : b = false := h
      subst b
      exact ⟨w, List.mem_cons_self⟩

/-- Every lower-to-upper segment between private visits passes through a real
backbone vertex. This applies to the repaired split walks returned by the
cover theorem, which proves the restrictions on their support. -/
theorem private_cover_segment_attaches {x : A → ℚ} {rank : V → ℕ} {B privateVertices : Set V}
    (hprivate : ∀ a, 0 < x a → G.head a ∈ privateVertices → rank (G.head a) < rank (G.tail a))
    {u v : V} (P : G.coverSplit.Walk (u, false) (v, true))
    (hP : ∀ e ∈ P.arcs, G.CoverSplitAllowed x rank B e) :
    ∃ w ∈ B \ privateVertices, w ∈ (P.projectCover G).vertices := by
  obtain ⟨w, hw⟩ := G.switch_in_walk P rfl rfl
  obtain ⟨hB, a, ha, hpos, hab⟩ := hP (.inr (w, false)) hw
  have hn : w ∉ privateVertices := fun h => (hprivate a hpos (ha ▸ h)).not_ge hab
  exact ⟨w, ⟨hB, hn⟩, (Walk.projectCover_vertices G P).symm ▸
    ⟨(w, false), (P.endpoints_mem hw).1, rfl⟩⟩

def Circuit.projectCover (C : G.coverSplit.Circuit) : G.Circuit :=
  ⟨C.1.1, C.2.projectCover G⟩

/-- Every retained split circuit using a private exterior arc has a real
inherited-backbone visit. The private arrival is upper, the departure
lower, and balance forces the intervening downward switch. Cutting there
exposes the complementary lower-to-upper walk in the same circuit. -/
theorem private_cover_circuit_attaches [Fintype A] [Fintype V]
    {x : A → ℚ} {rank : V → ℕ} {B privateVertices : Set V}
    (hsub : privateVertices ⊆ B)
    (hin : ∀ a, 0 < x a → G.head a ∈ privateVertices → rank (G.head a) < rank (G.tail a))
    (hout : ∀ a, 0 < x a → G.tail a ∈ privateVertices → rank (G.tail a) < rank (G.head a))
    (C : G.coverSplit.Circuit)
    (hC : ∀ e ∈ C.2.arcs, G.CoverSplitAllowed x rank B e)
    {a : A} {b : Bool} (ha : Sum.inl (a, b) ∈ C.2.arcs)
    (hp : G.tail a ∈ privateVertices ∨ G.head a ∈ privateVertices) :
    ∃ w ∈ B \ privateVertices, w ∈ (C.projectCover G).2.vertices := by
  have hlo (v : V) (hv : v ∈ privateVertices) :
      G.indegree (fun a => C.2.counts (.inl (a, false))) v = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : G.head e = v
    · simp only [if_pos he]
      by_contra hz
      have h := hC (.inl (e, false)) ((C.2.counts_pos _).mp (Nat.pos_of_ne_zero hz))
      exact (hin e (h.2 (Or.inr (he ▸ hsub hv))) (he ▸ hv)).not_ge h.1
    · simp [he]
  have hup (v : V) (hv : v ∈ privateVertices) :
      G.outdegree (fun a => C.2.counts (.inl (a, true))) v = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : G.tail e = v
    · simp only [if_pos he]
      by_contra hz
      have h := hC (.inl (e, true)) ((C.2.counts_pos _).mp (Nat.pos_of_ne_zero hz))
      exact (hout e (h.2 (Or.inl (he ▸ hsub hv))) (he ▸ hv)).not_ge h.1
    · simp [he]
  have hdown : ∃ v ∈ privateVertices, Sum.inr (v, true) ∈ C.2.arcs := by
    rcases hp with h | h
    · have hb : b = false := by
        cases b
        · rfl
        · have hh := hC _ ha
          exact ((hout a (hh.2 (Or.inl (hsub h))) h).not_ge hh.1).elim
      subst b
      have hpositive : 0 < G.outdegree (fun a => C.2.counts (.inl (a, false))) (G.tail a) := by
        apply ((C.2.counts_pos _).mpr ha).trans_le
        unfold outdegree
        have hs := Finset.single_le_sum (f := fun e => if G.tail e = G.tail a then
          C.2.counts (.inl (e, false)) else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simpa only [if_true] using hs
      have hb := C.2.balanced (G.tail a, false)
      rw [G.coverSplit_indegree, G.coverSplit_outdegree, hlo _ h] at hb
      refine ⟨_, h, (C.2.counts_pos _).mp ?_⟩
      simp only [Bool.not_false, zero_add] at hb
      omega
    · have hb : b = true := by
        cases b
        · have hh := hC _ ha
          exact ((hin a (hh.2 (Or.inr (hsub h))) h).not_ge hh.1).elim
        · rfl
      subst b
      have hpositive : 0 < G.indegree (fun a => C.2.counts (.inl (a, true))) (G.head a) := by
        apply ((C.2.counts_pos _).mpr ha).trans_le
        unfold indegree
        have hs := Finset.single_le_sum (f := fun e => if G.head e = G.head a then
          C.2.counts (.inl (e, true)) else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simpa only [if_true] using hs
      have hb := C.2.balanced (G.head a, true)
      rw [G.coverSplit_indegree, G.coverSplit_outdegree, hup _ h] at hb
      refine ⟨_, h, (C.2.counts_pos _).mp ?_⟩
      simp only [Bool.not_true, zero_add] at hb
      omega
  obtain ⟨v, -, hv⟩ := hdown
  obtain ⟨pre, post, he, hverts⟩ := C.2.cut_at_arc hv
  let S : G.coverSplit.Walk (v, false) (v, true) := post.append pre
  have hS (e : L) (he' : e ∈ S.arcs) : G.CoverSplitAllowed x rank B e := by
    apply hC
    rw [he]
    change e ∈ (post.append pre).arcs at he'
    rw [Walk.arcs_append] at he'
    exact (List.mem_append.mp he').elim (fun h => List.mem_append_right _
      (List.mem_cons_of_mem _ h)) (List.mem_append_left _)
  obtain ⟨w, hw, hw'⟩ := G.private_cover_segment_attaches hin S hS
  refine ⟨w, hw, ?_⟩
  rw [Walk.projectCover_vertices] at hw'
  change w ∈ (C.2.projectCover G).vertices
  rw [Walk.projectCover_vertices]
  obtain ⟨u, hu, heq⟩ := hw'
  refine ⟨u, (C.2.mem_vertexList u).mp ?_, heq⟩
  rw [hverts]
  change u ∈ (post.append pre).vertices at hu
  rw [Walk.vertices_append] at hu
  exact hu.elim (fun h => List.mem_append_right _ ((post.mem_vertexList _).mpr h))
    (fun h => List.mem_append_left _ ((pre.mem_vertexList _).mpr h))


end ATSP.Network

import DirectedSteiner.Lower.EarlyLayers

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem predecessor_sequence {A : Arcs V} {H : ℕ} {r : V → ℕ}
    (hr : Ranked G r H) (ha : G.Feasible A) :
    ∃ pos : ℕ → V → V, ∀ t ∈ G.terminals,
      pos 0 t = G.root ∧
      (∀ i, r t ≤ i → pos i t = t) ∧
      (∀ i, i < r t → (pos i t,pos (i+1) t) ∈ A ∧ r (pos i t) = i) ∧
      ∀ i j, j ≤ i → pos j (pos i t) = pos j t := by
  obtain ⟨hs,U,hg,hc⟩ := G.prune_spec A
  have incoming (v : V) : ∃ u, Reach G.root A v → 0 < r v →
      Reach G.root A u ∧ (u,v) ∈ A := by
    by_cases h : Reach G.root A v
    · cases hg.reached v (hc v h) with
      | root => exact ⟨G.root,fun _ hp => ((hr.1 ▸ hp : 0 < 0).false).elim⟩
      | @step u v hp he => exact ⟨u,fun _ _ => ⟨hp.mono hs,hs he⟩⟩
    · exact ⟨G.root,fun hv => (h hv).elim⟩
  choose f hf using incoming
  have rank {u v : V} (he : (u,v) ∈ A) : r v = r u + 1 := hr.2.2 _ (ha.1 he)
  have hz (v : V) (hv : Reach G.root A v) : r v = 0 → v = G.root := by
    cases hv with
    | root => exact fun _ => rfl
    | step _ he => have := rank he; omega
  let pos (i : ℕ) (t : V) := f^[r t - i] t
  refine ⟨pos,?_⟩
  intro t ht
  have chain (d : ℕ) (hd : d ≤ r t) :
      Reach G.root A (f^[d] t) ∧ r (f^[d] t) = r t - d := by
    induction d with
    | zero => exact ⟨ha.2 t ht,by simp⟩
    | succ d ih =>
      obtain ⟨hp,hd'⟩ := ih (by omega)
      obtain ⟨hr',he⟩ := hf _ hp (by omega)
      rw [Function.iterate_succ_apply']
      exact ⟨hr',by have := rank he; omega⟩
  have spec (i : ℕ) : Reach G.root A (pos i t) ∧ r (pos i t) = r t - (r t - i) :=
    chain _ (Nat.sub_le _ _)
  refine ⟨hz _ (spec 0).1 (by rw [(spec 0).2]; omega),?_,?_,?_⟩
  · intro i hi
    simp [pos,Nat.sub_eq_zero_of_le hi]
  · intro i hi
    have he : pos i t = f (pos (i+1) t) := by
      unfold pos
      rw [show r t - i = (r t - (i+1)).succ by omega,Function.iterate_succ_apply']
    obtain ⟨hu,hr'⟩ := spec (i+1)
    exact ⟨he.symm ▸ (hf _ hu (by omega)).2,by rw [(spec i).2]; omega⟩
  · intro i j hj
    have he : r (pos i t) - j + (r t - i) = r t - j := by rw [(spec i).2]; omega
    unfold pos at he ⊢
    rw [← Function.iterate_add_apply,he]

theorem padded_paths {A : Arcs V} {S : Shape} {r : V → ℕ}
    (hr : Ranked G r S.levels) (ha : G.Feasible A) :
    ∃ P : Paths G A S, UniqueSteps P r := by
  obtain ⟨pos,hpos⟩ := predecessor_sequence hr ha
  let node (i : ℕ) (t : V) :=
    (List.range i).reverse.map (fun j => pos (j+1) t)
  let arc (i : ℕ) (t : V) : Arcs V :=
    if t ∈ G.terminals ∧ i < r t then {(pos i t,pos (i+1) t)} else ∅
  have next (i : ℕ) (t : V) : node (i+1) t = pos (i+1) t :: node i t := by
    simp [node,List.range_succ]
  have head (i : ℕ) (t : V) (ht : t ∈ G.terminals) :
      atEnd G.root (node i t) = pos i t := by
    cases i with
    | zero => exact (hpos t ht).1.symm
    | succ i => rw [next,atEnd]
  have paid (i : ℕ) (t : V) (e : V × V) (he : e ∈ arc i t) :
      t ∈ G.terminals ∧ i < r t ∧ e = (pos i t,pos (i+1) t) := by
    unfold arc at he
    split at he
    · rename_i h
      exact ⟨h.1,h.2,mem_singleton.mp he⟩
    · simp at he
  have unique (i : ℕ) (e : V × V) (t : V) (he : e ∈ arc i t) :
      r e.1 = i ∧ node (i+1) t = node (i+1) e.2 := by
    obtain ⟨ht,hi,rfl⟩ := paid i t e he
    refine ⟨((hpos t ht).2.2.1 i hi).2,?_⟩
    apply List.map_congr_left
    intro j hj
    exact ((hpos t ht).2.2.2 (i+1) (j+1) (List.mem_range.mp (List.mem_reverse.mp hj))).symm
  refine ⟨⟨node,arc,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i v
    simp [node]
  · intro v
    rfl
  · intro i v
    rw [next,List.tail_cons]
  · intro t ht
    rw [head _ _ ht]
    exact (hpos t ht).2.1 _ (hr.2.1 t ht)
  · intro i v e he
    obtain ⟨ht,hi,rfl⟩ := paid i v e he
    exact ((hpos v ht).2.2.1 i hi).1
  · intro i _ t ht
    rw [head _ _ ht,fromEnd,next,List.tail_cons,head _ _ ht]
    by_cases hi : i < r t
    · exact .step .root (by simp [arc,ht,hi])
    · rw [(hpos t ht).2.1 i (by omega),(hpos t ht).2.1 (i+1) (by omega)]
      exact .root
  · intro i _ e
    refine ⟨{node (i+1) e.2},?_,fun v _ he => mem_singleton.mpr (unique i e v he).2⟩
    rw [card_singleton]
    have := S.many i
    omega
  · exact fun i _ e => ⟨node (i+1) e.2,fun t _ => unique i e t⟩

end DirectedSteiner.Rounding.FiniteLP

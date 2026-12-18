import DirectedSteiner.Rounding.Integral

/-! Prune only by step length and reachability. A feasible tree no more expensive than the threshold supplies one surviving leaf for every label. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type}

def ancestor (i : ℕ) (w : List V) := w.drop (w.length-i)

theorem ancestor_length {i : ℕ} {w : List V} (hi : i ≤ w.length) :
    (ancestor i w).length = i := by rw [ancestor,List.length_drop]; omega

theorem ancestor_succ {i : ℕ} {w : List V} (hi : i < w.length) :
    ∃ v : V, ancestor (i+1) w = v :: ancestor i w := by
  unfold ancestor
  have h : w.length-(i+1) < w.length := by omega
  rw [List.drop_eq_getElem_cons h,show w.length-(i+1)+1 = w.length-i by omega]
  exact ⟨_,rfl⟩

theorem Paths.ancestor_node {G : Net V} {A : Arcs V} {S : Shape} (H : Paths G A S)
    {i j : ℕ} (hi : i ≤ j) (v : V) : ancestor i (H.node j v) = H.node i v := by
  rw [ancestor,H.length]
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show j+1-i = 1+(j-i) by omega,← List.drop_drop (i:=j-i) (j:=1),
      List.drop_one,H.prev,ih]

structure Market (V : Type) where
  G : Net V
  c : Cost V
  j : ℕ
  P : ℝ
  q : ℝ

variable [Fintype V]

namespace Market
variable (M : Market V)

def ok (w : List V) :=
  Reach (fromEnd M.G.root w) M.G.arcs (atEnd M.G.root w) ∧ Allocation.delta M.G M.c w ≤ M.P

def leaves (t : V) : Finset (List V) :=
  (words V M.j).filter (fun o => t ∈ M.G.terminals ∧ atEnd M.G.root o = t ∧
    ∀ i < M.j, M.ok (ancestor (i+1) o))

theorem mem {t : V} {o : List V} :
    o ∈ M.leaves t ↔ o.length = M.j ∧ t ∈ M.G.terminals ∧ atEnd M.G.root o = t ∧
      ∀ i < M.j, M.ok (ancestor (i+1) o) := by
  rw [leaves,mem_filter,in_words]

theorem size (t : V) : (M.leaves t).card ≤ Fintype.card V ^ M.j :=
  (card_filter_le ..).trans_eq (num_words _)

def Ready := ∀ t ∈ M.G.terminals, (M.leaves t).Nonempty

theorem comparator {A : Arcs V} {S : Shape} (H : Paths M.G A S)
    (ha : A ⊆ M.G.arcs) (hc : M.c.bill A ≤ M.P) (hs : S.levels = M.j)
    {t : V} (ht : t ∈ M.G.terminals) :
    H.node S.levels t ∈ M.leaves t := by
  refine M.mem.mpr ⟨(H.length _ _).trans hs,ht,H.finish t ht,fun i hi => ?_⟩
  rw [← hs] at hi
  rw [H.ancestor_node hi t]
  have hr := H.connects i hi t ht
  have hl := H.legal i t
  exact ⟨hr.mono (hl.trans ha),(M.G.distance_bound M.c _ _ (hl.trans ha) hr).trans
    ((M.c.mono hl).trans hc)⟩

end Market
end DirectedSteiner.Rounding

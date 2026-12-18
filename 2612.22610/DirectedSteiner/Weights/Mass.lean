import DirectedSteiner.Weights.Leaves

/-! Descendant masses are defined by their leaf sums. The child recurrence permits computing them by one bottom-up traversal. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

abbrev Shares (V : Type) := V → List V → ℝ

namespace Market
variable {V : Type} [Fintype V] (M : Market V)

structure Valid (z : Shares V) : Prop where
  pos : ∀ t, ∀ o ∈ M.leaves t, 0 ≤ z t o
  unit : ∀ t ∈ M.G.terminals, ∑ o ∈ M.leaves t, z t o = 1

def mass (z : Shares V) (p : List V) (t : V) :=
  ∑ o ∈ M.leaves t, if ancestor p.length o = p then z t o else 0

def winner (z : Shares V) (p : List V) : V :=
  (exists_max_image (univ : Finset V) (M.mass z p) ⟨M.G.root,mem_univ _⟩).choose

def allocation (z : Shares V) : Allocation V where
  cap p := M.mass z p (M.winner z p)
  mass := M.mass z

theorem max_mass (z : Shares V) (p : List V) (t : V) :
    M.mass z p t ≤ (M.allocation z).cap p :=
  (exists_max_image (univ : Finset V) (M.mass z p)
    ⟨M.G.root,mem_univ _⟩).choose_spec.2 t (mem_univ _)

theorem recurse (z : Shares V) (p : List V) (hp : p.length < M.j) (t : V) :
    M.mass z p t = ∑ v, M.mass z (v::p) t := by
  simp only [mass,List.length_cons]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro o ho
  have he := (M.mem.mp ho).1
  obtain ⟨v,hv⟩ := ancestor_succ (hp.trans_eq he.symm)
  simp only [hv,List.cons.injEq]
  by_cases ha : ancestor p.length o = p <;> simp [ha]

theorem absent (z : Shares V) (p : List V) (t : V) (ht : t ∉ M.G.terminals) :
    M.mass z p t = 0 :=
  sum_eq_zero (fun _ ho => (ht (M.mem.mp ho).2.1).elim)

theorem leaf_zero (z : Shares V) {p : List V} (hp : p.length = M.j) {t : V}
    (ht : t ≠ atEnd M.G.root p) : M.mass z p t = 0 := by
  apply sum_eq_zero
  intro o ho
  obtain ⟨he,_,hv,_⟩ := M.mem.mp ho
  rw [show ancestor p.length o = o by simp [ancestor,hp,he]]
  exact ite_eq_right (fun h => ht (hv.symm.trans (by rw [h])))

variable {M} {z : Shares V}

theorem Valid.nonneg (h : M.Valid z) (p : List V) (t : V) : 0 ≤ M.mass z p t := by
  apply sum_nonneg
  intro o ho
  split
  · exact h.pos t o ho
  · exact le_rfl

theorem Valid.le_one (h : M.Valid z) (p : List V) (t : V) : M.mass z p t ≤ 1 := by
  by_cases ht : t ∈ M.G.terminals
  · rw [← h.unit t ht]
    apply sum_le_sum
    intro o ho
    split
    · exact le_rfl
    · exact h.pos t o ho
  · rw [M.absent z p t ht]; exact zero_le_one

theorem Valid.root (h : M.Valid z) (t : V) (ht : t ∈ M.G.terminals) :
    M.mass z [] t = 1 := by simpa [mass,ancestor] using h.unit t ht

theorem Valid.child (h : M.Valid z) {p : List V} (hp : p.length < M.j) (v t : V) :
    M.mass z (v::p) t ≤ M.mass z p t := by
  rw [M.recurse z p hp t]
  exact single_le_sum (fun u _ => h.nonneg (u::p) t) (mem_univ v)

theorem Valid.rules (h : M.Valid z) (ht : M.G.terminals.Nonempty) :
    (M.allocation z).Rules M.G M.j := by
  constructor
  · obtain ⟨t,ht⟩ := ht
    exact le_antisymm (h.le_one _ _) ((h.root t ht).symm.trans_le (M.max_mass z [] t))
  · exact h.root
  · exact fun p _ => ⟨h.nonneg _ _,fun t => ⟨h.nonneg _ _,M.max_mass ..⟩⟩
  · intro p hp v
    exact (h.child hp v (M.winner z (v::p))).trans (M.max_mass ..)
  · intro p hp
    ext t
    simp only [Finset.sum_apply]
    exact M.recurse z p hp t
  · intro p hp t
    split
    · rename_i ht
      apply le_antisymm (M.max_mass z p t)
      by_cases he : M.winner z p = t
      · exact le_of_eq (congrArg (M.mass z p) he)
      · exact (M.leaf_zero z hp (fun hx => he (hx.trans ht.symm))).trans_le (h.nonneg p t)
    · rename_i hn; exact M.leaf_zero z hp hn
  · exact fun p _ t ht => M.absent _ _ _ ht

theorem eligible {p : List V} (hp : 0 < (M.allocation z).cap p)
    {i : ℕ} (hi : i < M.j) (he : p.length = i+1) : M.ok p := by
  by_contra hn
  have hx : (M.allocation z).cap p = 0 := by
    apply sum_eq_zero
    intro o ho
    rw [he]
    apply ite_eq_right
    intro hh
    exact hn (hh ▸ (M.mem.mp ho).2.2.2 i hi)
  exact hp.ne' hx

theorem live (M : Market V) (z : Shares V) : (M.allocation z).Live M.G M.j :=
  fun _ hi _ hw hp => (eligible hp hi (in_words.mp hw)).1

end Market
end DirectedSteiner.Rounding

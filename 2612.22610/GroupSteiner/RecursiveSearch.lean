import GroupSteiner.RecursiveSearch.Solver

/-! Proposition 3.2. The recursive search and its polynomial comparison
bound. The group type is the finite universe of original group indices. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Search
variable {G : Type} [Fintype G] [DecidableEq G] {P : Params}

/-- The output is compared to every feasible active report, in particular
to a maximum one. The work estimate uses k+1 to cover the empty universe. -/
theorem prop_solver (d : Problem P G P.S) (active : Finset G) :
    let result := search d active
    d.family.can result.report ∧ result.report ⊆ active ∧
      (∀ a, d.family.can a → a ⊆ active → a.card ≤ 2*P.L*result.report.card) ∧
      result.visits ≤ polyBase P (Fintype.card G) ^ searchDegree ∧
      result.slots ≤ polyBase P (Fintype.card G) ^ totalDegree := by
  let r := search d active
  exact ⟨r.feasible,r.sub,search_ratio d active,r.bound.trans (capacity_root _ _),
    r.accounting.trans ((Nat.mul_le_mul_right _ r.bound).trans (slots_root _ _))⟩

namespace Search

theorem DAG.Path.length_rank {V E : Type*} {D : DAG V E}
    {u v : V} {l : List E} (hp : D.Path u l v) : D.rank u + l.length ≤ D.rank v := by
  induction hp with
  | nil => simp
  | cons e _ ih =>
    rw [List.length_cons]
    have := D.up e
    omega

/-- A nonterminal instance of either branch of search. -/
def oneEdge : DAG ℕ Unit := ⟨0,1,by decide,fun _ => 0,fun _ => 1,id,fun _ => by decide⟩

theorem oneEdge_bounds {h : ℕ} (hh : P.p ≤ h) : oneEdge.Bounds P h where
  lower := hh
  arcs := by simp; exact Nat.one_le_pow _ _ (by decide)
  path := ⟨[()],.cons () (.nil _)⟩
  short := by
    intro l hp
    have he : 0 + l.length ≤ 1 := hp.length_rank
    unfold Params.r
    omega

theorem nontrivial_search {h : ℕ} (hh : P.p ≤ h) (hs : h ≤ P.S) (i : G) :
    let d : Problem P G P.S :=
      .node oneEdge (oneEdge_bounds hh) hs (fun _ => .leaf {i})
    (search d {i}).report = {i} := by
  let d : Problem P G P.S := .node oneEdge (oneEdge_bounds hh) hs (fun _ => .leaf {i})
  have sol : d.family.can {i} := by
    refine Problem.node_iff.mpr ⟨[()],.cons () (.nil _),?_⟩
    simpa only [union_empty] using!
      (Covers.cons (e:=()) (F:=fun _ : Unit => terminal ({i} : Finset G))
        (s:={i}) (show ({i} : Finset G) ⊆ {i} from Subset.rfl) Covers.nil)
  have hpos := search_ratio d {i} {i} sol Subset.rfl
  have hn : (search d {i}).report.Nonempty := by
    by_contra! hz
    simp [hz] at hpos
  exact (eq_of_subset_of_card_le (search d {i}).sub (by simpa using card_pos.mpr hn))

end Search
end GroupSteiner

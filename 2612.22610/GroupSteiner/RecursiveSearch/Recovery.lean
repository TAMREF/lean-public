import GroupSteiner.RecursiveSearch.Replay

/-! Every local solution can be realized with the default paths and the
actual answers in its transcript. The auxiliary completion outside the
transcript is used only to transport the feasibility proof. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search
variable {V E G : Type*} [DecidableEq G] {P : Params} {x h : ℕ}
  {F : E → Family G} (O : Oracle P x h F) (R : Finset (Request E G))

def stored (e : E) : Family G where
  can a := a = ∅ ∨ ∃ r ∈ R, r.edge = e ∧ a ⊆ O.reply r
  empty := Or.inl rfl
  down := by
    intro a b ha hb
    rcases ha with rfl | ⟨r,hr,he,hs⟩
    · exact Or.inl (subset_empty.mp hb)
    · exact Or.inr ⟨r,hr,he,hb.trans hs⟩

omit [DecidableEq G] in
theorem stored_sub {e : E} {a : Finset G} (ha : (stored O R e).can a) : (F e).can a := by
  rcases ha with rfl|⟨r,_,rfl,hs⟩
  · exact (F e).empty
  · exact (F _).down (O.feasible r) hs

private def auxSets (r : Request E G) := r.active.powerset.filter (stored O R r.edge).can

private def auxReply (r : Request E G) := if r ∈ R then O.reply r else bestSet (auxSets O R r)

private def completion (hx : x+A*h ≤ P.L) : Oracle P x h (stored O R) where
  reply := auxReply O R
  feasible := by
    intro r
    unfold auxReply
    split
    · exact Or.inr ⟨r,‹_›,rfl,Subset.rfl⟩
    · rcases bestSet_mem (auxSets O R r) with ht|ht
      · rw [ht]; exact (stored O R _).empty
      · exact (mem_filter.mp ht).2
  active := by
    intro r
    unfold auxReply
    split
    · exact O.active r
    · rcases bestSet_mem (auxSets O R r) with ht|ht
      · rw [ht]; exact empty_subset _
      · exact mem_powerset.mp (mem_filter.mp ht).1
  reward := by
    intro r s hf ha
    unfold auxReply
    split
    · exact O.reward r s (stored_sub O R hf) ha
    · exact Nat.mul_le_mul ((childParam_le ..).trans (hx.trans P.L_le_Q))
        (le_bestSet (mem_filter.mpr ⟨mem_powerset.mpr ha,hf⟩))

theorem recover [Fintype E] (D : DAG V E) (bd : D.Bounds P h)
    (active : Finset G) (hx : x+A*h ≤ P.L) :
    let out := localSolve D O active
    Solution D (stored O out.calls) out.groups := by
  let t := localSolve D O active
  have ha : Agree O (completion O t.calls hx) t.calls := by
    intro r hr
    exact (ite_eq_left hr).symm
  have he := (local_spec D (completion O t.calls hx) active bd hx le_rfl).1.1
  rw [← replay (D:=D) (active:=active) ha] at he
  exact he

end GroupSteiner.Search

import GroupSteiner.Main.Rational

/-! Small end-to-end witnesses. Neither proof unfolds a large search
numerically. They exercise endpoint cases of the specification. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Examples

def edge (q : ℚ) (hq : 0 ≤ q) : Instance Bool Unit Unit where
  root := false
  left _ := false
  right _ := true
  cost _ := q
  nonneg _ := hq
  groups v := if v then {()} else ∅

theorem one_group (q : ℚ) (hq : 0 ≤ q) :
    (edge q hq).solve = some univ := by
  let : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  let I := edge q hq
  have hf : I.feasible univ := by
    have ht : I.integral.Tree (insert () ∅) (insert true {false}) :=
      Network.Tree.grow (N:=I.integral) (e:=()) (u:=false) (v:=true) .root
        (mem_singleton_self _) (by simp [I,Instance.integral,edge])
        (Or.inl ⟨rfl,rfl⟩) (notMem_empty _)
    have he : (univ : Finset Unit) = insert () ∅ := by ext; simp
    rw [he]
    exact ⟨_,ht,fun i => ⟨true,mem_insert_self _ _,by cases i; simp [I,edge]⟩⟩
  change I.solve = _
  cases hs : I.solve with
  | none => exact (I.none_iff.mp hs ⟨_,hf⟩).elim
  | some S =>
    obtain ⟨U,ht,hg⟩ := (I.exact_result hs).1
    obtain ⟨v,hv,hv'⟩ := hg ()
    have he : v = true := by
      cases v
      · simp [I,edge] at hv'
      · rfl
    have hn : S.Nonempty := by
      by_contra! hz
      have hc := ht.size
      rw [hz,card_empty,zero_add] at hc
      have hu := eq_of_subset_of_card_le (singleton_subset_iff.mpr ht.contains)
        (by rw [hc,card_singleton])
      rw [← hu,he] at hv
      simp [I,Instance.integral,edge] at hv
    obtain ⟨i,hi⟩ := hn
    exact congrArg some (eq_univ_of_forall (fun j => (Subsingleton.elim i j) ▸ hi))

def emptyGroup : Instance Unit Empty Unit :=
  ⟨(),Empty.elim,Empty.elim,Empty.elim,(fun e => nomatch e),fun _ => ∅⟩

theorem detects_empty_group : emptyGroup.solve = none := by
  apply emptyGroup.none_iff.mpr
  rintro ⟨_,_,_,hc⟩
  obtain ⟨v,_,h⟩ := hc ()
  exact notMem_empty _ h

end GroupSteiner.Examples

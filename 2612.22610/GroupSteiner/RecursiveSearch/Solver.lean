import GroupSteiner.RecursiveSearch.Problem
import GroupSteiner.RecursiveSearch.Recovery
import GroupSteiner.RecursiveSearch.Complexity

/-! Structural evaluation of recursive problems. The proofs in Evaluation
certify the report and the two count fields at construction time. No oracle, optimum,
or list of descendants is supplied to the root algorithm. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {P : Params} {s h x k : ℕ} {G E V : Type} [DecidableEq G]

structure Evaluation (P : Params) (k s x : ℕ) (F : Family G) (active : Finset G) where
  report : Finset G
  visits : ℕ
  slots : ℕ
  feasible : F.can report
  sub : report ⊆ active
  reward : ∀ a, F.can a → a ⊆ active → x*a.card ≤ P.Q*report.card
  bound : visits ≤ capacity P k s x
  accounting : slots ≤ visits * allowance P k

def Algorithm (P : Params) (k s : ℕ) (F : Family G) :=
  ∀ (x : ℕ), x+A*s ≤ P.L → ∀ active, Evaluation P k s x F active

def leafSearch (P : Params) (k s : ℕ) (g : Finset G) :
    Algorithm P k s (terminal g) := fun x hx active => by
  refine ⟨if x = 0 then ∅ else active ∩ g, 1, k+1, ?_, ?_, ?_, capacity_pos ..,
    by rw [one_mul]; exact basic_slots P k⟩
  · split
    · exact empty_subset _
    · exact inter_subset_right
  · split
    · exact empty_subset _
    · exact inter_subset_left
  · intro a ha hs
    split
    · rename_i hz; simp [hz]
    · exact Nat.mul_le_mul ((Nat.le_add_right _ _).trans (hx.trans P.L_le_Q))
        (card_le_card (subset_inter hs ha))

theorem residual (hs : h ≤ s) (hx : x+A*s ≤ P.L) (l : ℕ) :
    childParam x h l + A*(s-h) ≤ P.L := by
  apply (Nat.add_le_add_right (childParam_le x h l) _).trans
  rw [add_assoc,← mul_add,Nat.add_sub_of_le hs]
  exact hx

variable {F : E → Family G} (hs : h ≤ s) (hx : x+A*s ≤ P.L)
  (children : ∀ e, Algorithm P k (s-h) (F e))

def childRun (r : Request E G) :=
  children r.edge (childParam x h r.len) (residual hs hx _) r.active

def childOracle : Oracle P x h F where
  reply r := (childRun hs hx children r).report
  feasible r := (childRun hs hx children r).feasible
  active r := (childRun hs hx children r).sub
  reward r := (childRun hs hx children r).reward

def skip (P : Params) (k s x : ℕ) (F : Family G) (active : Finset G)
    (hz : x = 0 ∨ active = ∅) : Evaluation P k s x F active where
  report := ∅
  visits := 1
  slots := k+1
  feasible := F.empty
  sub := empty_subset _
  reward := by
    intro a _ hs
    rcases hz with rfl|rfl
    · simp
    · simp [subset_empty.mp hs]
  bound := capacity_pos ..
  accounting := by rw [one_mul]; exact basic_slots P k

variable [Fintype G] [Fintype E]

def assemble (D : DAG V E) (bd : D.Bounds P h) (hs : h ≤ s) (sup : s ≤ P.S) (hk : Fintype.card G ≤ k)
    (children : ∀ e, Algorithm P k (s-h) (F e)) :
    Algorithm P k s (nodeFamily D F bd.path) := fun x hx active =>
  if hz : x = 0 ∨ active = ∅ then skip _ _ _ _ _ _ hz
  else
    let O := childOracle hs hx children
    let r := localSolve D O active
    let w := fun i => (childRun hs hx children i).visits
    let u := fun i => (childRun hs hx children i).slots
    let a := localSlots P k h E active.card
    have hx' := (Nat.add_le_add_left (Nat.mul_le_mul_left A hs) x).trans hx
    have spec := local_spec D O active bd hx' ((card_le_univ active).trans hk)
    ⟨r.groups,1 + ∑ i ∈ r.calls, cost x h w i, a + ∑ i ∈ r.calls, cost x h u i,
      spec.1.1,spec.1.2,spec.2.2,
      work_step hs bd.lower spec.2.1 w (fun i _ _ => (childRun hs hx children i).bound),
      slots_step r.calls x h u w (local_poly bd (hs.trans sup) ((card_le_univ active).trans hk))
        (fun i => (childRun hs hx children i).accounting)⟩

omit [Fintype E] in
def solve (hk : Fintype.card G ≤ k) : {s : ℕ} → (d : Problem P G s) → s ≤ P.S → Algorithm P k s d.family
  | _, .leaf g, _ => leafSearch P k _ g
  | _, @Problem.node _ _ _ _ _ _ _ D bd fits desc, sup =>
    assemble D bd fits sup hk (F:=fun e => (desc e).family)
      (fun e => solve hk (desc e) ((Nat.sub_le ..).trans sup))

def search (d : Problem P G P.S) (active : Finset G) :=
  solve (le_refl (Fintype.card G)) d le_rfl (A*P.S)
    (by rw [Params.L,mul_assoc,two_mul]) active

omit [Fintype E] in
theorem search_ratio (d : Problem P G P.S) (active a : Finset G)
    (ha : d.family.can a) (hs : a ⊆ active) :
    a.card ≤ 2*P.L*(search d active).report.card := by
  have ht := (search d active).reward a ha hs
  have hp : 0 < A*P.S := Nat.mul_pos (by decide) P.S_pos
  apply Nat.le_of_mul_le_mul_left _ hp
  apply ht.trans
  rw [Params.Q,Params.L]
  exact le_of_eq (by ring)

end GroupSteiner.Search

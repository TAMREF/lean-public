import GroupSteiner.RecursiveSearch.OneRound
import GroupSteiner.RecursiveSearch.Enumeration

/-! Integer elimination, including the zero-population case. The only
uses of the witness and its assignment are in proofs. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

variable {ι E G V : Type*} {P : Params} {h x U : ℕ} {D : DAG V E} {F : E → Family G}

def heavy [Fintype ι] (a : ℕ) (b : ι → ℕ) :=
  univ.filter (fun i => a < 2 * b i)

theorem halve [Fintype ι] {a : ℕ} (ha : 0 < a) (b : ι → ℕ)
    (hb : 4 * ∑ i, b i ≤ a * Fintype.card ι) :
    2 * (heavy a b).card ≤ Fintype.card ι := by
  have hs : (heavy a b).card * a ≤ 2 * ∑ i, b i := by
    calc
      _ = ∑ _i ∈ heavy a b, a := by simp
      _ ≤ ∑ i ∈ heavy a b, 2*b i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, 2*b i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = _ := (mul_sum ..).symm
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith only [hs,hb]

/-- Any fixed order on the input records suffices for the exchange scan. -/
@[reducible] def rowOrder (S : Finset (Plan E)) : LinearOrder S :=
  LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective

structure Stage (E G : Type*) where
  out : Output E G
  keep : Finset (Plan E)

def blank : Output E G := ⟨∅,∅⟩

variable [DecidableEq G] (O : Oracle P x h F) (active : Finset G)

def screen (U : ℕ) (S : Finset (Plan E)) : Stage E G :=
  if hn : S.Nonempty then
    letI : Nonempty S := hn.to_subtype
    letI := rowOrder S
    let w : S → Plan E := Subtype.val
    let r := round U active O w
    let b := fun i => score P U ((finalFrame U active O w).track i).book
    ⟨r,if Hit P x U r.groups then ∅ else
      (heavy (A*h*(P.Q*U)) b).image w⟩
  else ⟨blank,∅⟩

def Feasible (D : DAG V E) (F : E → Family G) (active : Finset G) (r : Output E G) :=
  Solution D F r.groups ∧ r.groups ⊆ active

variable [Fintype E]

theorem blank_ok (bd : D.Bounds P h) : Feasible D F active blank := by
  obtain ⟨l,hp⟩ := bd.path
  exact ⟨⟨l,hp,Covers.blank _ _⟩,empty_subset _⟩

theorem screen_spec (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) (hu : 0 < U)
    {S : Finset (Plan E)} (v : ∀ i ∈ S, Valid P D i) :
    let z := screen O active U S
    Feasible D F active z.out ∧ weight z.out.calls ≤ P.r ∧ z.keep ⊆ S ∧
    2 * z.keep.card ≤ S.card ∧
    (¬ Hit P x U z.out.groups → ∀ w ∈ S, ∀ a : Finset G,
      a ⊆ active → a.card = U → Assigned P U F w a → w ∈ z.keep) := by
  by_cases hn : S.Nonempty
  · let : Nonempty S := hn.to_subtype
    let := rowOrder S
    let w : S → Plan E := Subtype.val
    let r := round U active O w
    let l := fun i => ((finalFrame U active O w).track i).book
    let b := fun i => score P U (l i)
    let a := A*h*(P.Q*U)
    obtain ⟨hf,hs,hk,hm⟩ := one_round O bd (w:=w) (fun i => v _ i.2) active hu hx
    rw [screen,dite_eq_left hn]
    dsimp only
    refine ⟨⟨hf,hs⟩,hk,?_,?_,?_⟩
    · split
      · exact empty_subset _
      · intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact i.property
    · split
      · simp
      · rename_i miss
        have ha : 0 < a := Nat.mul_pos (lt_trans (by decide) (P.four_le_Ah bd.lower))
            (Nat.mul_pos P.Q_pos hu)
        have hh := halve ha b (hm miss).2
        exact (Nat.mul_le_mul_left _ card_image_le).trans
          (hh.trans_eq (Fintype.card_coe S))
    · intro miss p hp c hc he hc'
      rw [ite_eq_right miss]
      let i : S := ⟨p,hp⟩
      have hl : slots (l i) = p ∧ Logged O active (l i) ∧
          P.Q * gains (l i) ≤ (x+2)*U := (hm miss).1 i
      have hw : Assigned P U F (slots (l i)) c := by rw [hl.1]; exact hc'
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,
          witness_survives O hx bd.lower hu hw he hc hl.2.1 hl.2.2⟩,rfl⟩
  · rw [screen,dite_eq_right hn]
    refine ⟨blank_ok active bd,?_,empty_subset _,by simp,?_⟩
    · simp [blank,weight]
    · exact fun _ w hw => (hn ⟨w,hw⟩).elim

def eliminate (U : ℕ) : ℕ → Finset (Plan E) → Output E G
  | 0, _ => blank
  | n+1, S =>
    if S.Nonempty then
      let z := screen O active U S
      if Hit P x U z.out.groups then z.out
      else
        let r := eliminate U n z.keep
        ⟨r.groups,z.out.calls ∪ r.calls⟩
    else blank

theorem eliminate_spec (bd : D.Bounds P h) (hx : x+A*h ≤ P.L) (hu : 0 < U)
    {S : Finset (Plan E)} (v : ∀ i ∈ S, Valid P D i) (n : ℕ) (hn : S.card < 2^n) :
    let r := eliminate O active U n S
    Feasible D F active r ∧ weight r.calls ≤ (n:ℝ)*P.r ∧
      ∀ w ∈ S, ∀ a : Finset G, a ⊆ active → a.card = U →
        Assigned P U F w a → Hit P x U r.groups := by
  induction n generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using hn)
    refine ⟨blank_ok active bd,?_,?_⟩
    · simp [eliminate,blank,weight]
    · simp [he]
  | succ n ih =>
    rw [eliminate]
    by_cases hs : S.Nonempty
    · rw [ite_eq_left hs]
      obtain ⟨hf,hk,hsub,hhalf,hkeep⟩ := screen_spec O active bd hx hu v
      dsimp only at *
      split
      · rename_i hit
        refine ⟨hf,?_,fun _ _ _ _ _ _ => hit⟩
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) P.r]
      · rename_i miss
        rw [pow_succ] at hn
        obtain ⟨hf',hk',hw'⟩ := ih (S:=(screen O active U S).keep)
          (fun i hi => v i (hsub hi)) (by omega)
        refine ⟨hf', (weight_union _ _).trans ?_,?_⟩
        · push_cast
          linarith only [hk,hk']
        · intro w hw a ha he h
          exact hw' w (hkeep miss w hw a ha he h) a ha he h
    · rw [ite_eq_right hs]
      exact ⟨blank_ok active bd,by simp [blank,weight]; positivity,
        fun w hw => (hs ⟨w,hw⟩).elim⟩

end GroupSteiner.Search

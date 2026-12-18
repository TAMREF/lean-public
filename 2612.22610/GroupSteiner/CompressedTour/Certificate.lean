import GroupSteiner.CompressedTour.Allocation
import GroupSteiner.CompressedTour.Expansion
import GroupSteiner.CompressedTour.Sound

/-! Build the comparison allocation bottom up. Certificates depend on a
hypothetical tour, but the recursive problem is the same for every tour. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

variable {V G : Type} [Fintype V] [DecidableEq G] {X : Space V} {C : Layout} {f : V → Finset G}
    {y : Line V} {u v r : V} {d t n : ℕ}

structure Certificate (X : Space V) (C : Layout) (f : V → Finset G) (y : Line V)
    (d t : ℕ) (u v : V) (n : ℕ) : Prop where
  fits : X.dist u v ≤ (n:ℝ)*C.unit d
  price : (n:ℝ)*C.unit d ≤ ceilingCost X C y d t u v
  can : ∀ b : Block X C d, b.start = u → b.stop = v → n ≤ b.budget →
    (Short X C y d t → b.budget ≤ C.cap) →
    ∀ s, (interval f d s b).family.can (collected X C f y d t s)

theorem Certificate.at_price (h : Certificate X C f y d t u v n) (hd : d ≤ C.D)
    (hn : Near X C y d t u v) (b : Block X C d) (h₁ : b.start = u) (h₂ : b.stop = v)
    (h₃ : b.budget = n) (s : ℕ) :
    (interval f d s b).family.can (collected X C f y d t s) :=
  h.can b h₁ h₂ h₃.ge (fun hs => h₃.trans_le (hn.cap hd hs h.price)) s

theorem expand_can (hd : d ≤ C.D) (hn : Near X C y (d+1) t u v)
    (hs : Short X C y (d+1) t) {a : ℕ → ℕ}
    (child : ∀ i, Certificate X C f y d (t+i*C.span d) (boundary X C y d t i)
      (boundary X C y d t (i+1)) (a i))
    (b : Block X C (d+1)) (h₁ : b.start = u) (h₂ : b.stop = v)
    (h₃ : gross X C d u v (boundary X C y d t) a ≤ C.P.q*b.budget)
    (hc : b.budget ≤ C.cap) (s : ℕ) :
    (interval f (d+1) s b).family.can (collected X C f y (d+1) t s) := by
  subst u v
  let z := boundary X C y d t
  let m : Menu b :=
    ⟨z,a,_,_,fun _ hi => hn.admissible_label hs hi,fun i _ => (child i).fits,
      C.up_ge d (X.dist b.start (z 0)),C.up_ge d (X.dist (z C.P.q) b.stop),h₃⟩
  apply Family.down _ (m.expand (s:=s) (f:=f) hc (childReports X C f y d t s) ?_)
    collected_split
  intro i hi h
  simp only [childReports] at h ⊢
  change (if pairCharge X C y d t i ≤ s then _ else (∅ : Finset G)).Nonempty at h
  split at h
  · rename_i he
    rw [ite_eq_left he]
    have hm : m.charge i = pairCharge X C y d t i := rfl
    rw [hm]
    refine ⟨he,fun t' ht => ?_⟩
    apply Family.down _ ((child i).at_price hd (child_near X C y d t i)
      (m.piece i hi) rfl rfl rfl t')
    exact collected_mono (by omega)
  · simp at h

theorem certify (f : V → Finset G) (hd : d ≤ C.D) (hn : Near X C y d t u v) :
    ∃ n, Certificate X C f y d t u v n := by
  induction d generalizing t u v with
  | zero =>
    refine ⟨_,C.up_ge 0 _,direct_cost ..,?_⟩
    intro b h₁ _ _ _ s
    rw [interval,Problem.leaf_iff,h₁,hn.exactLeaf rfl]
    exact collected_leaf
  | succ d ih =>
    by_cases hs : Short X C y (d+1) t
    · have hd' : d ≤ C.D := by omega
      choose a child using fun i => ih hd' (child_near X C y d t i)
      let m := gross X C d u v (boundary X C y d t) a
      let n := C.up (d+1) (m*C.unit d)
      have hfit : X.dist u v ≤ (m:ℝ)*C.unit d :=
        gross_fits (fun i _ => (child i).fits)
      have hup : (m:ℝ)*C.unit d ≤ (n:ℝ)*C.unit (d+1) := C.up_ge ..
      refine ⟨n,hfit.trans hup,?_,?_⟩
      · exact (C.up_le (d+1) ((X.nonneg u v).trans hfit)).trans
          (gross_bound (fun i => (child i).price))
      · intro b h₁ h₂ hb hc
        apply expand_can hd' hn hs child b h₁ h₂ _ (hc hs)
        exact (C.finer hup).trans (Nat.mul_le_mul_left _ hb)
    · refine ⟨_,C.up_ge (d+1) _,direct_cost ..,?_⟩
      intro b _ _ _ _ s
      rw [empty_long hs]
      exact Problem.empty _

theorem realizes_good (f : V → Finset G) (H : Circuit X C r y) (t : ℕ) :
    (problem X C f r).family.can (collected X C f y C.D t C.P.S) := by
  obtain ⟨n,h⟩ := certify f le_rfl (root_near H t)
  exact h.can (rootBlock X C r) rfl rfl ((root_near H t).cap le_rfl (root_short H t) h.price)
    (fun _ => le_rfl) _

end GroupSteiner.Tour

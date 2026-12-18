import DirectedSteiner.Rounding.Blocks
import DirectedSteiner.Rounding.Words

/-! A fixed prefix depends only on its block. An original arc occurs in at most twice the branching factor many distinct prefixes of a layer. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

variable {V : Type}

namespace Shape

variable (S : Shape) (t : Canopy V)

def history (p : ℕ) : ℕ → List V
  | 0 => []
  | i+1 => t.name 0 (S.block (i+1) p) :: history p i

def step (p i : ℕ) : Arcs V := t.steps 0 (S.block (i+1) p) (S.block i p)

theorem length (p i : ℕ) : (S.history t p i).length = i := by
  induction i <;> simp [history, *]

theorem head (hw : t.size ≤ S.width 0) (p i : ℕ) :
    atEnd t.root (S.history t p i) = t.name 0 (S.block i p) := by
  cases i with
  | zero =>
    have h : ¬(S.block 0 p).Inside (t.span 0) := by
      simp [block,Interval.Inside,Canopy.span]; omega
    exact (Canopy.outside h).symm
  | succ => rfl

theorem path (ht : t.proper) (hw : t.size ≤ S.width 0) {p i : ℕ}
    (hp : p < t.size) (hi : i < S.levels) :
    Reach (fromEnd t.root (S.history t p (i+1))) (S.step t p i)
      (atEnd t.root (S.history t p (i+1))) := by
  change Reach (atEnd t.root (S.history t p i)) _ _
  rw [S.head t hw,S.head t hw]
  exact Canopy.descends ht (S.nonempty _ _) (S.under hi (hp.trans_le hw))

theorem same {p q i : ℕ} (hi : i ≤ S.levels) (he : p / S.width i = q / S.width i) :
    S.history t p i = S.history t q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hb : S.block (i+1) p = S.block (i+1) q := by simp [block,Interval.tile,he]
    have hp : p / S.width i = q / S.width i := by
      rw [S.split i hi,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,he]
    rw [history,history,hb,ih (by omega) hp]

theorem congestion {A : Arcs V} (ha : t.Thin A) (hw : t.size ≤ S.width 0)
    {i : ℕ} (hi : i < S.levels) (e : V × V) :
    ∃ P : Finset (List V), P.card ≤ 2*S.arity i ∧
      ∀ p < t.size, e ∈ S.step t p i → S.history t p (i+1) ∈ P := by
  have hl : t.load e ≤ 1 := (ha e).trans (by split <;> omega)
  obtain ⟨W,hc⟩ := Canopy.single_span hl 0
  refine ⟨(S.children i W).image (fun a => S.history t (a*S.width (i+1)) (i+1)),
    card_image_le.trans (S.few i W),fun p hp he => ?_⟩
  refine mem_image.mpr ⟨_,S.within hi (hp.trans_le hw) (hc _ _ he),?_⟩
  exact S.same t hi (Nat.mul_div_cancel _ (S.wide _))

end Shape

structure Paths (G : Net V) (A : Arcs V) (S : Shape) where
  node : ℕ → V → List V
  arc : ℕ → V → Arcs V
  length : ∀ i v, (node i v).length = i
  start : ∀ v, node 0 v = []
  prev : ∀ i v, (node (i+1) v).tail = node i v
  finish : ∀ v ∈ G.terminals, atEnd G.root (node S.levels v) = v
  legal : ∀ i v, arc i v ⊆ A
  connects : ∀ i, i < S.levels → ∀ v ∈ G.terminals,
    Reach (fromEnd G.root (node (i+1) v)) (arc i v) (atEnd G.root (node (i+1) v))
  limit : ∀ i, i < S.levels → ∀ e, ∃ P : Finset (List V), P.card ≤ 2*S.arity i ∧
    ∀ v ∈ G.terminals, e ∈ arc i v → node (i+1) v ∈ P

theorem shallow [Fintype V] {G : Net V} {A : Arcs V} (hf : G.Feasible A)
    (ht : G.terminals.Nonempty) (S : Shape) (hh : G.terminals.card ≤ S.width 0) :
    Nonempty (Paths G A S) := by
  obtain ⟨t,hp,hr,hs,ha,_⟩ := Canopy.compress hf ht
  have hw : t.size ≤ S.width 0 := by rw [← Canopy.labels hp,hs]; exact hh
  have hex : ∀ v, ∃ p, v ∈ G.terminals → p < t.size ∧ t.name 0 (Interval.single p) = v := by
    intro v
    by_cases h : v ∈ G.terminals
    · obtain ⟨i,_,hi,he⟩ := Canopy.at_site hp 0 v (hs.symm ▸ h)
      exact ⟨i,fun _ => ⟨by simpa using hi,he⟩⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose p h using hex
  refine ⟨⟨fun i v => S.history t (p v) i,fun i v => S.step t (p v) i,
    fun i v => S.length t _ _,fun _ => rfl,fun _ _ => rfl,?_,?_,?_,?_⟩⟩
  · intro v hv
    rw [← hr,S.head t hw,S.last]
    exact (h v hv).2
  · intro i v e he
    by_contra hn
    have hl := ha e
    rw [ite_eq_right hn] at hl
    exact (Canopy.loaded he).not_ge hl
  · intro i hi v hv
    rw [← hr]
    exact S.path t hp hw (h v hv).1 hi
  · intro i hi e
    obtain ⟨P,hP,hc⟩ := S.congestion t ha hw hi e
    exact ⟨P,hP,fun v hv he => hc (p v) (h v hv).1 he⟩

end DirectedSteiner.Rounding

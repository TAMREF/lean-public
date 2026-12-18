import ATSP.Cuts
import ATSP.Walk

open scoped BigOperators

namespace ATSP.Network

variable {V A : Type*} [Fintype A] (G : Network V A)

noncomputable section
open Classical

/-- Positive-capacity arcs with both endpoints in a part. -/
def internalSupport (x : A → ℝ) (S : Set V) : A → ℕ :=
  fun a => if 0 < x a ∧ G.tail a ∈ S ∧ G.head a ∈ S then 1 else 0

omit [Fintype A] in
theorem internalSupport_pos {x : A → ℝ} {S : Set V} {a : A} :
    0 < G.internalSupport x S a ↔ 0 < x a ∧ G.tail a ∈ S ∧ G.head a ∈ S := by
  unfold internalSupport
  split <;> simp_all

theorem incoming_le_of_no_internal_entry {x : A → ℝ} (hx : ∀ a, 0 ≤ x a)
    {T S : Set V} (hsub : T ⊆ S)
    (hzero : ∀ a, G.tail a ∈ S → G.enters T a → x a = 0) :
    G.incoming x T ≤ G.incoming x S := by
  unfold incoming
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases he : G.enters T a
  · by_cases hs : G.tail a ∈ S
    · simp [he, hzero a hs he]
    · have heS : G.enters S a := ⟨hs, hsub he.2⟩
      simp [he, heS]
  · by_cases hh : G.enters S a <;> simp [he, hh, hx a]

/-- Vertices of a shore that can reach a fixed vertex without leaving
the shore. No positive internal arc can enter this ancestor set. -/
def ancestors (x : A → ℝ) (S : Set V) (v : V) : Set V :=
  {u ∈ S | G.directedReach (G.internalSupport x S) u v}

theorem ancestors_incoming_le {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) (S : Set V) (v : V) :
    G.incoming x (G.ancestors x S v) ≤ G.incoming x S := by
  apply G.incoming_le_of_no_internal_entry hx (fun _ h => h.1)
  intro a htail ⟨hnot, hhead⟩
  by_contra hne
  have ha : 0 < x a := lt_of_le_of_ne (hx a) (Ne.symm hne)
  have hstep : G.directedReach (G.internalSupport x S) (G.tail a) (G.head a) :=
    Relation.ReflTransGen.single ⟨a, (G.internalSupport_pos).2 ⟨ha, htail, hhead.1⟩, rfl, rfl⟩
  exact hnot ⟨htail, hstep.trans hhead.2⟩

/-- Every minimal incoming-cut atom is strongly connected in its own
positive support. Ancestors of any chosen target would otherwise form
a smaller shore with no larger incoming capacity. -/
theorem minimum_shore_strong {x : A → ℝ} (hx : ∀ a, 0 ≤ x a)
    {S W : Set V} {value : ℝ} (hsub : S ⊆ W)
    (hmin : ∀ T : Set V, T.Nonempty → T ⊆ W → value ≤ G.incoming x T)
    (htight : G.incoming x S = value)
    (hminimal : ∀ T : Set V, T.Nonempty → T ⊆ S → G.incoming x T = value → T = S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.directedReach (G.internalSupport x S) u v := by
  let T := G.ancestors x S v
  have hT : T ⊆ S := fun _ h => h.1
  have hne : T.Nonempty := ⟨v, hv, .refl⟩
  have hle := (G.ancestors_incoming_le hx S v).trans htight.le
  have heq := hminimal T hne hT (le_antisymm hle (hmin T hne (hT.trans hsub)))
  have humem : u ∈ T := heq.symm ▸ hu
  exact humem.2

/-- A subset with no positive outgoing arc to the rest of a shore has no
larger outgoing capacity. -/
theorem outgoing_le_of_no_internal_exit {x : A → ℝ} (hx : ∀ a, 0 ≤ x a)
    {T S : Set V} (hsub : T ⊆ S)
    (hzero : ∀ a, G.tail a ∈ T → G.head a ∈ S → G.head a ∉ T → x a = 0) :
    G.incoming x Tᶜ ≤ G.incoming x Sᶜ := by
  unfold incoming
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ht : G.tail a ∈ T <;> by_cases hs : G.head a ∈ T <;>
    by_cases hb : G.tail a ∈ S <;> by_cases hc : G.head a ∈ S
  all_goals
    first
    | exact False.elim (hb (hsub ht))
    | exact False.elim (hc (hsub hs))
    | simp [enters, ht, hs, hb, hc, hx a] <;> exact (hzero a ht hc hs).le

/-- Strong connectivity of the inner shore of a minimal capped-flow cut
pair. The two reachability shores keep the target, and the detour flow
is balanced so the outgoing-cut comparison also bounds incoming cost. -/
theorem minimum_connector_inner_strong [Fintype V] {p k : A → ℝ}
    (hk : ∀ a, 0 ≤ k a) (hbal : G.Balanced k)
    {S T W : Set V} {hub : V} {value : ℝ}
    (hS : hub ∈ S) (hST : S ⊆ T) (hT : T ⊆ W)
    (hmin : ∀ inner outer : Set V, hub ∈ inner → inner ⊆ outer → outer ⊆ W →
      value ≤ G.connectorCut p k inner outer)
    (htight : G.connectorCut p k S T = value)
    (hminimal : ∀ inner : Set V, hub ∈ inner → inner ⊆ S →
      G.connectorCut p k inner T = value → inner = S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.directedReach (G.internalSupport k S) u v := by
  have minimal (D : Set V) (hh : hub ∈ D) (hD : D ⊆ S)
      (hle : G.incoming k D ≤ G.incoming k S) : D = S := by
    have hval := hmin D T hh (hD.trans hST) hT
    apply hminimal D hh hD
    unfold connectorCut at hval htight ⊢
    linarith
  let D := G.ancestors k S hub
  have hD : D = S := minimal D ⟨hS, .refl⟩ (fun _ h => h.1) (G.ancestors_incoming_le hk S hub)
  have hin : u ∈ D := hD.symm ▸ hu
  let E := {z ∈ S | G.directedReach (G.internalSupport k S) hub z}
  have hE : E ⊆ S := fun _ h => h.1
  have hle : G.incoming k E ≤ G.incoming k S := by
    rw [G.cut_balance hbal E, G.cut_balance hbal S]
    apply G.outgoing_le_of_no_internal_exit hk hE
    intro a ha hb hn
    by_contra hne
    have hp : 0 < k a := lt_of_le_of_ne (hk a) (Ne.symm hne)
    have hs : G.directedReach (G.internalSupport k S) (G.tail a) (G.head a) :=
      Relation.ReflTransGen.single ⟨a, G.internalSupport_pos.2 ⟨hp, ha.1, hb⟩, rfl, rfl⟩
    exact hn ⟨hb, ha.2.trans hs⟩
  have heq : E = S := minimal E ⟨hS, .refl⟩ hE hle
  have hout : v ∈ E := heq.symm ▸ hv
  exact hin.2.trans hout.2

end
end ATSP.Network

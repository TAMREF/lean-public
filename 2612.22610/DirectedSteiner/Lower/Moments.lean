import DirectedSteiner.Counting.Graph

/-! Section 18. Lifted arc and single-terminal flow moments. The two
finite sets index the selected-arc factors and flow factors in a Boolean
monomial. Inserting a repeated factor leaves that monomial unchanged. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower

variable {X T : Type} [Fintype X]
abbrev Arcs (X : Type) := Finset (X × X)

def incoming (G : Layered X T) (v : X) := G.arcs.filter fun e => e.2 = v
def outgoing (G : Layered X T) (v : X) := G.arcs.filter fun e => e.1 = v

structure Lifted (G : Layered X T) (t : T) (μ : Arcs X → Arcs X → ℝ) : Prop where
  unit : μ ∅ ∅ = 1
  pos : ∀ A B : Arcs X, A.card + B.card ≤ G.height + 1 → 0 ≤ μ A B
  relax : ∀ A B : Arcs X, A.card + B.card ≤ G.height → ∀ e ∈ G.arcs,
    μ A (insert e B) ≤ μ (insert e A) B
  cap : ∀ A B : Arcs X, A.card + B.card ≤ G.height → ∀ e ∈ G.arcs,
    μ (insert e A) B ≤ μ A B
  indegree : ∀ A B : Arcs X, A.card + B.card ≤ G.height → ∀ v, v ≠ G.root →
    (∑ e ∈ incoming G v, μ (insert e A) B) ≤ μ A B
  source : (∑ e ∈ outgoing G G.root, μ ∅ {e}) = 1
  conserve : ∀ B : Arcs X, B.card ≤ G.height → ∀ v, v ≠ G.root → v ≠ G.term t →
    (∑ e ∈ outgoing G v, μ ∅ (insert e B)) = ∑ e ∈ incoming G v, μ ∅ (insert e B)

def backwards (G : Layered X T) (μ : Arcs X → Arcs X → ℝ) : ℕ → X → Arcs X → ℝ
  | 0, v, A => if v = G.root then μ A ∅ else 0
  | k+1, v, A => ∑ e ∈ incoming G v, backwards G μ k e.1 (insert e A)

def forwards (G : Layered X T) (t : T) (μ : Arcs X → Arcs X → ℝ) :
    ℕ → X → Arcs X → ℝ
  | 0, v, B => if v = G.term t then μ ∅ B else 0
  | k+1, v, B => ∑ e ∈ outgoing G v, forwards G t μ k e.2 (insert e B)

namespace Lifted
variable {G : Layered X T} {t : T} {μ : Arcs X → Arcs X → ℝ} (H : Lifted G t μ)

include H
private theorem transfer {A B : Arcs X} (hb : B ⊆ G.arcs)
    (hk : A.card + B.card ≤ G.height) : μ A B ≤ μ (A ∪ B) ∅ := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp
  | @insert e B he ih =>
    obtain ⟨hg,hs⟩ := insert_subset_iff.mp hb
    rw [card_insert_of_notMem he] at hk
    apply (H.relax A B (by omega) e hg).trans
    rw [union_insert,← insert_union]
    exact ih hs (by have := card_insert_le e A; omega)

private theorem suffix {k : ℕ} {v : X} {A : Arcs X}
    (hr : G.rank v = k) (hk : k + A.card ≤ G.height) :
    backwards G μ k v A ≤ μ A ∅ := by
  induction k generalizing v A with
  | zero =>
    rw [backwards]
    split
    · exact le_rfl
    · exact H.pos A ∅ (by rw [card_empty]; omega)
  | succ k ih =>
    have hv : v ≠ G.root := by
      intro he
      rw [he,G.start] at hr
      omega
    rw [backwards]
    apply le_trans _ (H.indegree A ∅ (by rw [card_empty]; omega) v hv)
    apply sum_le_sum
    rintro ⟨u,w⟩ he
    obtain ⟨hg,rfl⟩ := mem_filter.mp he
    have hup : G.rank w = G.rank u + 1 := G.up (G.mem_arcs.mp hg)
    exact ih (Nat.succ.inj (hup.symm.trans hr)) (by have := card_insert_le (u,w) A; omega)

private theorem outgoing_mass {v : X} {B : Arcs X} (hs : B.card ≤ G.rank v)
    (hi : ∃ e ∈ incoming G v, e ∈ B) (ht : v ≠ G.term t) :
    (∑ e ∈ outgoing G v, μ ∅ (insert e B)) = μ ∅ B := by
  obtain ⟨e,he,hm⟩ := hi
  have hv : v ≠ G.root := by
    have hd : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp (mem_filter.mp he).1)
    intro hr
    have h : e.2 = v := (mem_filter.mp he).2
    rw [h,hr,G.start] at hd
    omega
  have hk := hs.trans (G.last v)
  have hk' : (∅ : Arcs X).card + B.card ≤ G.height := by simpa using hk
  rw [H.conserve B hk v hv ht]
  apply le_antisymm
  · apply le_trans _ (H.indegree ∅ B hk' v hv)
    exact sum_le_sum fun a ha => H.relax ∅ B hk' a (mem_filter.mp ha).1
  · have pos (a : X × X) (_ : a ∈ incoming G v) : 0 ≤ μ ∅ (insert a B) :=
      H.pos ∅ _ (by rw [card_empty]; have := card_insert_le a B; omega)
    have h := single_le_sum pos he
    rwa [insert_eq_of_mem hm] at h

theorem domination {A : Arcs X} (ha : A ⊆ G.arcs) (hk : A.card ≤ G.height) :
    0 ≤ μ ∅ A ∧ μ ∅ A ≤ μ A ∅ := by
  refine ⟨H.pos ∅ A (by rw [card_empty]; omega),?_⟩
  simpa only [empty_union] using H.transfer (A:=∅) ha (by simpa using hk)

theorem congestion {e : X × X} (he : e ∈ G.arcs) :
    backwards G μ (G.rank e.1) e.1 {e} ≤ μ {e} ∅ := by
  apply H.suffix rfl
  rw [card_singleton,← G.up (G.mem_arcs.mp he)]
  exact G.last _

theorem descendant {v : X} {B : Arcs X} (hs : B.card ≤ G.rank v)
    (hi : ∃ e ∈ incoming G v, e ∈ B) :
    forwards G t μ (G.height - G.rank v) v B = μ ∅ B := by
  generalize hk : G.height - G.rank v = k
  induction k generalizing v B with
  | zero =>
    rw [forwards]
    split
    · rfl
    · rename_i ht
      have hempty : outgoing G v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have hup : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp (mem_filter.mp he).1)
        have h : e.1 = v := (mem_filter.mp he).2
        rw [h] at hup
        have := G.last e.2
        omega
      simpa only [hempty,sum_empty] using H.outgoing_mass hs hi ht
  | succ k ih =>
    have ht : v ≠ G.term t := by
      intro he
      rw [he,G.finish] at hk
      omega
    rw [forwards]
    apply Eq.trans _ (H.outgoing_mass hs hi ht)
    apply sum_congr rfl
    intro e he
    obtain ⟨hg,hu⟩ := mem_filter.mp he
    have hup : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp hg)
    rw [hu] at hup
    apply ih
    · have := card_insert_le e B
      omega
    · exact ⟨e,mem_filter.mpr ⟨hg,rfl⟩,mem_insert_self _ _⟩
    · omega

theorem delivered (hh : 0 < G.height) :
    forwards G t μ G.height G.root ∅ = 1 := by
  rw [← Nat.sub_add_cancel hh,forwards,← H.source]
  apply sum_congr rfl
  intro e he
  obtain ⟨hg,hu⟩ := mem_filter.mp he
  have hup : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp hg)
  rw [hu,G.start] at hup
  have h := H.descendant (v:=e.2) (B:={e}) (by rw [hup,card_singleton])
    ⟨e,mem_filter.mpr ⟨hg,rfl⟩,mem_singleton_self e⟩
  simpa only [hup,zero_add,insert_empty_eq] using h

end Lifted
end DirectedSteiner.Lower

import DirectedSteiner.Counting.Chains

/-! Reachability through the port paths and private chains. Projecting a
partial solution keeps only complete chains. A reachable internal vertex
certifies every preceding arc of its chain. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Ports

variable {X T : Type} [Fintype X]

variable (G : Layered X T) {A : Finset (X × X)} {D : Finset (Wire G)}

theorem travel {x : X} {i : Fin (2*n X+2)}
    (hr : Reach (graph G).root (expand G A) (stop G x i)) (j : Fin (2*n X+2)) (h : i ≤ j) :
    Reach (graph G).root (expand G A) (stop G x j) := by
  rcases j with ⟨j,hj⟩
  change i.val ≤ j at h
  induction j with
  | zero =>
    have he : (⟨0,hj⟩ : Fin (2*n X+2)) = i := Fin.ext (show 0 = i.val by omega)
    rw [he]
    exact hr
  | succ j ih =>
    by_cases he : i.val = j+1
    · rw [← show i = ⟨j+1,hj⟩ from Fin.ext he]
      exact hr
    let a : Fin (2*n X+1) := ⟨j,by omega⟩
    have hh : line G x a ∈ expand G A :=
      mem_union_left _ (mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)
    exact .step (ih (by omega) (show i.val ≤ j by omega)) hh

theorem cross {e : X × X} (he : e ∈ A)
    (hr : Reach (graph G).root (expand G A) (enter G e)) :
    Reach (graph G).root (expand G A) (leave G e) := by
  have path (j : ℕ) (hj : j ≤ len G e + 1) :
      Reach (graph G).root (expand G A) (point G e j) := by
    induction j with
    | zero => exact hr
    | succ j ih =>
      apply Reach.step (ih (by omega))
      exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_image.mpr
        ⟨j,mem_range.mpr (by omega),rfl⟩⟩)
  rw [← point_end]
  exact path _ le_rfl

theorem lift {x : X} (hr : Reach G.root A x) (j : Fin (2*n X+2)) (hj : n X ≤ j.val) :
    Reach (graph G).root (expand G A) (stop G x j) := by
  induction hr generalizing j with
  | root => exact travel G (i:=0) .root j (Fin.zero_le _)
  | @step x y _ he ih =>
    have h : Reach (graph G).root (expand G A) (enter G (x,y)) :=
      ih _ (by dsimp; omega)
    apply travel G (cross G he h)
    change idOf x ≤ j.val
    exact (id_lt x).le.trans hj

theorem expand_spans (h : G.Spans A) : (graph G).Spans (expand G A) :=
  fun t => lift G (h t) (Fin.last _) (by simp; omega)

def Seen (D : Finset (Wire G)) : Vertex G → Prop
  | .inl r => Reach G.root (project G D) r.1
  | .inr ⟨e,i⟩ => Reach G.root (project G D) e.1 ∧ ∀ j ≤ i.val, unit G e j ∈ D

theorem seen_before {e : X × X} {j : ℕ} (hj : j ≤ len G e)
    (h : Seen G D (point G e j)) :
    Reach G.root (project G D) e.1 ∧ ∀ i < j, unit G e i ∈ D := by
  cases j with
  | zero => exact ⟨h,fun _ hi => by omega⟩
  | succ j =>
    rw [point,dite_eq_left (show j < len G e by omega)] at h
    exact ⟨h.1,fun i hi => h.2 i (Nat.le_of_lt_succ hi)⟩

theorem seen_after {e : X × X} {j : ℕ} (he : G.link e.1 e.2) (hj : j ≤ len G e)
    (h : Seen G D (point G e j)) (ha : unit G e j ∈ D) :
    Seen G D (point G e (j+1)) := by
  obtain ⟨hr,hp⟩ := seen_before G hj h
  have all (i : ℕ) (hi : i ≤ j) : unit G e i ∈ D := by
    rcases hi.eq_or_lt with rfl|hi
    · exact ha
    · exact hp i hi
  rw [point]
  split
  · exact ⟨hr,all⟩
  · have sub : chain G e ⊆ D := by
      intro a h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_range] at hi
      exact all i (by omega)
    exact Reach.step hr (mem_filter.mpr ⟨G.mem_arcs.mpr he,sub⟩)

theorem trace (ok : (graph G).Valid D) {x : Vertex G} (hr : Reach (graph G).root D x) :
    Seen G D x := by
  induction hr with
  | root => exact Reach.root
  | @step x y _ he ih =>
    have link : Connect G x y := ok he
    rcases link with ⟨v,i,h⟩|⟨e,j,hl,hj,h⟩ <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    · exact ih
    · exact seen_after G hl hj ih he

theorem project_reaches (ok : (graph G).Valid D) {t : T}
    (hr : Reach (graph G).root D ((graph G).term t)) :
    Reach G.root (project G D) (G.term t) := trace G ok hr

theorem project_fraction [Fintype T] (ok : (graph G).Valid D) :
    (graph G).fraction D ≤ G.fraction (project G D) := by
  have hs : (graph G).reached D ⊆ G.reached (project G D) :=
    fun _ h => G.mem_reached.mpr (project_reaches G ok ((graph G).mem_reached.mp h))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

end DirectedSteiner.Ports

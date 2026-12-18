import GroupSteiner.Main
import DirectedSteiner.Rounding.Prune

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Groups
open Rounding GroupSteiner

variable {V E K : Type} [Fintype V] [Fintype E] [Fintype K] [DecidableEq K]
  (I : Instance V E K)

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

def parallel (u v : V) := (univ : Finset E).filter fun e => I.integral.Joins e u v

def cheapest (u v : V) (h : (parallel I u v).Nonempty) :=
  (exists_min_image (parallel I u v) I.cost h).choose

def link : (V ⊕ K) × (V ⊕ K) → Prop
  | (.inl u, .inl v) => (parallel I u v).Nonempty
  | (.inl u, .inr g) => g ∈ I.groups u
  | _ => False

def digraph : Net (V ⊕ K) :=
  ⟨.inl I.root, (univ : Finset K).image Sum.inr, univ.filter (link I)⟩

def edgeLabel : (V ⊕ K) × (V ⊕ K) → Option E
  | (.inl u, .inl v) =>
    if h : (parallel I u v).Nonempty then some (cheapest I u v h) else none
  | _ => none

def prices : Cost (V ⊕ K) where
  val a := (edgeLabel I a).elim 0 fun e => (I.cost e : ℝ)
  pos a := by
    cases edgeLabel I a with
    | none => exact le_rfl
    | some e => change (0 : ℝ) ≤ (I.cost e : ℝ); exact_mod_cast I.nonneg e

def forget (A : Arcs (V ⊕ K)) : Finset E := A.biUnion fun a => (edgeLabel I a).toFinset

def rooted (r : V) : Instance V E K := { I with root := r }

def unrooted (S : Finset E) := ∃ r, (rooted I r).feasible S

def tryGroup (g : K) : Option (Finset E) :=
  let candidates := (univ.filter (fun v => g ∈ I.groups v)).biUnion
    fun r => (rooted I r).solve.toFinset
  if h : candidates.Nonempty then some (exists_min_image candidates I.value h).choose else none


end DirectedSteiner.Groups

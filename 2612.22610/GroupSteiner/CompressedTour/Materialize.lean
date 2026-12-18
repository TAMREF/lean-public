import GroupSteiner.CompressedTour.ReadLinks
import GroupSteiner.CompressedTour

/-! The readout of search gives an actual list of links. Take the union
of their stored edge sets and the zero-price edges. No optimization over
the feasible set of tours is used for reconstruction. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner
open Search Tour

variable {V E G : Type} [Fintype V] [Fintype E] [Fintype G] [DecidableEq G] {B : ℝ}

namespace Tour

def readMetric (X : Space V) (C : Layout) (f : V → Finset G) (r : V)
    (hB : 0 < B) (active : Finset G) :=
  ((readProblem (X.scaled (factor C B) (factor_pos C hB)) C f r).read active).val

theorem readMetric_ok (X : Space V) (C : Layout) (f : V → Finset G) (r : V)
    (hB : 0 < B) (active : Finset G) :
    ∃ z : Route V r r, z.links = readMetric X C f r hB active ∧ z.cost X ≤ 1024*B ∧
      z.count ≤ 2*C.M ∧ (search (represent X C f r hB) active).report ⊆ z.report f := by
  let c := factor C B
  have hc := factor_pos C hB
  let Y := X.scaled c hc
  obtain ⟨z,he,hz,hm,hf⟩ := ((readProblem Y C f r).read active).property
  refine ⟨z,he,?_,hm.trans (C.links_lt C.D).le,hf⟩
  apply le_of_mul_le_mul_left _ hc
  refine ((z.scaled_cost X c hc).symm.trans_le hz).trans_eq ?_
  change (C.cap:ℝ) * C.unit C.D = factor C B * (1024*B)
  rw [C.cap_eq]
  change 32*(C.M:ℝ) = _
  unfold factor
  field_simp
  ring

end Tour

namespace Network
variable (N : Network V E G)

def lookup (l : List (N.Vertex × N.Vertex)) :=
  l.toFinset.biUnion (fun p => N.linkEdges p.1 p.2 ∪ N.free)

omit [Fintype G] [DecidableEq G] in
theorem lookup_links {u v : N.Vertex} (z : Route N.Vertex u v) :
    N.lookup z.links = N.expand z := by
  induction z with
  | link => simp [lookup,Route.links,expand]
  | join p q ih ik =>
    rw [Route.links,expand,← ih,← ik]
    simp only [lookup,List.toFinset_append,union_biUnion]

def links (hB : 0 < B) (active : Finset G) :=
  readMetric N.metric N.layout N.serve N.origin hB active

def output (hB : 0 < B) (active : Finset G) := N.lookup (N.links hB active)

theorem output_spec (hB : 0 < B) (active : Finset G) :
    (N.links hB active).length ≤ 2*N.layout.M ∧
    (N.bill (N.output hB active):ℝ) ≤ 1024*B ∧
    N.Covers (N.output hB active) (search (N.recursive hB) active).report := by
  obtain ⟨z,he,hc,hm,hs⟩ := readMetric_ok N.metric N.layout N.serve N.origin hB active
  have he' : z.links = N.links hB active := he
  have hp : N.output hB active = N.expand z := by rw [output,← he',N.lookup_links]
  rw [hp,← he',z.links_length]
  obtain ⟨hf,hb,_,hg⟩ := N.expand_spec z
  refine ⟨hm,hb.trans hc,?_⟩
  intro i hi
  obtain ⟨w,hw,he⟩ := hg i (hs hi)
  exact ⟨w,(show N.Reach (N.expand z) N.root N.origin.val from
    ⟨0,N.origin_path.mono hf⟩).trans hw,he⟩

end Network
end GroupSteiner

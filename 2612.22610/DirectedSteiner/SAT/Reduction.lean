import DirectedSteiner.SAT.Design
import DirectedSteiner.Partial

/-! The SAT-to-DST reduction, with recovery from partial subgraphs and
an explicit verifier on the retained histories. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT


set_option synthInstance.maxSize 1024
namespace Design

variable {s U h : ℕ} (B : Design s U)

abbrev Z := Input B.T (degree s) U (bits s)
abbrev W := Output B.T (degree s) U (bits s)
abbrev C := Test B.K (vars s) U
abbrev A (h : ℕ) := Responses h B.K (degree s) U
abbrev Sinks (h : ℕ) := Terminal h B.W B.C

variable (F : Formula s) (h : ℕ) [NeZero h]

def family : Family (F.Choice (h:=h)) B.K (vars s) (degree s) where
  localPoly := (book F).localPoly B.K
  bound := (book F).local_degree B.K

def reduction : Protocol (F.Choice (h:=h)) B.Z B.W B.C (B.A h) :=
  (B.family F h).game B.N B.E B.m

abbrev Vertices := Protocol.Node (F.Choice (h:=h)) B.Z B.W B.C
abbrev Nodes₁ := (B.reduction F h).UnitNode
abbrev Edges := (B.reduction F h).UnitEdge

theorem laws (hs : 0 < s) :
    (B.reduction F h).Laws (honestRate (degree s) (order s) U)
      (falseRate (degree s) (order s) U) := by
  rw [← B.field]
  exact (B.family F h).laws B.N B.E B.m (NeZero.pos h) (by have := bits_lower hs; omega)

theorem identity (v : F.Plan h) : (B.reduction F h).witness v ↔ F.consistent v :=
  (book F).identity B.K v

theorem complete (hs : 0 < s) (hf : F.Sat) :
    ∃ X, (B.reduction F h).unitGraph.Tree X ∧ (B.reduction F h).unitGraph.Spans X ∧
      X.card ≤ (B.reduction F h).budget := by
  obtain ⟨v,hv⟩ := (F.sat_iff h).mp hf
  exact Protocol.unit_complete (B.laws F h hs) ((B.identity F h v).mpr hv)

def extract (X : Finset (B.Edges F h)) : Finset (Formula.Assignment s) :=
  let P := B.reduction F h
  (P.inspect (P.denormalize X)).image F.recover

theorem correct (X : Finset (B.Edges F h)) {a} (ha : a ∈ B.extract F h X) : F.Satisfies a := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact F.verified ((B.identity F h v).mp (Protocol.verified hv).1)

def price (X : Finset (B.Edges F h)) :=
  let P := B.reduction F h
  P.unitGraph.fraction X * P.budget / ((h+1:ℝ) * loss (degree s) (order s) U)

theorem recover (hs : 0 < s) {X : Finset (B.Edges F h)}
    (ok : (B.reduction F h).unitGraph.Valid X) (hc : (X.card:ℝ) < B.price F h X) :
    (B.extract F h X).Nonempty := by
  have H := B.laws F h hs
  apply Finset.Nonempty.image
  apply Protocol.partial_recovery H ok
  have ht := threshold (h:=h) (K:=B.K) (U:=U) (vars_pos s) (degree_pos s) H.pos
  rw [B.field] at ht
  rw [ht]
  exact hc

theorem sound (hs : 0 < s) (hf : ¬ F.Sat) {X : Finset (B.Edges F h)}
    (ok : (B.reduction F h).unitGraph.Valid X) : B.price F h X ≤ X.card := by
  by_contra! hx
  obtain ⟨a,ha⟩ := B.recover F h hs ok hx
  exact hf ⟨a,B.correct F h X ha⟩

end Design
end DirectedSteiner.SAT

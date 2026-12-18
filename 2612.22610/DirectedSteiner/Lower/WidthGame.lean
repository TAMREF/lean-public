import DirectedSteiner.Lower.RealTriangles

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

variable {I B : Type} {R : B → Bits I → Prop} {w : ℕ}

inductive Wins (R : B → Bits I → Prop) (w : ℕ) : Cylinder I → Prop
  | leaf {P : Cylinder I} (size : P.fixed.card ≤ w) (b : B) (ok : ∀ x, P.mem x → R b x) : Wins R w P
  | fork {P A D : Cylinder I} (size : P.fixed.card ≤ w)
      (cover : ∀ x, P.mem x → A.mem x ∨ D.mem x)
      (left : Wins R w A) (right : Wins R w D) : Wins R w P

theorem wins_dag {P : Cylinder I} (h : Wins R w P) :
    ∃ (W : Type) (_ : Fintype W) (C : W → Cylinder I) (root : W) (rank : W → ℕ),
      C root = P ∧ (∀ u, (C u).fixed.card ≤ w) ∧
      ∀ u, (∃ b, ∀ x, (C u).mem x → R b x) ∨
        ∃ a b, rank a < rank u ∧ rank b < rank u ∧
          ∀ x, (C u).mem x → (C a).mem x ∨ (C b).mem x := by
  induction h with
  | @leaf P size b ok =>
    exact ⟨Unit,inferInstance,fun _ => P,(),fun _ => 0,rfl,fun _ => size,
      fun _ => Or.inl ⟨b,ok⟩⟩
  | @fork P A D size cover _ _ ihA ihD =>
    obtain ⟨U,fu,C,a,r,ha,hu,stepU⟩ := ihA
    obtain ⟨V,fv,F,b,s,hb,hv,stepV⟩ := ihD
    let nodes := Unit ⊕ U ⊕ V
    let label : nodes → Cylinder I := Sum.elim (fun _ => P) (Sum.elim C F)
    let rank : nodes → ℕ := Sum.elim (fun _ => max (r a) (s b) + 1) (Sum.elim r s)
    refine ⟨nodes,inferInstance,label,.inl (),rank,rfl,?_,?_⟩
    · rintro (_|u|v)
      · exact size
      · exact hu u
      · exact hv v
    · rintro (_|u|v)
      · refine Or.inr ⟨.inr (.inl a),.inr (.inr b),?_,?_,?_⟩
        · exact Nat.lt_succ_of_le (le_max_left _ _)
        · exact Nat.lt_succ_of_le (le_max_right _ _)
        · change ∀ x, P.mem x → (C a).mem x ∨ (F b).mem x
          rwa [ha,hb]
      · rcases stepU u with leaf|⟨i,j,hi,hj,hij⟩
        · exact Or.inl leaf
        · exact Or.inr ⟨.inr (.inl i),.inr (.inl j),hi,hj,hij⟩
      · rcases stepV v with leaf|⟨i,j,hi,hj,hij⟩
        · exact Or.inl leaf
        · exact Or.inr ⟨.inr (.inr i),.inr (.inr j),hi,hj,hij⟩

theorem root_loses (hard : HardWidth I B R w) (x : Bits I) :
    ¬ Wins R w (Cylinder.mk ∅ x True) := by
  intro h
  obtain ⟨W,fw,C,root,rank,he,hsize,step⟩ := wins_dag h
  refine hard W C ⟨root,?_,rank,step⟩ hsize
  intro y
  rw [he]
  exact ⟨trivial,fun i hi => (notMem_empty i hi).elim⟩

end DirectedSteiner.Lower

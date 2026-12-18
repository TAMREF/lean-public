import DirectedSteiner.Lower.ArcModel

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models Protocol Ports

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

variable {I : Type} [Fintype I] {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m : ℝ}

theorem optional_separates (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (few : ∀ y, Few P (S.negative y) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C)) (hm : 0 < m) :
    ∃ O ⊆ P.unitGraph.arcs, P.unitGraph.Spans (P.unitGraph.arcs \ O) ∧
      ∀ ρ : ℝ, ρ*(p+1) < J/3 → ∀ (W : Type) (D : ArcCircuit P.UnitNode W),
        OptionalGap P.unitGraph O D (P.scale*(p+1)) ρ →
        ∃ G : Circuit (S.Tuple N) W, (∀ x, G.accepts (S.positive x)) ∧
          ∀ y, ¬ G.accepts (S.negative y) := by
  let pick := fun a : Decision (S.Tuple N) Z => unit P.graph (paid a) 0
  let O := univ.image pick
  have hinj : Function.Injective pick :=
    fun _ _ e => paid_inj (enter_inj P.graph (congrArg Prod.fst e))
  have selected (a : Decision (S.Tuple N) Z) : pick a ∈ O :=
    mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have original {A : Finset (Edge (S.Tuple N) Z F C)} (a : Decision (S.Tuple N) Z)
      (ha : pick a ∈ expand P.graph A) : paid a ∈ A := by
    let _ : DecidableEq (Node (S.Tuple N) Z F C) := fun x y => Classical.propDecidable (x = y)
    rcases mem_union.mp ha with hl | hb
    · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hl
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact (internal P.graph (Nat.zero_lt_succ 0) (len_pos P.graph (paid a))
        (x,i.succ) (congrArg Prod.snd hi.symm)).elim
    · obtain ⟨e,he,hc⟩ := mem_biUnion.mp hb
      obtain ⟨j,hj,heq⟩ := mem_image.mp hc
      have h := (point_unique P.graph (mem_range.mp hj).le (Nat.zero_le _)
        (congrArg Prod.fst heq)).1
      exact h ▸ he
  refine ⟨O,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact P.unitGraph.mem_arcs.mpr
      (Or.inr ⟨paid a,0,Or.inl ⟨a,rfl⟩,Nat.zero_le _,rfl⟩)
  · let R := P.graph.arcs.filter fun e => ∀ a : Decision (S.Tuple N) Z, e ≠ paid a
    have valid : P.graph.Valid R := P.graph.valid_iff.mpr (filter_subset _ _)
    have paths : P.graph.Spans R := by
      intro t
      have reach (j : ℕ) (hj : j ≤ 2*p+1) : Reach P.graph.root R (pipe t j) := by
        induction j with
        | zero => exact .root
        | succ j ih =>
          apply Reach.step (ih (by omega))
          refine mem_filter.mpr ⟨P.graph.mem_arcs.mpr
            (Or.inr (Or.inr (Or.inr ⟨t,j,by omega,rfl,rfl⟩))),?_⟩
          intro a he
          have eq := congrArg Prod.snd he
          change pipe t (j+1) = (decideAt a : Node (S.Tuple N) Z F C) at eq
          rw [pipe] at eq
          split at eq <;> cases eq
      have hv := reach _ le_rfl
      rw [pipe_end] at hv
      exact hv
    intro t
    apply (expand_spans P.graph paths t).mono
    intro e he
    refine mem_sdiff.mpr ⟨P.unitGraph.valid_iff.mp (expand_valid P.graph valid) he,?_⟩
    intro ho
    obtain ⟨a,_,rfl⟩ := mem_image.mp ho
    exact (mem_filter.mp (original a he)).2 a rfl
  · intro ρ hgap W D hD
    let map := fun (bad : Invalid (S.Tuple N)) (e : P.UnitEdge) =>
      if ∃ a : Decision (S.Tuple N) Z, pick a = e ∧ bad a.1 a.2.2 then false else true
    have value (bad : Invalid (S.Tuple N)) (a : Decision (S.Tuple N) Z) :
        map bad (pick a) = if bad a.1 a.2.2 then false else true := by
      simp only [map,hinj.eq_iff,exists_eq_left]
    have wire : Wired map := by
      intro e
      by_cases ho : e ∈ O
      · obtain ⟨a,_,rfl⟩ := mem_image.mp ho
        exact Or.inr ⟨a.1,a.2.2,fun bad => value bad a⟩
      · refine Or.inl fun bad => ite_eq_right ?_
        rintro ⟨a,rfl,_⟩
        exact ho (selected a)
    obtain ⟨G,he⟩ := wired_circuit D wire
    refine ⟨G,fun x => (he _).mpr ((hD (map (S.positive x))).1 ?_),
      fun y h => (hD (map (S.negative y))).2 ?_ ((he _).mp h)⟩
    · obtain ⟨A,ht,hs,_,_,ha⟩ := tree H (hw x)
      obtain ⟨hav,hcost⟩ := ha _ (S.coherent x)
      refine ⟨expand P.graph A,expand_valid P.graph ht.1,expand_spans P.graph hs,?_,?_⟩
      · intro e hea heo
        obtain ⟨a,_,rfl⟩ := mem_image.mp heo
        rw [value]
        apply ite_eq_right
        intro hb
        have bad : a ∈ penalized (S.positive x) A :=
          mem_filter.mpr ⟨mem_decisions.mpr (original a hea),hb⟩
        rw [show penalized (S.positive x) A = ∅ from hav] at bad
        exact notMem_empty _ bad
      · have hc : P.graph.cost A = p * normalizer p F := by
          rw [normalized,div_eq_iff (Nat.cast_ne_zero.mpr H.positive.ne')] at hcost
          exact_mod_cast hcost
        apply (expand_cost P.graph A).trans
        rw [hc,scale,Nat.mul_succ]
        exact Nat.add_le_add (le_of_eq (by ring)) (Nat.le_mul_of_pos_right _ H.positive)
    · intro U ok span enabled
      have hp : P.graph.Spans (P.denormalize U) :=
        fun t => project_reaches P.graph ok (span t)
      have hav : available (S.negative y) (P.denormalize U) := by
        apply eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨hd,hb⟩ := mem_filter.mp ha
        let _ : DecidableEq (Node (S.Tuple N) Z F C) := fun x y => Classical.propDecidable (x = y)
        have hc : chain P.graph (paid a) ⊆ U :=
          (mem_filter.mp (mem_decisions.mp hd)).2
        have hu : pick a ∈ U := hc (mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩)
        have heq := enabled _ hu (selected a)
        rw [value,ite_eq_left hb] at heq
        contradiction
      have hlo := sound_available H (few y) hJ hk hm (projected P.graph) hp hav
      have hlt := hgap.trans_le (hlo.trans (projection H U))
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (P.scale:ℝ),← mul_assoc]
      exact (lt_div_iff₀ (Nat.cast_pos.mpr (scale_pos H))).mp hlt

end DirectedSteiner.Lower.Blocks

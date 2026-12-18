import DirectedSteiner.Lower.ArcDiscount
import DirectedSteiner.Lower.ArcOptional
import DirectedSteiner.Lower.SharedCircuit

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models Protocol Ports

set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

variable {I : Type} [Fintype I] {p d N : ℕ} (S : Blocks I p d)
    {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m : ℝ}

def discountBits (P : Protocol (S.Tuple N) Z F C B) (bad : Invalid (S.Tuple N))
    (e : P.UnitEdge) : Bool := if e ∈ marked P bad then false else true

def selectedArcs (P : Protocol (S.Tuple N) Z F C B) :=
  univ.image (fun a : Decision (S.Tuple N) Z => unit P.graph (paid a) 0)

def optionalBits (P : Protocol (S.Tuple N) Z F C B) (bad : Invalid (S.Tuple N))
    (e : P.UnitEdge) : Bool :=
  if ∃ a : Decision (S.Tuple N) Z, unit P.graph (paid a) 0 = e ∧ bad a.1 a.2.2 then false else true

omit [Nonempty C] in
private theorem discount_wiring (P : Protocol (S.Tuple N) Z F C B) :
    Wired (X:=P.UnitNode) (V:=S.Tuple N)
      (fun bad e => if e ∈ marked P bad then false else true) := by
  let _ : DecidableEq (Vertex P.graph) := fun x y => Classical.propDecidable (x = y)
  intro e
  by_cases hit : ∃ bad, e ∈ marked P bad
  · obtain ⟨bad,he⟩ := hit
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    refine Or.inr ⟨a.1,a.2.2,fun b => ?_⟩
    have same : e ∈ marked P b ↔ b a.1 a.2.2 := by
      constructor
      · intro hb
        obtain ⟨c,hc,hc'⟩ := mem_biUnion.mp hb
        have bound (u : Decision (S.Tuple N) Z) {j : ℕ}
            (hj : j ∈ range (Ports.factor (n (Node (S.Tuple N) Z F C)) * fee F u.1)) :
            j ≤ len P.graph (paid u) + 1 := by
          rw [len,paid_price]
          exact (mem_range.mp hj).le.trans ((Nat.le_add_left ..).trans (Nat.le_succ _))
        obtain ⟨j,hj,hja⟩ := mem_image.mp ha
        obtain ⟨k,hk,hkc⟩ := mem_image.mp hc'
        have eq : c = a := paid_inj (point_unique P.graph (bound c hk) (bound a hj)
          (congrArg Prod.fst (hkc.trans hja.symm))).1
        subst c
        exact (mem_filter.mp hc).2
      · exact fun hb => mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hb⟩,ha⟩
    simp only [same]
  · exact Or.inl fun b => ite_eq_right (fun h => hit ⟨b,h⟩)

theorem discount_samples (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (htp : Truthful P) (few : ∀ y, Few P (S.negative y) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C)) (hm : 0 ≤ m) :
    Wired (S.discountBits P) ∧
    ∀ Γ ρ : ℝ, 1 ≤ Γ → ρ*(p+1) < Γ*m / (1 + 3*Γ*m/J) →
    (∀ x, ∃ A, P.unitGraph.Valid A ∧ P.unitGraph.Spans A ∧
      (∑ e ∈ A, if S.discountBits P (S.positive x) e then 1 else Γ) ≤ (P.scale*(p+1):ℕ)) ∧
    (∀ y A, P.unitGraph.Valid A → P.unitGraph.Spans A →
      ρ * (P.scale*(p+1):ℕ) < ∑ e ∈ A, if S.discountBits P (S.negative y) e then 1 else Γ) := by
  refine ⟨discount_wiring S P,?_⟩
  intro Γ ρ hΓ hgap
  have cost_map (b : Invalid (S.Tuple N)) (U : Finset P.UnitEdge) :
      (∑ e ∈ U, if S.discountBits P b e then 1 else Γ) = bill P b Γ U := by
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ marked P b <;> simp [discountBits,tariff,he]
  have hs : (0:ℝ) < P.scale := Nat.cast_pos.mpr (scale_pos H)
  constructor
  · intro x
    obtain ⟨U,Δ,ht,hu,_,_,hΔ,hcost⟩ := expanded H (hw x)
    refine ⟨U,ht.1,hu,?_⟩
    rw [cost_map,hcost,S.coherent,card_empty,Nat.cast_zero,mul_zero,add_zero,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hΔ _) hs.le
  · intro y U ok span
    have hp : P.graph.Spans (P.denormalize U) :=
      fun t => project_reaches P.graph ok (span t)
    rw [cost_map,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_left_comm]
    apply lt_of_lt_of_le _ (projected_bill P H hΓ (S.negative y) U)
    exact mul_lt_mul_of_pos_left (hgap.trans_le
      (sound_fraction H htp (few y) hJ hk hΓ hm (projected P.graph) hp)) hs

theorem optional_samples (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (few : ∀ y, Few P (S.negative y) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C)) (hm : 0 < m) :
    Wired (S.optionalBits P) ∧ S.selectedArcs P ⊆ P.unitGraph.arcs ∧
    P.unitGraph.Spans (P.unitGraph.arcs \ S.selectedArcs P) ∧
    (∀ x, ∃ A, P.unitGraph.Valid A ∧ P.unitGraph.Spans A ∧
      Enabled (S.selectedArcs P) (S.optionalBits P (S.positive x)) A ∧ A.card ≤ P.scale*(p+1)) ∧
    ∀ ρ : ℝ, ρ*(p+1) < J/3 → ∀ y A, P.unitGraph.Valid A → P.unitGraph.Spans A →
      Enabled (S.selectedArcs P) (S.optionalBits P (S.negative y)) A →
      ρ * (P.scale*(p+1):ℕ) < A.card := by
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
  refine ⟨wire,?_,?_,?_,?_⟩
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
  · intro x
    obtain ⟨A,ht,hs,_,_,ha⟩ := tree H (hw x)
    obtain ⟨hav,hcost⟩ := ha _ (S.coherent x)
    refine ⟨expand P.graph A,expand_valid P.graph ht.1,expand_spans P.graph hs,?_,?_⟩
    · intro e hea heo
      obtain ⟨a,_,rfl⟩ := mem_image.mp heo
      change map _ (pick a) = true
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
  · intro ρ hgap y U ok span enabled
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
      change map _ (pick a) = true at heq
      rw [value,ite_eq_left hb] at heq
      contradiction
    have hlo := sound_available H (few y) hJ hk hm (projected P.graph) hp hav
    have hlt := hgap.trans_le (hlo.trans (projection H U))
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (P.scale:ℝ),← mul_assoc]
    exact (lt_div_iff₀ (Nat.cast_pos.mpr (scale_pos H))).mp hlt

theorem few_samples {u : ℝ} (hl : 0 < u) (hu : u < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ (I X W : Type) [Fintype I] [Fintype W] (p d : ℕ)
      (S : Blocks I p d) (f : Invalid (S.Tuple (2^L)) → X × X → Bool) (G : ArcCircuit X W),
      Wired f → 0 < p → 1 ≤ d → d ≤ Fintype.card I → Fintype.card I ≤ L →
      (Fintype.card W:ℝ) ≤ two (u*L*d/8000) →
      (∀ x, G.accepts (f (S.positive x))) →
      ((univ.filter fun x : Strings (2^L) => ¬ G.accepts (f (S.negative (fun _ => x)))).card:ℝ)
         ≤ two (two (u*L)) := by
  filter_upwards [shared_rejections hl hu] with L hL I X W _ _ p d S f G hf hp hd hi hL' hs ha
  obtain ⟨D,he⟩ := wired_circuit G hf
  have bound := hL I W p d S D hp hd hi hL' hs (fun x => (he _).mpr (ha x))
  simpa only [he] using bound

end DirectedSteiner.Lower.Blocks

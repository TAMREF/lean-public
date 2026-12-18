import DirectedSteiner.Lower.PairGraph

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Singleton
open Ports Lower

variable {p : ℕ} {I X : Type} [Fintype X] {s : Fin p → Finset I}

abbrev PairWire (s : Fin p → Finset I) (X : Type) [Fintype X] := Wire (pairGraph s X)
abbrev unitPair (s : Fin p → Finset I) (X : Type) [Fintype X] := graph (pairGraph s X)
def pairScale (s : Fin p → Finset I) (X : Type) [Fintype X] := factor (n (Site s X))

def high (bad : Invalid (Tuples s X)) : Finset (PairWire s X) :=
  (univ.filter fun y : Choice s X => bad y.1 y.2).biUnion fun y =>
    (range (pairScale s X)).image (unit (pairGraph s X) (buy y))

def discounts (bad : Invalid (Tuples s X)) (e : PairWire s X) : Bool :=
  if e ∈ high bad then false else true

def unitBill (bad : Invalid (Tuples s X)) (U : Finset (PairWire s X)) : ℝ :=
  ∑ e ∈ U, if discounts bad e then (1:ℝ) else 2

set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

omit [Fintype X] in
private theorem buy_distinct : Function.Injective (buy (X:=X) (s:=s)) :=
  fun _ _ h => Sum.inl.inj (Option.some.inj (congrArg Prod.snd h))

private theorem bought {y : Choice s X} {A : Finset (Arc s X)} :
    y ∈ purchases A ↔ buy y ∈ A := by
  simp [purchases]

private theorem within (y : Choice s X) {j : ℕ} (hj : j ∈ range (pairScale s X)) :
    j < len (pairGraph s X) (buy y) := by
  rw [len,show (pairGraph s X).price ((pairGraph s X).rank (buy y).1) = 1 from rfl,mul_one]
  exact (mem_range.mp hj).trans_le (Nat.le_add_left ..)

private theorem bundle (y : Choice s X) :
    (range (pairScale s X)).image (unit (pairGraph s X) (buy y)) ⊆
      chain (pairGraph s X) (buy y) := by
  intro w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  let _ : DecidableEq (Site s X) := fun _ _ => Classical.propDecidable _
  exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (within y hj)),rfl⟩

private theorem charge_size (D : Finset (Choice s X)) :
    (D.biUnion fun y => (range (pairScale s X)).image (unit (pairGraph s X) (buy y))).card =
      pairScale s X * D.card := by
  rw [card_biUnion]
  · calc
      _ = ∑ _y ∈ D, pairScale s X := by
        apply sum_congr rfl
        intro y _
        rw [card_image_of_injOn,card_range]
        intro j hj k hk he
        exact (point_unique (pairGraph s X) (Nat.le_succ_of_le (within y hj).le)
          (Nat.le_succ_of_le (within y hk).le) (congrArg Prod.fst he)).2
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  · intro y _ z _ hne
    apply Disjoint.mono (bundle y) (bundle z)
    exact Ports.disjoint _ univ (mem_univ _) (mem_univ _) (buy_distinct.ne hne)

private theorem high_iff (bad : Invalid (Tuples s X)) (e : PairWire s X) :
    e ∈ high bad ↔ ∃ y : Choice s X, bad y.1 y.2 ∧
      e ∈ (range (pairScale s X)).image (unit (pairGraph s X) (buy y)) := by
  simp only [high,mem_biUnion,mem_filter,mem_univ,true_and,mem_image]

omit [Fintype X] in
private theorem bill_count (bad : Invalid (Tuples s X)) (D : Finset (Choice s X)) :
    bill bad D = D.card + (D.filter fun y => bad y.1 y.2).card := by
  simp only [bill,price,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_filter]

private theorem unit_count (bad : Invalid (Tuples s X)) (U : Finset (PairWire s X)) :
    unitBill bad U = (U.card:ℝ) + (U ∩ high bad).card := by
  calc
    _ = ∑ e ∈ U, ((1:ℝ) + if e ∈ high bad then 1 else 0) := by
      apply sum_congr rfl
      intro e _
      by_cases h : e ∈ high bad <;> norm_num [discounts,h]
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      simp only [← filter_mem_eq_inter,card_filter,Nat.cast_sum,Nat.cast_ite,
        Nat.cast_one,Nat.cast_zero]

private theorem charge_below (bad : Invalid (Tuples s X)) (U : Finset (PairWire s X)) :
    pairScale s X * ((purchases (project (pairGraph s X) U)).filter
      fun y => bad y.1 y.2).card ≤ (U ∩ high bad).card := by
  rw [← charge_size]
  apply card_le_card
  intro e he
  obtain ⟨y,hy,hw⟩ := mem_biUnion.mp he
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  have hsub : chain (pairGraph s X) (buy y) ⊆ U := by
    let _ : DecidableEq (Site s X) := fun _ _ => Classical.propDecidable _
    exact (mem_filter.mp (bought.mp ha)).2
  exact mem_inter.mpr ⟨hsub (bundle y hw),(high_iff _ _).mpr ⟨y,hb,hw⟩⟩

private theorem present {A : Finset (Arc s X)} {e : Arc s X} {j : ℕ}
    (hj : j < len (pairGraph s X) e) (ha : unit (pairGraph s X) e j ∈ expand (pairGraph s X) A) :
    e ∈ A := by
  let _ : DecidableEq (Site s X) := fun _ _ => Classical.propDecidable _
  rcases mem_union.mp ha with hl | hb
  · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hl
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact (internal _ (Nat.zero_lt_succ j) hj (x,i.succ) (congrArg Prod.snd hi.symm)).elim
  · obtain ⟨f,hf,hc⟩ := mem_biUnion.mp hb
    obtain ⟨k,hk,heq⟩ := mem_image.mp hc
    have hfe := (point_unique _ (mem_range.mp hk).le (Nat.le_succ_of_le hj.le)
      (congrArg Prod.fst heq)).1
    exact hfe ▸ hf

private theorem charge_above (bad : Invalid (Tuples s X)) {U : Finset (PairWire s X)}
    {A : Finset (Arc s X)} (hsub : U ⊆ expand (pairGraph s X) A) :
    (U ∩ high bad).card ≤ pairScale s X * ((purchases A).filter fun y => bad y.1 y.2).card := by
  rw [← charge_size]
  apply card_le_card
  intro e he
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  obtain ⟨y,hy,hw⟩ := (high_iff _ _).mp hb
  refine mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨bought.mpr ?_,hy⟩,hw⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact present (within y hj) (hsub ha)

private theorem least_tree {U : Finset (PairWire s X)} (h : (unitPair s X).Valid U)
    (hs : (unitPair s X).Spans U) :
    ∃ R ⊆ U, (unitPair s X).Tree R ∧ (unitPair s X).Spans R ∧
      (∀ Q ⊆ R, (unitPair s X).Spans Q → Q = R) := by
  let G := unitPair s X
  have hne : (U.powerset.filter G.Spans).Nonempty :=
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩⟩
  obtain ⟨R,hR,hmin⟩ := exists_min_image _ Finset.card hne
  obtain ⟨hsub,hspan⟩ := mem_filter.mp hR
  have hu := mem_powerset.mp hsub
  have ht : ∀ Q ⊆ R, G.Spans Q → Q = R := by
    intro Q hQ hQs
    exact eq_of_subset_of_card_le hQ
      (hmin Q (mem_filter.mpr ⟨mem_powerset.mpr (hQ.trans hu),hQs⟩))
  obtain ⟨Q,hQ,htr,hreach⟩ := G.prune (h.subset hu)
  exact ⟨R,hu,ht Q hQ (fun t => (hreach _).mpr (hspan t)) ▸ htr,hspan,ht⟩

theorem pair_wired :
    Wired (X:=Vertex (pairGraph s X)) (V:=Tuples s X) discounts := by
  intro e
  by_cases hit : ∃ bad, e ∈ high (s:=s) (X:=X) bad
  · obtain ⟨bad,he⟩ := hit
    obtain ⟨y,_,hy⟩ := (high_iff _ _).mp he
    refine Or.inr ⟨y.1,y.2,fun b => ?_⟩
    have same : e ∈ high b ↔ b y.1 y.2 := by
      constructor
      · intro hb
        obtain ⟨z,hz,hz'⟩ := (high_iff _ _).mp hb
        have eq : z = y := by
          by_contra hne
          exact disjoint_left.mp (Ports.disjoint _ univ (mem_univ _) (mem_univ _)
            (buy_distinct.ne hne)) (bundle z hz') (bundle y hy)
        subst z
        exact hz
      · exact fun hb => (high_iff _ _).mpr ⟨y,hb,hy⟩
    simp only [discounts,same]
  · exact Or.inl fun b => ite_eq_right (fun h => hit ⟨b,h⟩)

theorem pair_project (bad : Invalid (Tuples s X)) (U : Finset (PairWire s X)) :
    (pairScale s X:ℝ) * bill bad (purchases (project (pairGraph s X) U)) ≤ unitBill bad U := by
  have hc := project_cost (pairGraph s X) U
  rw [pair_price (projected (pairGraph s X))] at hc
  rw [unit_count,bill_count,Nat.cast_add,mul_add]
  exact add_le_add (by exact_mod_cast hc) (by exact_mod_cast charge_below bad U)

theorem pair_expanded (x : I → X) :
    ∃ (U : Finset (PairWire s X)) (Δ : ℝ),
      (unitPair s X).Tree U ∧ (unitPair s X).Spans U ∧
      (∀ R ⊆ U, (unitPair s X).Spans R → R = U) ∧
      0 ≤ Δ ∧ Δ ≤ 1 ∧
      ∀ bad : Invalid (Tuples s X), unitBill bad U =
        (pairScale s X:ℝ) * (p + (violations bad (tuple s x)).card + Δ) := by
  obtain ⟨A,ho,hs,hp,hc⟩ := pair_solution (s:=s) x
  obtain ⟨U,hsub,hU,hspan,hmin⟩ :=
    least_tree (expand_valid _ ho) (expand_spans _ hs)
  let G := pairGraph s X
  have he : purchases (project G U) = assignment s x := by
    apply assignment_minimal
    · rw [← hp]
      intro y hy
      let _ : DecidableEq (Site s X) := fun _ _ => Classical.propDecidable _
      have h : chain G (buy y) ⊆ U := (mem_filter.mp (bought.mp hy)).2
      exact bought.mpr (present (len_pos G (buy y)) (hsub (h (mem_image.mpr
        ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩))))
    · exact pair_cover (projected G) (fun t => project_reaches G hU.1 (hspan t))
  have hc' : G.cost (project G U) = p := by
    rw [pair_price (projected G),he,← hp,← pair_price ho,hc]
  have hlo : pairScale s X * p ≤ U.card := by
    have h := project_cost G U
    rw [hc'] at h
    exact h
  have hhi : U.card ≤ pairScale s X * p + pairScale s X := by
    have h := expand_cost G A
    rw [hc] at h
    exact (card_le_card hsub).trans h
  have hpos : (0:ℝ) < pairScale s X := Nat.cast_pos.mpr (factor_pos G)
  let Δ := ((U.card:ℝ) - (pairScale s X:ℝ)*p) / pairScale s X
  refine ⟨U,Δ,hU,hspan,hmin,?_,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)) hpos.le
  · apply (div_le_iff₀ hpos).mpr
    rw [one_mul,sub_le_iff_le_add']
    exact_mod_cast hhi
  · intro bad
    have below := charge_below bad U
    have above := charge_above bad hsub
    rw [he] at below
    rw [hp] at above
    have card : (assignment s x).card = p := by rw [← hp,← pair_price ho,hc]
    have penalty := assignment_bill (s:=s) bad x
    rw [bill_count,card] at penalty
    have count := le_antisymm above below
    rw [Nat.add_left_cancel penalty] at count
    have hΔ : (pairScale s X:ℝ)*Δ = (U.card:ℝ) - (pairScale s X:ℝ)*p :=
      mul_div_cancel₀ _ hpos.ne'
    rw [unit_count,count,Nat.cast_mul,mul_add,hΔ]
    ring

end DirectedSteiner.Models.Singleton

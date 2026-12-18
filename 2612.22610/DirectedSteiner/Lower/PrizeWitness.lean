import DirectedSteiner.Lower.PrizeSimplex

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {V : Type} [Fintype V] (M : Market V) (p : V → ℝ)

omit [Fintype V] in
private theorem prize_delta (D : Finset V) (w : List V) :
    Allocation.delta (retarget M.G D) M.c w = Allocation.delta M.G M.c w := by
  let u := fromEnd M.G.root w
  let v := atEnd M.G.root w
  change (retarget M.G D).dist M.c u v = M.G.dist M.c u v
  by_cases hr : Reach u M.G.arcs v
  · obtain ⟨hs,hp,_⟩ := M.G.route_spec M.c u v hr
    obtain ⟨hs',hp',_⟩ := (retarget M.G D).route_spec M.c u v hr
    exact le_antisymm ((retarget M.G D).distance_bound M.c u v hs hp)
      (M.G.distance_bound M.c u v hs' hp')
  · have hr' : ¬ Reach u (retarget M.G D).arcs v := hr
    rw [Net.dist,Net.dist,Net.route,Net.route,dite_eq_right hr',dite_eq_right hr]
    rfl

private theorem prize_leaf {A : Arcs V} {S : Shape}
    (H : Paths (retarget M.G (hits M.G A)) A S)
    (ha : A ⊆ M.G.arcs) (hc : M.c.bill A ≤ M.P) (hs : S.levels = M.j)
    (t : V) (ht : t ∈ hits M.G A) :
    H.node S.levels t ∈ M.leaves t := by
  refine M.mem.mpr ⟨(H.length _ _).trans hs,(mem_filter.mp ht).1,H.finish t ht,fun i hi => ?_⟩
  rw [← hs] at hi
  rw [H.ancestor_node hi t]
  have hr := H.connects i hi t ht
  have hl := H.legal i t
  exact ⟨hr.mono (hl.trans ha),(M.G.distance_bound M.c _ _ (hl.trans ha) hr).trans
    ((M.c.mono hl).trans hc)⟩

private theorem prize_vector {A : Arcs V} {S : Shape}
    (H : Paths (retarget M.G (hits M.G A)) A S)
    (hf : ∀ t ∈ hits M.G A, H.node S.levels t ∈ M.leaves t)
    (hp : ∀ t ∈ M.G.terminals, p t = 0 ∨ 1 ≤ p t) (hv : 0 < value M.G p A) :
    ∃ y, simplex M p y ∧ ∀ w : List V, w.length ≤ S.levels → ∀ t,
      M.mass (shares p y) w t ≤ H.assign.cap w / value M.G p A := by
  let Q := value M.G p A
  have hq : 0 < Q := hv
  let y := fun i : Arm V =>
    if i.1 ∈ hits M.G A ∧ H.node S.levels i.1 = i.2 then p i.1 / Q else 0
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro i hi
    have h1 := (mem_filter.mp (mem_sigma.mp hi).1).2
    unfold y
    split
    · exact div_nonneg (zero_le_one.trans h1) hq.le
    · exact le_rfl
  · rw [arms,sum_sigma,sum_filter]
    conv_rhs => rw [← div_self hq.ne']
    change _ = (∑ t ∈ M.G.terminals.filter (Reach M.G.root A), p t) / Q
    rw [sum_filter, sum_div]
    apply sum_congr rfl
    intro t ht
    by_cases hr : Reach M.G.root A t
    · have hh : t ∈ hits M.G A := mem_filter.mpr ⟨ht,hr⟩
      rw [ite_eq_left hr]
      rcases hp t ht with he|he
      · simp [he]
      · rw [ite_eq_left he,sum_eq_single_of_mem _ (hf t hh)]
        · simp [y,hh]
        · intro o _ ho
          simp [y,Ne.symm ho]
    · have hh : t ∉ hits M.G A := fun h => hr (mem_filter.mp h).2
      simp [hr,y,hh]
  · intro w hw t
    have hc : 0 ≤ H.assign.cap w / value M.G p A := by
      apply div_nonneg _ hv.le
      simp only [Paths.assign]
      split <;> norm_num
    by_cases ht : t ∈ hits M.G A
    · rw [Market.mass,sum_eq_single_of_mem _ (hf t ht),H.ancestor_node hw]
      · by_cases he : H.node w.length t = w
        · rw [ite_eq_left he,show H.assign.cap w = 1 from
            ite_eq_left (show H.used w from ⟨t,ht,he⟩)]
          by_cases hpt : 1 ≤ p t
          · have hpos := zero_lt_one.trans_le hpt
            simp only [shares,y,hpt,ht,ite_true,and_self]
            change p t / Q / p t ≤ 1 / Q
            apply le_of_eq
            field_simp
          · rw [shares,ite_eq_right hpt]
            exact div_nonneg zero_le_one hv.le
        · rw [ite_eq_right he]
          exact hc
      · intro o _ ho
        simp [shares,y,Ne.symm ho]
    · have he : M.mass (shares p y) w t = 0 := by simp [Market.mass,shares,y,ht]
      exact he.trans_le hc

theorem weighted_comparator (hm : M.Limits) (hq : M.q = 1)
    (hp : ∀ t ∈ M.G.terminals, p t = 0 ∨ 1 ≤ p t)
    {k : ℕ} (hk : M.G.terminals.card ≤ k)
    {A : Arcs V} (ha : A ⊆ M.G.arcs) (hc : M.c.bill A ≤ M.P)
    (hv : 0 < value M.G p A) :
    ∃ y, simplex M p y ∧
      objective M p y ≤ 2 * M.j * (inner k M.j 0 : ℝ) * M.c.bill A / value M.G p A := by
  have hs : hits M.G A ⊆ M.G.terminals := filter_subset _ _
  have hfeas : (retarget M.G (hits M.G A)).Feasible A :=
    ⟨ha,fun _ ht => (mem_filter.mp ht).2⟩
  have hn : (hits M.G A).Nonempty := by
    by_contra he
    simp [value,gain,not_nonempty_iff_eq_empty.mp he] at hv
  obtain ⟨H⟩ := shallow hfeas hn (fixed k hm.depth)
    ((card_le_card hs).trans (hk.trans (fixed_wide k hm.depth)))
  obtain ⟨y,hy,hmass⟩ := prize_vector M p H (prize_leaf M H ha hc rfl) hp hv
  obtain ⟨C,he,hcon⟩ := H.integral ha hn
  have hi := hcon.phi M.c hm.low
  rw [he,(retarget M.G (hits M.G A)).objective M.c ha] at hi
  have hb : budget (fixed k hm.depth) M.q = 2*M.j*(inner k M.j 0:ℝ) := by
    rw [hq,fixed,Shape.budget_eq]
    ring
  rw [hb] at hi
  refine ⟨y,hy,le_trans ?_ (div_le_div_of_nonneg_right hi hv.le)⟩
  rw [objective,M.expand,Allocation.phi,sum_div]
  apply sum_le_sum
  intro i hi'
  rw [Allocation.layer,mul_sum,sum_div]
  apply sum_le_sum
  intro w hw
  rw [prize_delta,mul_left_comm (Allocation.price ..),← div_mul_eq_mul_div]
  have hl := mem_range.mp hi'
  exact mul_le_mul_of_nonneg_right (hmass w ((in_words.mp hw).trans_le hl) _) (hm.fee_nn i w)

end DirectedSteiner.Rounding.Prize

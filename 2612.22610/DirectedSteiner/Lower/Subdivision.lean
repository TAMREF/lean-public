import DirectedSteiner.Lower.BoundedCosts

/-! Replace bounded integer prices by zero-one prices on one fixed subdivision. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem pull_costs {X T Y : Type} {G : Layered X T} {H : Layered Y T} {M : ℕ}
    (expand : Finset (X × X) → Finset (Y × Y))
    (project : Finset (Y × Y) → Finset (X × X))
    (up : ∀ A, G.Valid A → G.Spans A → H.Valid (expand A) ∧ H.Spans (expand A))
    (down : ∀ B, H.Valid B → H.Spans B → G.Valid (project B) ∧ G.Spans (project B))
    (safe : ∀ B, expand (project B) ⊆ B)
    (sub : ∀ A B, B ⊆ expand A → project B ⊆ A)
    (prices : ∀ w : X × X → ℝ, (∀ e, ∃ j : ℕ, j ≤ M ∧ w e = j) →
      ∃ z : Y × Y → ℝ, (∀ a, ∃ j : ℕ, j ≤ 1 ∧ z a = j) ∧
        ∀ A, ∑ a ∈ expand A, z a = ∑ e ∈ A, w e)
    (ρ : ℝ) (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E]
    (h : BoundedFormulation H 1 ρ n E) :
    BoundedFormulation G M ρ n E := by
  obtain ⟨L,b,R,hR⟩ := h
  refine ⟨L,b,fun A => R (expand A),?_⟩
  intro w hw
  obtain ⟨z,hz,he⟩ := prices w hw
  obtain ⟨f,u,hf,hu⟩ := hR z hz
  refine ⟨f,u,?_,?_⟩
  · intro A ht hs hmin
    obtain ⟨hv,hr⟩ := up A ht.1 hs
    have minimal : ∀ B ⊆ expand A, H.Spans B → B = expand A := by
      intro B hb hsp
      have eq := hmin _ (sub A B hb) (down B (hv.subset hb) hsp).2
      exact Subset.antisymm hb (eq ▸ safe B)
    obtain ⟨B,hb,hbt,hreach⟩ := H.prune hv
    have tree : H.Tree (expand A) := minimal B hb (fun t => (hreach _).mpr (hr t)) ▸ hbt
    rw [← he]
    exact hf _ tree hr minimal
  · intro Z hZ hL q hq
    apply hu Z hZ hL q
    intro B hb hsp
    obtain ⟨hv,hr⟩ := down B hb hsp
    apply (hq _ hv hr).trans
    rw [← he]
    refine sum_le_sum_of_subset_of_nonneg (safe B) ?_
    intro a _ _
    obtain ⟨j,_,hj⟩ := hz a
    rw [hj]
    exact Nat.cast_nonneg _

private theorem chain_prices {X Y : Type} {M : ℕ}
    (wire : X × X → ℕ → Y × Y)
    (inj : ∀ e f i j, i ≤ M → j ≤ M → wire e i = wire f j → e = f ∧ i = j)
    (w : X × X → ℝ) (hw : ∀ e, ∃ j : ℕ, j ≤ M ∧ w e = j) :
    ∃ z : Y × Y → ℝ, (∀ a, ∃ j : ℕ, j ≤ 1 ∧ z a = j) ∧
      ∀ A : Finset (X × X), ∑ a ∈ A.biUnion (fun e => (range (M+1)).image (wire e)), z a =
        ∑ e ∈ A, w e := by
  choose count bound heq using hw
  let paid (a : Y × Y) := ∃ e j, j < count e ∧ wire e j = a
  let z (a : Y × Y) : ℝ := if paid a then 1 else 0
  have hpre (e : X × X) (i : ℕ) (hi : i ≤ M) : paid (wire e i) ↔ i < count e := by
    refine ⟨?_, fun h => ⟨e,i,h,rfl⟩⟩
    rintro ⟨f,j,hj,he⟩
    obtain ⟨rfl,rfl⟩ := inj f e j i (hj.le.trans (bound f)) hi he
    exact hj
  refine ⟨z,fun a => ?_,?_⟩
  · by_cases h : paid a
    · exact ⟨1,le_rfl,by simp [z,h]⟩
    · exact ⟨0,by decide,by simp [z,h]⟩
  intro A
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro e _
    have hinj : Set.InjOn (wire e) (↑(range (M+1)) : Set ℕ) := by
      intro i hi j hj h
      exact (inj e e i j (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj)) h).2
    have hfilter : (range (M+1)).filter (fun j => j < count e) = range (count e) := by
      ext j
      simp only [mem_filter,mem_range]
      have := bound e
      omega
    rw [sum_image hinj]
    calc
      _ = ∑ j ∈ range (M+1), if j < count e then (1:ℝ) else 0 := by
        refine sum_congr rfl fun i hi => ?_
        simp only [z,hpre e i (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ = w e := by rw [← sum_filter,hfilter,sum_const,card_range,nsmul_eq_mul,mul_one,heq]
  · intro e _ f _ hn
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    exact hn (inj e f i j (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) he.symm).1

private theorem size_after_subdivision (x m : ℕ) :
    x + x*x*m ≤ (x+m+2)^12 := by
  let b := x+m+2
  have hx : x ≤ b := by unfold b; omega
  have hm : m ≤ b := by unfold b; omega
  have hb : 2 ≤ b := by unfold b; omega
  calc
    _ ≤ b^3 + b*b*b :=
      Nat.add_le_add (hx.trans (Nat.le_self_pow (by decide) b)) (by gcongr)
    _ = b^3 * 2 := by ring
    _ ≤ b^3 * b := Nat.mul_le_mul_left _ hb
    _ = b^4 := by ring
    _ ≤ b^12 := Nat.pow_le_pow_right (by omega) (by decide)

theorem subdivide {X T : Type} [Fintype X] (G : Layered X T) (hG : G.Spans G.arcs)
    {M : ℕ} (hm : 1 ≤ M) :
    ∃ (Y : Type) (fy : Fintype Y) (H : Layered Y T),
      letI : Fintype Y := fy
      Fintype.card X ≤ Fintype.card Y ∧
      Fintype.card Y ≤ (Fintype.card X + M + 2)^12 ∧
      H.Spans H.arcs ∧ H.height ≤ (G.height+1)*(M+2) ∧
      ∀ (ρ : ℝ) (n E : Type) [Fintype n] [AddCommGroup E] [Module ℝ E],
        BoundedFormulation H 1 ρ n E → BoundedFormulation G M ρ n E := by
  -- Each transition has M private internal positions on every arc.
  let Y := X ⊕ ((X × X) × Fin M)
  let _ : DecidableEq Y := Classical.typeDecidableEq Y
  let pt (e : X × X) (j : ℕ) : Y :=
    match j with
    | 0 => .inl e.1
    | i+1 => if hi : i < M then .inr (e,⟨i,hi⟩) else .inl e.2
  have last (e : X × X) : pt e (M+1) = .inl e.2 := by simp [pt]
  have inner (e : X × X) (j : ℕ) (hj : j < M) :
      pt e (j+1) = .inr (e,⟨j,hj⟩) := by simp [pt,hj]
  let wire (e : X × X) (i : ℕ) := (pt e i,pt e (i+1))
  have inj (e f : X × X) (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M)
      (he : wire e i = wire f j) : e = f ∧ i = j := by
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    cases i <;> cases j
    · rw [inner e 0 hm,inner f 0 hm] at hb
      exact ⟨(Prod.mk.inj (Sum.inr.inj hb)).1,rfl⟩
    · rename_i j
      rw [inner f j hj] at ha
      contradiction
    · rename_i i
      rw [inner e i hi] at ha
      contradiction
    · rename_i i j
      rw [inner e i hi,inner f j hj] at ha
      obtain ⟨hef,hij⟩ := Prod.mk.inj (Sum.inr.inj ha)
      exact ⟨hef,congrArg Nat.succ (congrArg Fin.val hij)⟩
  let rank : Y → ℕ := Sum.elim (fun x => G.rank x * (M+1))
    (fun r => if G.link r.1.1 r.1.2 then G.rank r.1.1 * (M+1) + (r.2.val+1) else 0)
  have along (e : X × X) (he : G.link e.1 e.2) (j : ℕ) (hj : j ≤ M+1) :
      rank (pt e j) = G.rank e.1 * (M+1) + j := by
    cases j with
    | zero => rfl
    | succ j =>
      by_cases h : j < M
      · rw [inner e j h]
        simp only [rank,Sum.elim_inr,he,ite_true]
      · have : j = M := by omega
        subst j
        rw [last]
        change G.rank e.2 * (M+1) = _
        rw [G.up he,Nat.succ_mul]
  let H : Layered Y T := {
    root := .inl G.root
    term := ⟨fun t => .inl (G.term t), fun _ _ h => G.term.injective (Sum.inl.inj h)⟩
    height := G.height*(M+1)
    rank := rank
    price := fun _ => 1
    link := fun a b => ∃ e i, G.link e.1 e.2 ∧ i ≤ M ∧ (a,b) = wire e i
    start := by change G.rank G.root * _ = 0; rw [G.start,zero_mul]
    finish := by intro t; change G.rank (G.term t) * _ = _; rw [G.finish]
    last := by
      rintro (x|⟨e,i⟩)
      · exact Nat.mul_le_mul_right _ (G.last x)
      · change (if G.link e.1 e.2 then G.rank e.1 * (M+1) + (i.val+1) else 0) ≤ _
        split
        · rename_i he
          apply le_trans _ (Nat.mul_le_mul_right (M+1) (G.last e.2))
          rw [G.up he,Nat.succ_mul]
          omega
        · exact Nat.zero_le _
    up := by
      rintro a b ⟨e,i,he,hi,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (along e he (i+1) (by omega)).trans (by rw [along e he i (by omega),Nat.add_assoc]) }
  let chain (e : X × X) := (range (M+1)).image (wire e)
  let expand (A : Finset (X × X)) := A.biUnion chain
  let project (B : Finset (Y × Y)) := G.arcs.filter (fun e => chain e ⊆ B)
  have up (A : Finset (X × X)) (ok : G.Valid A) (hs : G.Spans A) :
      H.Valid (expand A) ∧ H.Spans (expand A) := by
    constructor
    · intro a b h
      obtain ⟨⟨x,y⟩,hxy,ha⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,h⟩ := mem_image.mp ha
      exact ⟨(x,y),i,ok hxy,Nat.le_of_lt_succ (mem_range.mp hi),h.symm⟩
    · have lift (x : X) (hr : Reach G.root A x) :
          Reach H.root (expand A) (.inl x) := by
        induction hr with
        | root => exact .root
        | @step x y _ hxy ih =>
          have path (i : ℕ) (hi : i ≤ M+1) :
              Reach H.root (expand A) (pt (x,y) i) := by
            induction i with
            | zero => exact ih
            | succ i ih' =>
              apply Reach.step (ih' (by omega))
              exact mem_biUnion.mpr ⟨(x,y),hxy,mem_image.mpr
                ⟨i,mem_range.mpr (by omega),rfl⟩⟩
          have h := path _ le_rfl
          rw [last] at h
          exact h
      exact fun t => lift _ (hs t)
  have down (B : Finset (Y × Y)) (ok : H.Valid B) (hs : H.Spans B) :
      G.Valid (project B) ∧ G.Spans (project B) := by
    let seen : Y → Prop := Sum.elim (Reach G.root (project B))
      (fun r => Reach G.root (project B) r.1.1 ∧ ∀ j ≤ r.2.val, wire r.1 j ∈ B)
    have prior (e : X × X) (i : ℕ) (hi : i ≤ M) (h : seen (pt e i)) :
        Reach G.root (project B) e.1 ∧ ∀ j < i, wire e j ∈ B := by
      cases i with
      | zero => exact ⟨h,fun j hj => by omega⟩
      | succ i =>
        rw [inner e i hi] at h
        exact ⟨h.1,fun j hj => h.2 _ (Nat.le_of_lt_succ hj)⟩
    have trace (v : Y) (hr : Reach H.root B v) : seen v := by
      induction hr with
      | root => exact Reach.root
      | @step a b _ hab ih =>
        obtain ⟨e,i,he,hi,h⟩ := ok hab
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        obtain ⟨hprev,hpre⟩ := prior e i hi ih
        have all (j : ℕ) (hj : j ≤ i) : wire e j ∈ B := by
          rcases hj.eq_or_lt with rfl|hlt
          · exact hab
          · exact hpre j hlt
        by_cases hlt : i < M
        · rw [inner e i hlt]
          exact ⟨hprev,all⟩
        · have : i = M := by omega
          subst i
          rw [last]
          apply Reach.step hprev
          refine mem_filter.mpr ⟨G.mem_arcs.mpr he,?_⟩
          intro a ha
          obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
          exact all _ (Nat.le_of_lt_succ (mem_range.mp hj))
    exact ⟨G.valid_iff.mpr (filter_subset _ _),fun t => trace _ (hs t)⟩
  have safe (B : Finset (Y × Y)) : expand (project B) ⊆ B := by
    intro a ha
    obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp he).2 h
  have sub (A : Finset (X × X)) (B : Finset (Y × Y)) (hb : B ⊆ expand A) :
      project B ⊆ A := by
    intro e he
    have h : wire e 0 ∈ chain e :=
      mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩
    obtain ⟨f,hf,hh⟩ := mem_biUnion.mp (hb ((mem_filter.mp he).2 h))
    obtain ⟨j,hj,heq⟩ := mem_image.mp hh
    exact (inj f e j 0 (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.zero_le _) heq).1 ▸ hf
  obtain ⟨hv,hspan⟩ := up G.arcs (G.valid_iff.mpr (Subset.refl _)) hG
  refine ⟨Y,inferInstance,H,?_,?_,fun t => (hspan t).mono (H.valid_iff.mp hv),?_,
    pull_costs expand project up down safe sub (chain_prices wire inj)⟩
  · exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    exact size_after_subdivision _ _
  · change G.height * (M+1) ≤ _
    exact Nat.mul_le_mul (by omega) (by omega)

end DirectedSteiner.Lower

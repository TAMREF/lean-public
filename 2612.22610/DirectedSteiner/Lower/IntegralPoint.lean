import DirectedSteiner.Lower.FlowSystem

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] (G : Layered X T)

set_option maxHeartbeats 15000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

omit [Fintype X] in
private theorem insert_count {B : Arcs X} {e : X × X} (he : e ∉ B) (U : Arcs X) :
    (∑ f ∈ U, if f ∈ insert e B then (1:ℝ) else 0) =
    (∑ f ∈ U, if f ∈ B then (1:ℝ) else 0) + if e ∈ U then 1 else 0 := by
  have h (f : X × X) :
      (if f ∈ insert e B then (1:ℝ) else 0) =
        (if f ∈ B then (1:ℝ) else 0) + if f = e then 1 else 0 := by
    by_cases hf : f = e
    · subst f; simp [he]
    · simp [hf]
  simp_rw [h]
  rw [sum_add_distrib]
  simp

private theorem flow_path {A : Arcs X} (ho : G.Valid A) {v : X} (hr : Reach G.root A v) :
    ∃ B ⊆ A, (∀ e ∈ B, G.rank e.2 ≤ G.rank v) ∧
      ∀ x, (∑ e ∈ outgoing G x, if e ∈ B then (1:ℝ) else 0) -
        (∑ e ∈ incoming G x, if e ∈ B then (1:ℝ) else 0) =
        (if x = G.root then 1 else 0) - (if x = v then 1 else 0) := by
  induction hr with
  | root => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | @step u v _ he ih =>
    obtain ⟨B,hsub,hb,hflow⟩ := ih
    have hup := G.up (ho he)
    have hne : (u,v) ∉ B := by
      intro h
      have h' : G.rank v ≤ G.rank u := hb _ h
      omega
    refine ⟨insert (u,v) B,insert_subset he hsub,?_,?_⟩
    · intro e he'
      rcases mem_insert.mp he' with rfl | h
      · exact le_rfl
      · exact (hb e h).trans (by omega)
    · intro x
      have ho' : (u,v) ∈ outgoing G x ↔ x = u := by
        simp only [outgoing,mem_filter,G.mem_arcs,ho he,true_and,eq_comm]
      have hi' : (u,v) ∈ incoming G x ↔ x = v := by
        simp only [incoming,mem_filter,G.mem_arcs,ho he,true_and,eq_comm]
      rw [insert_count hne,insert_count hne,if_congr ho' rfl rfl,if_congr hi' rfl rfl]
      linarith only [hflow x]

private theorem tree_incoming {A : Arcs X} (ht : G.Tree A) (x : X) :
    (∑ e ∈ incoming G x, if e ∈ A then (1:ℝ) else 0) ≤ 1 := by
  have h : ((incoming G x).filter fun e => e ∈ A).card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨u,v⟩ hu ⟨w,z⟩ hw
    obtain ⟨hi,ha⟩ := mem_filter.mp hu
    obtain ⟨hj,hb⟩ := mem_filter.mp hw
    have hv : v = x := (mem_filter.mp hi).2
    have hz : z = x := (mem_filter.mp hj).2
    subst v z
    exact Prod.ext (ht.2.1 ha hb) rfl
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h

theorem integral_point (A : Arcs X) (ht : G.Tree A) (hs : G.Spans A) :
    ∃ a : Var X T → Bool, feasible G a ∧ ∀ e, a (none,e) = true ↔ e ∈ A := by
  choose B hsub _ hflow using fun t => flow_path G ht.1 (hs t)
  let a : Var X T → Bool := fun v => match v.1 with
    | none => decide (v.2 ∈ A)
    | some t => decide (v.2 ∈ B t)
  have sel (e : X × X) : a (none,e) = true ↔ e ∈ A := by simp [a]
  have flow (t : T) (e : X × X) : a (some t,e) = true ↔ e ∈ B t := by simp [a]
  refine ⟨a,?_,sel⟩
  rintro (_|⟨pos,v⟩|⟨t,e⟩|x|⟨pos,t,x⟩)
  · simp [affine,point]
  · cases pos <;> cases hv : a v <;> simp [affine,point,hv]
  · simp only [affine,point,sel,flow]
    by_cases h : e ∈ B t
    · simp [h,hsub t h]
    · simp [h]
      split <;> simp
  · simp only [affine,point,sel]
    exact sub_nonneg.mpr (tree_incoming G ht x)
  · simp only [affine,point,flow,hflow]
    cases pos <;> simp

theorem point_spans (a : Var X T → Bool) (ha : feasible G a) :
    G.Spans (G.arcs.filter fun e => a (none,e) = true) := by
  intro t
  let A := G.arcs.filter fun e => a (none,e) = true
  let f (e : X × X) := point a (some (some t,e))
  have pos (e) (_ : e ∈ G.arcs) : 0 ≤ f e := by
    simp only [f,point]
    split <;> norm_num
  have parent (v : X) (hne : v ≠ G.root)
      (h : v = G.term t ∨ ∃ e ∈ outgoing G v, a (some t,e) = true) :
      ∃ u, (u,v) ∈ A ∧ a (some t,(u,v)) = true := by
    have balance : 0 ≤ -((∑ e ∈ outgoing G v, f e) - (∑ e ∈ incoming G v, f e) -
        (if v = G.root then 1 else 0) + (if v = G.term t then 1 else 0)) :=
      ha (.inr (.inr (.inr (.inr (false,t,v)))))
    rw [ite_eq_right hne] at balance
    have hpos : 0 < ∑ e ∈ incoming G v, f e := by
      have hn (e) (he : e ∈ outgoing G v) : 0 ≤ f e := pos e (mem_filter.mp he).1
      rcases h with hterm | ⟨e,he,hae⟩
      · rw [ite_eq_left hterm] at balance
        linarith only [sum_nonneg hn,balance]
      · have h1 : f e = 1 := by simp [f,point,hae]
        split at balance <;> linarith only [single_le_sum hn he,h1,balance]
    by_contra! hnone
    apply hpos.ne'
    refine sum_eq_zero fun e he => ?_
    rcases e with ⟨u,w⟩
    obtain ⟨hg,hw⟩ := mem_filter.mp he
    change w = v at hw
    subst w
    have hflow : a (some t,(u,v)) ≠ true := by
      intro hh
      have hi := ha (.inr (.inr (.inl (t,(u,v)))))
      have hsel : a (none,(u,v)) = true := by
        by_contra hn
        norm_num [affine,point,hh,hn] at hi
      exact hnone u (mem_filter.mpr ⟨hg,hsel⟩) hh
    simp [f,point,hflow]
  have reaches (m : ℕ) (v : X) (hv : G.rank v < m)
      (h : v = G.term t ∨ ∃ e ∈ outgoing G v, a (some t,e) = true) : Reach G.root A v := by
    induction m generalizing v with
    | zero => omega
    | succ m ih =>
      by_cases he : v = G.root
      · rw [he]; exact .root
      obtain ⟨u,hu,hf⟩ := parent v he h
      have ha' : (u,v) ∈ G.arcs := (mem_filter.mp hu).1
      have hup := G.up (G.mem_arcs.mp ha')
      exact .step (ih u (by omega) (Or.inr ⟨(u,v),mem_filter.mpr ⟨ha',rfl⟩,hf⟩)) hu
  exact reaches _ _ (Nat.lt_succ_self _) (Or.inl rfl)

end DirectedSteiner.Lower.Flow

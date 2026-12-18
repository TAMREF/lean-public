import DirectedSteiner.Lower.WaitRows

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X Empty) (t : T ↪ X)

omit [Fintype X] in
private theorem wait_not_arc {u v : V G} (h : wait G u v) :
    (u,v) ≠ arc G (u.1,v.1) := by
  intro he
  have hu : u.2.val = G.rank u.1 := congrArg (fun e : V G × V G => e.1.2.val) he
  have hv : v.2.val = G.rank v.1 := congrArg (fun e : V G × V G => e.2.2.val) he
  rw [h.1] at hu
  have := h.2.2
  omega

omit [Fintype X] in
private theorem wait_eval {u v : V G} (h : wait G u v)
    (a : Option (Var X T) → ℝ) (i : Option T) :
    extendRow G t a (some (i,(u,v))) =
      if ∀ j, i = some j → u.1 = t j then a none else 0 := by
  rw [extendRow, ite_eq_right (wait_not_arc G h)]

private theorem sum_no_wait (v : V G) (a : Option (Var X T) → ℝ) (i : Option T)
    (P : V G × V G → V G) (Q : X × X → X)
    (hPQ : ∀ e, P (arc G e) = orig G (Q e)) :
    (∑ e ∈ ((network G t).arcs.filter (fun e => P e = v)).filter
      (fun e => ¬wait G e.1 e.2), extendRow G t a (some (i,e))) =
      if v = orig G v.1 then ∑ e ∈ G.arcs.filter (fun e => Q e = v.1),
        a (some (i,e)) else 0 := by
  let A := G.arcs.filter fun e => Q e = v.1
  let B := ((network G t).arcs.filter (fun e => P e = v)).filter (fun e => ¬wait G e.1 e.2)
  change (∑ e ∈ B, extendRow G t a (some (i,e))) = _
  have hB (e : V G × V G) (he : e ∈ B) : v = orig G v.1 ∧ e ∈ A.image (arc G) := by
    obtain ⟨hs,hn⟩ := mem_filter.mp he
    obtain ⟨hl,hp⟩ := mem_filter.mp hs
    obtain ⟨h₁,h₂,hg⟩ := (show _ ∨ wait G e.1 e.2 from
      (network G t).mem_arcs.mp hl).resolve_right hn
    have h : arc G (e.1.1,e.2.1) = e := Prod.ext h₁.symm h₂.symm
    have hq := (hPQ (e.1.1,e.2.1)).symm.trans ((congrArg P h).trans hp)
    have hf : Q (e.1.1,e.2.1) = v.1 := congrArg Prod.fst hq
    exact ⟨hq.symm.trans (congrArg (orig G) hf),mem_image.mpr ⟨_,mem_filter.mpr
      ⟨G.mem_arcs.mpr hg,hf⟩,h⟩⟩
  by_cases hv : v = orig G v.1
  · have eq : B = A.image (arc G) := by
      apply Subset.antisymm (fun e he => (hB e he).2)
      intro e he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      obtain ⟨hl,hq⟩ := mem_filter.mp hf
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(network G t).mem_arcs.mpr
        (Or.inl ⟨rfl,rfl,G.mem_arcs.mp hl⟩),?_⟩,?_⟩
      · exact (hPQ f).trans ((congrArg (orig G) hq).trans hv.symm)
      · intro h
        exact wait_not_arc G h rfl
    have hinj : Function.Injective (arc G) :=
      fun _ _ h => congrArg (fun e : V G × V G => (e.1.1,e.2.1)) h
    rw [ite_eq_left hv,eq,sum_image hinj.injOn]
    exact sum_congr rfl fun e _ => by simp [extendRow,arc,orig]
  have hnil : B = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => hv (hB e he).1
  rw [ite_eq_right hv,hnil,sum_empty]

set_option linter.unusedSectionVars false in
theorem sum_incoming (v : V G) (a : Option (Var X T) → ℝ) (i : Option T) :
    (∑ e ∈ incoming (network G t) v, extendRow G t a (some (i,e))) =
      (if v = orig G v.1 then ∑ e ∈ incoming G v.1, a (some (i,e)) else 0) +
      (if G.rank v.1 < v.2.val ∧ (∀ j, i = some j → v.1 = t j) then a none else 0) := by
  rw [← sum_filter_add_sum_filter_not _ (fun e => wait G e.1 e.2),add_comm]
  congr 1
  · refine Eq.trans ?_ (sum_no_wait G t v a i Prod.snd Prod.snd (fun _ => rfl))
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp [incoming]
  by_cases h : G.rank v.1 < v.2.val
  · let u : V G := (v.1,⟨v.2.val-1,by have := v.2.isLt; omega⟩)
    have hw : wait G u v := ⟨rfl,by change G.rank v.1 ≤ v.2.val - 1; omega,
      by change v.2.val = v.2.val - 1 + 1; omega⟩
    have hm : (u,v) ∈ (incoming (network G t) v).filter (fun e => wait G e.1 e.2) :=
      mem_filter.mpr ⟨by simp [incoming]; exact .inr hw,hw⟩
    rw [sum_eq_single_of_mem _ hm,wait_eval G t hw]
    · simp only [h,true_and,u]
    rintro ⟨x,y⟩ he hne
    obtain ⟨he,hxy⟩ := mem_filter.mp he
    have hy : y = v := by simp only [incoming,mem_filter] at he; exact he.2
    subst y
    have hx : x = u := Prod.ext hxy.1 (Fin.ext (show x.2.val = v.2.val - 1 by
      have : v.2.val = x.2.val + 1 := hxy.2.2
      omega))
    exact (hne (Prod.ext hx rfl)).elim
  rw [ite_eq_right (fun h' => h h'.1)]
  apply sum_eq_zero
  rintro ⟨x,y⟩ he
  obtain ⟨he,hxy⟩ := mem_filter.mp he
  have hy : y = v := by simp only [incoming,mem_filter] at he; exact he.2
  subst y
  have hxy' : wait G x v := hxy
  obtain ⟨hf,hr,hs⟩ := hxy'
  rw [hf] at hr
  omega

set_option linter.unusedSectionVars false in
theorem sum_outgoing (v : V G) (a : Option (Var X T) → ℝ) (i : Option T) :
    (∑ e ∈ outgoing (network G t) v, extendRow G t a (some (i,e))) =
      (if v = orig G v.1 then ∑ e ∈ outgoing G v.1, a (some (i,e)) else 0) +
      (if G.rank v.1 ≤ v.2.val ∧ v.2.val < G.height ∧
        (∀ j, i = some j → v.1 = t j) then a none else 0) := by
  rw [← sum_filter_add_sum_filter_not _ (fun e => wait G e.1 e.2),add_comm]
  congr 1
  · refine Eq.trans ?_ (sum_no_wait G t v a i Prod.fst Prod.fst (fun _ => rfl))
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp [outgoing]
  by_cases h : G.rank v.1 ≤ v.2.val ∧ v.2.val < G.height
  · let u : V G := (v.1,⟨v.2.val+1,Nat.succ_lt_succ h.2⟩)
    have hw : wait G v u := ⟨rfl,h.1,rfl⟩
    have hm : (v,u) ∈ (outgoing (network G t) v).filter (fun e => wait G e.1 e.2) :=
      mem_filter.mpr ⟨by simp [outgoing]; exact .inr hw,hw⟩
    rw [sum_eq_single_of_mem _ hm,wait_eval G t hw]
    · simp only [h.1,h.2,true_and]
    rintro ⟨x,y⟩ he hne
    obtain ⟨he,hxy⟩ := mem_filter.mp he
    have hx : x = v := by simp only [outgoing,mem_filter] at he; exact he.2
    subst x
    have hy : y = u := Prod.ext hxy.1.symm (Fin.ext hxy.2.2)
    exact (hne (Prod.ext rfl hy)).elim
  rw [ite_eq_right (fun h' => h ⟨h'.1,h'.2.1⟩)]
  apply sum_eq_zero
  rintro ⟨x,y⟩ he
  obtain ⟨he,hxy⟩ := mem_filter.mp he
  have hx : x = v := by simp only [outgoing,mem_filter] at he; exact he.2
  subst x
  have hxy' : wait G v y := hxy
  have := y.2.isLt
  have hs := hxy'.2.2
  exact (h ⟨hxy'.2.1,by omega⟩).elim

end DirectedSteiner.Lower.Flow.Early

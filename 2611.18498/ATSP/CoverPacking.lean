import ATSP.CoverCircuits
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type} (G : Network V A)

/-- The flow equation with one source and one sink. The endpoint terms
cancel when the two endpoints coincide. -/
def HasFlowValue [Fintype A] {R : Type*} [AddCommMonoid R]
    (x : A → R) (s t : V) (value : R) : Prop :=
  ∀ v, G.outdegree x v + (if v = t then value else 0) =
    G.indegree x v + (if v = s then value else 0)

/-- The feasibility form of the manuscript's max-flow/min-cut primitive. -/
def CoverMaxFlow : Prop :=
  ∀ {V A : Type} [Fintype V] [Fintype A] (G : Network V A) (x : A → ℚ)
    (s t : V) (value : ℚ), s ≠ t → 0 ≤ value → (∀ a, 0 ≤ x a) →
    (∀ S : Set V, s ∉ S → t ∈ S → value ≤ G.incoming x S) →
    ∃ f : A → ℚ, (∀ a, 0 ≤ f a ∧ f a ≤ x a) ∧ G.HasFlowValue f s t value

/-- Add one labelled return arc from the sink to the source. -/
private def withReturn (s t : V) : Network V (A ⊕ Unit) where
  tail := Sum.elim G.tail (fun _ => t)
  head := Sum.elim G.head (fun _ => s)

private theorem return_balanced [Fintype A] {F : A → ℕ} {s t : V} {n : ℕ}
    (hF : G.HasFlowValue F s t n) :
    (G.withReturn s t).Balanced (Sum.elim F (fun _ => n)) := by
  intro v
  have hv := hF v
  unfold indegree outdegree at *
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simpa [withReturn, eq_comm] using hv.symm

namespace Walk

theorem cut_at_arc {G : Network V A} {u v : V} (P : G.Walk u v) {a : A} (h : a ∈ P.arcs) :
    ∃ (pre : G.Walk u (G.tail a)) (post : G.Walk (G.head a) v),
      P.arcs = pre.arcs ++ a :: post.arcs ∧
        P.vertexList = pre.vertexList ++ post.vertexList := by
  induction P with
  | nil => simp [arcs] at h
  | cons b P ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.nil _, P, rfl, rfl⟩
    · obtain ⟨pre, post, heq, hv⟩ := ih h
      exact ⟨.cons b pre, post, by simp [arcs, heq], by simp [vertexList, hv]⟩

private theorem remove_return {s t u v : V} (P : (G.withReturn s t).Walk u v)
    (h : Sum.inr () ∉ P.arcs) :
    ∃ Q : G.Walk u v, Q.arcs.map Sum.inl = P.arcs := by
  induction P with
  | nil => exact ⟨.nil _, rfl⟩
  | cons a P ih =>
    rcases a with a | ⟨⟩
    · obtain ⟨Q, hQ⟩ := ih (fun hn => h (List.mem_cons_of_mem _ hn))
      refine ⟨.cons a Q, ?_⟩
      change Sum.inl a :: Q.arcs.map (Sum.inl : A → A ⊕ Unit) = Sum.inl a :: P.arcs
      rw [hQ]
    · exact (h List.mem_cons_self).elim

end Walk

/-- Integral path usage in a family with a common denominator. -/
noncomputable def pathUsage {s t : V} (Ps : List (G.Walk s t)) (a : A) : ℕ :=
  (Ps.map fun P => P.counts a).sum

private theorem count_one {E T : Type} {K : Network T E} {u v : T}
    (P : K.Walk u v) {e : E} (hs : P.arcs.Nodup) (hm : e ∈ P.arcs) :
    P.counts e = 1 := by
  classical
  unfold Walk.counts
  have hu := List.nodup_iff_count.mp hs e
  have hl := List.count_pos_iff.mpr hm
  omega

private theorem count_splice {E D T U : Type} {K : Network T E} {L : Network U D}
    {u v s t r q : T} {w y : U} (Q : L.Walk w y) (P : K.Walk u v)
    (pre : K.Walk s t) (post : K.Walk r q) (f : D → E) (hf : Function.Injective f)
    (skip : E) (d : D) (hskip : skip ≠ f d)
    (hP : P.arcs = pre.arcs ++ skip :: post.arcs)
    (hQ : Q.arcs.map f = post.arcs ++ pre.arcs) :
    Q.counts d = P.counts (f d) := by
  classical
  unfold Walk.counts
  have h := congrArg (fun ls : List E => ls.count (f d)) hQ
  rw [List.count_map_of_injective _ _ hf, List.count_append] at h
  rw [hP, List.count_append, List.count_cons]
  simp [hskip, h, Nat.add_comm]

private theorem extract_return_paths {s t : V} (Cs : List (G.withReturn s t).Circuit)
    (hn : ∀ P ∈ Cs, P.2.arcs.Nodup) :
    ∃ Ps : List (G.Walk s t),
      Ps.length = (Cs.map (fun P => P.counts (Sum.inr ()))).sum ∧
      ∀ a, G.pathUsage Ps a ≤ (Cs.map (fun P => P.counts (Sum.inl a))).sum := by
  induction Cs with
  | nil => exact ⟨[], rfl, fun _ => le_rfl⟩
  | cons C Cs ih =>
    have hs := hn C List.mem_cons_self
    obtain ⟨Ps, hlen, husage⟩ := ih (fun P hP => hn P (List.mem_cons_of_mem _ hP))
    by_cases hm : Sum.inr () ∈ C.2.arcs
    · obtain ⟨pre, post, heq, -⟩ := C.2.cut_at_arc hm
      have hnotPre : Sum.inr () ∉ pre.arcs := by
        have hh := hs
        rw [heq] at hh
        exact fun h => (List.nodup_append.mp hh).2.2 _ h _ List.mem_cons_self rfl
      have hnotPost : Sum.inr () ∉ post.arcs := by
        have hh := hs
        rw [heq] at hh
        exact (List.nodup_cons.mp (List.nodup_append.mp hh).2.1).1
      obtain ⟨Q, hQ⟩ := Walk.remove_return G (post.append pre) (by
        rw [Walk.arcs_append]
        exact fun h => (List.mem_append.mp h).elim hnotPost hnotPre)
      have hcount : C.counts (Sum.inr ()) = 1 := count_one C.2 hs hm
      refine ⟨Q :: Ps, by simp [hlen, hcount, Nat.add_comm], ?_⟩
      intro a
      have hcount' : Q.counts a = C.counts (.inl a) :=
        count_splice Q C.2 pre post Sum.inl (fun _ _ => Sum.inl.inj) _ _
          (by simp) heq (hQ.trans (Walk.arcs_append ..))
      change Q.counts a + G.pathUsage Ps a ≤
        C.counts (.inl a) + (Cs.map (fun P => P.counts (Sum.inl a))).sum
      rw [hcount']
      exact Nat.add_le_add_left (husage a) _
    · have hcount : C.counts (Sum.inr ()) = 0 :=
        Nat.eq_zero_of_not_pos fun hp => hm ((C.2.counts_pos _).1 hp)
      exact ⟨Ps, by simp [hlen, hcount], fun a => (husage a).trans (Nat.le_add_left ..)⟩

/-- Integral source-to-sink flow can be realized by that many paths.
Cycles not containing the return arc are discarded. -/
theorem integral_paths [Fintype V] [Fintype A] {F : A → ℕ} {s t : V} {n : ℕ}
    (hF : G.HasFlowValue F s t n) :
    ∃ Ps : List (G.Walk s t), Ps.length = n ∧ ∀ a, G.pathUsage Ps a ≤ F a := by
  let X : A ⊕ Unit → ℕ := Sum.elim F (fun _ => n)
  obtain ⟨Cs, hCs, hsimple⟩ :=
    (G.withReturn s t).integral_simple_circuit_decomposition X (G.return_balanced hF)
  obtain ⟨Ps, hlen, huse⟩ := G.extract_return_paths Cs hsimple
  have heval (a : A ⊕ Unit) : X a = (Cs.map fun P => P.counts a).sum := by
    rw [hCs]
    clear hCs hsimple hlen huse
    induction Cs with
    | nil => rfl
    | cons P Cs ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  exact ⟨Ps, hlen.trans (heval (.inr ())).symm, fun a => (huse a).trans_eq (heval (.inl a)).symm⟩

private theorem scaled_coordinate (q : ℚ) (hq : 0 ≤ q) (D : ℕ) (hD : q.den ∣ D) :
    ∃ n : ℕ, (n : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, rfl⟩ := hD
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  refine ⟨q.num.toNat * k, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul]
  have hn' : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [hn']
  have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  calc
    _ = (q.den : ℚ) * (k : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
      field_simp
    _ = _ := by rw [q.num_div_den]

private theorem scaled_flow [Fintype A] {f : A → ℚ} {F : A → ℕ} {r w : V}
    {t : ℚ} {D n : ℕ} (h : G.HasFlowValue f r w t)
    (hF : ∀ a, (F a : ℚ) = (D : ℚ) * f a) (hn : (n : ℚ) = (D : ℚ) * t) :
    G.HasFlowValue F r w n := by
  intro v
  have scale_sum (endpoint : A → V) :
      (↑(∑ a, if endpoint a = v then F a else 0) : ℚ) =
        (D : ℚ) * ∑ a, if endpoint a = v then f a else 0 := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpoint a = v <;> simp [ha, hF]
  have hcast (u : V) : ((if v = u then n else 0 : ℕ) : ℚ) =
      (D : ℚ) * (if v = u then t else 0) := by
    by_cases he : v = u <;> simp [he, hn]
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_add, indegree, outdegree, scale_sum, hcast, ← mul_add]
  exact congrArg ((D : ℚ) * ·) (h v)

theorem reversed_residual [Fintype A] {x f : A → ℚ} {s t : V} {n : ℚ}
    (hx : G.Balanced x) (hf : G.HasFlowValue f s t n) :
    G.HasFlowValue (fun a => x a - f a) t s n := by
  intro v
  have hs (endpoint : A → V) :
      (∑ a, if endpoint a = v then x a - f a else 0) =
        (∑ a, if endpoint a = v then x a else 0) - ∑ a, if endpoint a = v then f a else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpoint a = v <;> simp [ha]
  have hb := hx v
  have h := hf v
  unfold indegree outdegree at *
  rw [hs G.head, hs G.tail]
  linarith

theorem flow_cut_value [Fintype A] [Fintype V] {f : A → ℚ} {s t : V} {n : ℚ}
    (hf : G.HasFlowValue f s t n)
    {S : Set V} (hs : s ∉ S) (ht : t ∈ S) :
    G.incoming f S - G.incoming f Sᶜ = n := by
  have hc := G.cut_imbalance f S
  have himb (v : V) :
      G.indegree f v - G.outdegree f v =
        (if v = t then n else 0) - (if v = s then n else 0) := by
    linarith [hf v]
  simp_rw [himb] at hc
  have heq (v : V) :
      (if v ∈ S then (if v = t then n else 0) - (if v = s then n else 0) else 0) =
        if v = t then n else 0 := by
    by_cases hv : v = t
    · subst v
      have hne : t ≠ s := fun h => hs (h ▸ ht)
      simp [ht, hne]
    · by_cases hvs : v = s
      · subst v
        simp [hs, hv]
      · simp [hv, hvs]
  simp_rw [heq] at hc
  rw [Finset.sum_ite_eq'] at hc
  simp only [Finset.mem_univ, if_true] at hc
  exact hc

theorem flow_cut_ge [Fintype A] [Fintype V] {f : A → ℚ} {s t : V} {n : ℚ}
    (hf : G.HasFlowValue f s t n) (hpos : ∀ a, 0 ≤ f a)
    {S : Set V} (hs : s ∉ S) (ht : t ∈ S) :
    n ≤ G.incoming f S := by
  have hc := G.flow_cut_value hf hs ht
  have hout : 0 ≤ G.incoming f Sᶜ := by
    refine Finset.sum_nonneg fun a _ => ?_
    split <;> first | exact hpos _ | exact le_rfl
  linarith

/-- Every actual path has unit flow with its endpoint imbalance. -/
theorem Walk.rational_flowValue {G : Network V A} [Fintype A] {s t : V} (P : G.Walk s t) :
    G.HasFlowValue (fun a => (P.counts a : ℚ)) s t 1 := by
  intro v
  have hc (endpt : A → V) :
      (∑ a, if endpt a = v then (P.counts a : ℚ) else 0) =
        (↑(∑ a, if endpt a = v then P.counts a else 0) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpt a = v <;> simp [ha]
  have h (u : V) :
      ((if v = u then 1 else 0 : ℕ) : ℚ) = (if v = u then 1 else 0) := by
    by_cases he : v = u <;> simp [he]
  have hdeg := congrArg (fun n : ℕ => (n : ℚ)) (P.degree_identity v).symm
  simp only [Nat.cast_add, h] at hdeg
  unfold indegree outdegree at hdeg ⊢
  rw [hc G.head, hc G.tail]
  exact hdeg

private theorem simplify_paths {s t : V} (Ps : List (G.Walk s t)) :
    ∃ Qs : List (G.Walk s t), Qs.length = Ps.length ∧
      (∀ Q ∈ Qs, Q.vertexList.Nodup) ∧ ∀ a, G.pathUsage Qs a ≤ G.pathUsage Ps a := by
  induction Ps with
  | nil => exact ⟨[], rfl, by simp, fun _ => le_rfl⟩
  | cons P Ps ih =>
    obtain ⟨Q, hQ, hsub⟩ := P.simple_sublist
    obtain ⟨Qs, hlen, hQs, hle⟩ := ih
    refine ⟨Q :: Qs, by simp [hlen], ?_, ?_⟩
    · intro R hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hQ
      · exact hQs R hr
    · intro a
      change Q.counts a + G.pathUsage Qs a ≤ P.counts a + G.pathUsage Ps a
      refine add_le_add ?_ (hle a)
      classical
      unfold Walk.counts
      exact List.Sublist.count_le a hsub

/-- Express two half-unit flows using one denominator so that their
paths can be paired one-for-one at their labelled switches. -/
theorem half_flow_lists [Fintype V] [Fintype A] (f g : A → ℚ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    {r w : V} (hF : G.HasFlowValue f r w (1 / 2)) (hG : G.HasFlowValue g w r (1 / 2)) :
    ∃ (scale : ℕ) (forward : List (G.Walk r w)) (backward : List (G.Walk w r)),
      0 < scale ∧ forward.length = scale ∧ backward.length = scale ∧
      (∀ P ∈ forward, P.vertexList.Nodup) ∧ (∀ Q ∈ backward, Q.vertexList.Nodup) ∧
      (∀ a, (G.pathUsage forward a : ℚ) ≤ (2 * (scale : ℚ)) * f a) ∧
      (∀ a, (G.pathUsage backward a : ℚ) ≤ (2 * (scale : ℚ)) * g a) := by
  let scale := ∏ a, (f a).den * (g a).den
  have hs : 0 < scale := Finset.prod_pos fun a _ => Nat.mul_pos (f a).den_pos (g a).den_pos
  let D := 2 * scale
  have hdiv (a : A) : (f a).den * (g a).den ∣ D := by
    exact (Finset.dvd_prod_of_mem (fun b => (f b).den * (g b).den) (Finset.mem_univ a)).trans
      (dvd_mul_left _ _)
  choose F hFs using fun a => scaled_coordinate (f a) (hf a) D
    ((dvd_mul_right _ _).trans (hdiv a))
  choose Y hYs using fun a => scaled_coordinate (g a) (hg a) D
    ((dvd_mul_left _ _).trans (hdiv a))
  have hscale : (scale : ℚ) = (D : ℚ) * (1 / 2) := by simp [D]; ring
  obtain ⟨P₀, hp, hpuse⟩ := G.integral_paths (G.scaled_flow hF hFs hscale)
  obtain ⟨Q₀, hq, hquse⟩ := G.integral_paths (G.scaled_flow hG hYs hscale)
  obtain ⟨P, hp', hpSimple, hpLe⟩ := G.simplify_paths P₀
  obtain ⟨Q, hq', hqSimple, hqLe⟩ := G.simplify_paths Q₀
  refine ⟨scale, P, Q, hs, hp'.trans hp, hq'.trans hq, hpSimple, hqSimple, ?_, ?_⟩
  · intro a
    have hh : (G.pathUsage P a : ℚ) ≤ F a := by exact_mod_cast (hpLe a).trans (hpuse a)
    simpa [hFs, D] using hh
  · intro a
    have hh : (G.pathUsage Q a : ℚ) ≤ Y a := by exact_mod_cast (hqLe a).trans (hquse a)
    simpa [hYs, D] using hh

/-- The manuscript's half-unit hub packing. All walks are recorded as
pairs of directed paths, each of weight `1 / (2 * scale)`. The path
lists have the same length `scale`, so they can be paired in order.
The capacity bound covers both directions together. -/
theorem half_hub_paths [Fintype V] [Fintype A] (maxflow : CoverMaxFlow)
    (x : A → ℚ) (hx : G.Balanced x) (hpos : ∀ a, 0 ≤ x a)
    (r w : V) (hne : r ≠ w)
    (hcut : ∀ S : Set V, r ∉ S → w ∈ S → 1 / 2 ≤ G.incoming x S) :
    ∃ (scale : ℕ) (forward : List (G.Walk r w)) (backward : List (G.Walk w r)),
      0 < scale ∧ forward.length = scale ∧ backward.length = scale ∧
      (∀ P ∈ forward, P.vertexList.Nodup) ∧ (∀ Q ∈ backward, Q.vertexList.Nodup) ∧
      ∀ a, ((G.pathUsage forward a : ℕ) : ℚ) + (G.pathUsage backward a : ℚ) ≤
        (2 * (scale : ℚ)) * x a := by
  obtain ⟨f, hf, hF⟩ := maxflow G x r w (1 / 2) hne (by norm_num) hpos hcut
  let rem := fun a => x a - f a
  have hrem a : 0 ≤ rem a := sub_nonneg.mpr (hf a).2
  have hrev : G.HasFlowValue rem w r (1 / 2) := G.reversed_residual hx hF
  obtain ⟨g, hg, hG⟩ := maxflow G rem w r (1 / 2) hne.symm (by norm_num) hrem
    (fun _ hs ht => G.flow_cut_ge hrev hrem hs ht)
  obtain ⟨scale, P, Q, hs, hp, hq, hpSimple, hqSimple, hpLe, hqLe⟩ :=
    G.half_flow_lists f g (fun a => (hf a).1) (fun a => (hg a).1) hF hG
  refine ⟨scale, P, Q, hs, hp, hq, hpSimple, hqSimple, fun a => ?_⟩
  have hfg : f a + g a ≤ x a := by have h := (hg a).2; dsimp [rem] at h; linarith
  calc
    _ ≤ (2 * (scale : ℚ)) * f a + (2 * (scale : ℚ)) * g a := add_le_add (hpLe a) (hqLe a)
    _ = (2 * (scale : ℚ)) * (f a + g a) := (mul_add ..).symm
    _ ≤ (2 * (scale : ℚ)) * x a := mul_le_mul_of_nonneg_left hfg (by positivity)

end ATSP.Network

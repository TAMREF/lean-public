import ATSP.MinCutAtoms
import Mathlib.Data.Finset.Max

open scoped BigOperators
open Classical

namespace ATSP.Network

variable {V A : Type*} {G : Network V A} {u v : V}

namespace Walk

/-- The vertex sequence includes the endpoint. Repair paths have no
repeated vertices, whereas circuits may repeat their first vertex at
the end. -/
def vertexList : {u v : V} → G.Walk u v → List V
  | _, _, .nil u => [u]
  | _, _, .cons a P => G.tail a :: P.vertexList

theorem mem_vertexList (P : G.Walk u v) (w : V) :
    w ∈ P.vertexList ↔ w ∈ P.vertices := by
  induction P with
  | nil => simp [vertexList, vertices]
  | cons a P ih => simp [vertexList, vertices, ih]

private theorem suffix_from (P : G.Walk u v) {w : V} (hw : w ∈ P.vertices) :
    ∃ Q : G.Walk w v, Q.arcs <:+ P.arcs := by
  induction P with
  | nil =>
    have heq : w = _ := hw
    subst w
    exact ⟨.nil _, ⟨[], rfl⟩⟩
  | cons a P ih =>
    rcases hw with heq | hw
    · subst w
      exact ⟨.cons a P, ⟨[], rfl⟩⟩
    · obtain ⟨Q, hQ⟩ := ih hw
      exact ⟨Q, hQ.trans (List.suffix_cons a _)⟩

/-- Any supported walk has a vertex-simple replacement using only
allowed arcs. The argument also applies to nonnegative-cost shortest
paths used for a repair. -/
theorem exists_simple {allowed : A → Prop} (P : G.Walk u v)
    (hP : ∀ a ∈ P.arcs, allowed a) :
    ∃ Q : G.Walk u v, Q.vertexList.Nodup ∧ ∀ a ∈ Q.arcs, allowed a := by
  have smallest : ∃ n : ℕ, ∃ Q : G.Walk u v,
      Q.arcs.length = n ∧ ∀ a ∈ Q.arcs, allowed a :=
    ⟨P.arcs.length, P, rfl, hP⟩
  obtain ⟨Q, hlen, hQ⟩ := Nat.find_spec smallest
  have hmin (S : G.Walk u v) (hS : ∀ a ∈ S.arcs, allowed a) :
      Q.arcs.length ≤ S.arcs.length := by
    rw [hlen]
    exact Nat.find_min' smallest ⟨S, rfl, hS⟩
  refine ⟨Q, ?_, hQ⟩
  clear hlen smallest P hP
  induction Q with
  | nil => simp [vertexList]
  | cons a P ih =>
    have hP (b : A) (hb : b ∈ P.arcs) : allowed b := hQ b (List.mem_cons_of_mem _ hb)
    have hn : G.tail a ∉ P.vertexList := by
      intro hm
      obtain ⟨S, hS⟩ := suffix_from P ((P.mem_vertexList _).1 hm)
      have hle := hmin S (fun b hb => hP b (hS.sublist.subset hb))
      have hshort := hS.length_le
      change P.arcs.length + 1 ≤ S.arcs.length at hle
      omega
    apply List.nodup_cons.mpr ⟨hn, ?_⟩
    apply ih hP
    intro S hS
    have hle := hmin (.cons a S) (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hQ _ List.mem_cons_self
      · exact hS b hb)
    simpa [arcs] using hle

/-- Erase closed subwalks without increasing any labelled arc count. -/
theorem simple_sublist (P : G.Walk u v) :
    ∃ Q : G.Walk u v, Q.vertexList.Nodup ∧ List.Sublist Q.arcs P.arcs := by
  have hex : ∃ n : ℕ, ∃ Q : G.Walk u v, Q.arcs.length = n ∧ List.Sublist Q.arcs P.arcs :=
    ⟨P.arcs.length, P, rfl, List.Sublist.refl _⟩
  obtain ⟨Q, hlen, hsub⟩ := Nat.find_spec hex
  have hmin (S : G.Walk u v) (hs : List.Sublist S.arcs Q.arcs) : Q.arcs.length ≤ S.arcs.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨S, rfl, hs.trans hsub⟩
  refine ⟨Q, ?_, hsub⟩
  clear hlen hsub hex P
  induction Q with
  | nil => simp [vertexList]
  | cons a P ih =>
    have hn : G.tail a ∉ P.vertexList := by
      intro hm
      obtain ⟨S, hS⟩ := suffix_from P ((P.mem_vertexList _).1 hm)
      have hl := hmin S (hS.sublist.cons a)
      have hs := hS.length_le
      change P.arcs.length + 1 ≤ S.arcs.length at hl
      omega
    refine List.nodup_cons.mpr ⟨hn, ih ?_⟩
    intro S hs
    have hl := hmin (.cons a S) (hs.cons_cons a)
    simpa [arcs] using hl

theorem arcs_nodup (P : G.Walk u v) (h : P.vertexList.Nodup) : P.arcs.Nodup := by
  induction P with
  | nil => simp [arcs]
  | cons a P ih =>
    have hp := List.nodup_cons.mp h
    apply List.nodup_cons.mpr ⟨?_, ih hp.2⟩
    intro hm
    exact hp.1 ((P.mem_vertexList _).2 (P.endpoints_mem hm).1)

theorem no_arc_from_endpoint (P : G.Walk u v) (h : P.vertexList.Nodup) :
    ∀ a ∈ P.arcs, G.tail a ≠ v := by
  induction P with
  | nil => simp [arcs]
  | cons a P ih =>
    intro b hb
    have hp := List.nodup_cons.mp h
    rcases List.mem_cons.mp hb with rfl | hb
    · intro he
      exact hp.1 (he ▸ (P.mem_vertexList _).2 P.end_mem)
    · exact ih hp.2 b hb

end Walk

section Circuits

variable [Fintype V] [Fintype A] (G)

/-- The integral cover is carried by labelled closed walks. This gives
an actual decomposition, including parallel arc occurrences. -/
abbrev Circuit := Σ v : V, G.Walk v v

noncomputable def Circuit.counts {G : Network V A} (C : G.Circuit) : A → ℕ := C.2.counts

theorem cover_positive_arc_return {x : A → ℝ} (hx : ∀ a, 0 ≤ x a)
    (hbal : G.Balanced x) {a : A} (ha : 0 < x a) :
    G.directedReach (G.internalSupport x Set.univ) (G.head a) (G.tail a) := by
  let S := {v | G.directedReach (G.internalSupport x Set.univ) (G.head a) v}
  by_contra hn
  have he : G.enters S a := ⟨hn, .refl⟩
  have hi : 0 < G.incoming x S := by
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
    · split
      · exact hx b
      · exact le_rfl
    · rw [if_pos he]
      exact ha
  have ho : G.incoming x Sᶜ = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : G.enters Sᶜ b
    · rw [if_pos hb]
      apply le_antisymm _ (hx b)
      by_contra! hpos
      have hs : G.directedReach (G.internalSupport x Set.univ) (G.tail b) (G.head b) :=
        Relation.ReflTransGen.single ⟨b, G.internalSupport_pos.2 ⟨hpos, trivial, trivial⟩, rfl, rfl⟩
      have ht : G.tail b ∈ S := by simpa using hb.1
      exact hb.2 (ht.trans hs)
    · simp [hb]
  rw [G.cut_balance hbal S, ho] at hi
  exact (lt_irrefl _ hi)

/-- A positive arc of a balanced nonnegative flow lies on a circuit
with distinct arc labels, using only positive arcs. -/
theorem positive_circuit {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) (hbal : G.Balanced x)
    {a : A} (ha : 0 < x a) :
    ∃ C : G.Circuit, a ∈ C.2.arcs ∧ C.2.arcs.Nodup ∧ C.2.vertexList.tail.Nodup ∧
      ∀ b ∈ C.2.arcs, 0 < x b := by
  obtain ⟨P, hP⟩ := Walk.exists_of_directedReach (G.cover_positive_arc_return hx hbal ha)
  obtain ⟨Q, hQ, hpos⟩ := P.exists_simple (allowed := fun b => 0 < x b)
    (fun b hb => (G.internalSupport_pos.1 (hP b hb)).1)
  refine ⟨⟨G.tail a, .cons a Q⟩, List.mem_cons_self, ?_, hQ, ?_⟩
  · exact List.nodup_cons.mpr
      ⟨fun hb => Q.no_arc_from_endpoint hQ a hb rfl, Q.arcs_nodup hQ⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hpos b hb

omit [Fintype V] in
private theorem nat_balance_cast {F : A → ℕ} (hF : G.Balanced F) :
    G.Balanced (fun a => (F a : ℝ)) := by
  intro v
  have h (endpoint : A → V) : (∑ a, if endpoint a = v then (F a : ℝ) else 0) =
      (↑(∑ a, if endpoint a = v then F a else 0) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : endpoint a = v <;> simp [ha]
  exact (h G.head).trans (congrArg (fun n : ℕ => (n : ℝ)) (hF v) |>.trans (h G.tail).symm)

theorem integral_arc_return {F : A → ℕ} (hF : G.Balanced F) {a : A} (ha : 0 < F a) :
    G.directedReach F (G.head a) (G.tail a) := by
  have hp : 0 < (F a : ℝ) := by exact_mod_cast ha
  have hr := G.cover_positive_arc_return (fun b => Nat.cast_nonneg (F b)) (G.nat_balance_cast hF) hp
  exact Relation.ReflTransGen.mono (fun _ _ ⟨b, hb, ht, hh⟩ => by
    have hp' := (G.internalSupport_pos.1 hb).1
    exact ⟨b, by exact_mod_cast hp', ht, hh⟩) _ _ hr

/-- Decompose the rounded integral circulation before restoring the
auxiliary visits. The summands are actual closed walks with arc labels. -/
theorem integral_vertex_simple_circuit_decomposition (F : A → ℕ) (hF : G.Balanced F) :
    ∃ C : List G.Circuit, F = (C.map Circuit.counts).sum ∧
      ∀ P ∈ C, P.2.arcs ≠ [] ∧ P.2.arcs.Nodup ∧ P.2.vertexList.tail.Nodup := by
  induction F using (measure (fun F : A → ℕ => ∑ a, F a)).wf.induction with
  | h F ih =>
    by_cases hzero : ∀ a, F a = 0
    · exact ⟨[], funext hzero, by simp⟩
    · push Not at hzero
      obtain ⟨a, ha⟩ := hzero
      have hpos : 0 < (F a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
      obtain ⟨C, hCa, hCn, hCv, hCp⟩ :=
        G.positive_circuit (fun _ => Nat.cast_nonneg _) (G.nat_balance_cast hF) hpos
      have hle (b : A) : C.counts b ≤ F b := by
        by_cases hb : b ∈ C.2.arcs
        · have h₁ : C.counts b = 1 := by
            change C.2.counts b = 1
            unfold Walk.counts
            have hle := List.nodup_iff_count.mp hCn b
            have hp := List.count_pos_iff.mpr hb
            omega
          have h₂ : 0 < F b := by exact_mod_cast hCp b hb
          omega
        · rw [show C.counts b = 0 from Nat.eq_zero_of_not_pos (fun hp => hb ((C.2.counts_pos b).1 hp))]
          exact Nat.zero_le _
      let D := fun b => F b - C.counts b
      have hsplit : F = C.counts + D := funext fun b => by
        change F b = C.counts b + (F b - C.counts b)
        exact (Nat.add_sub_of_le (hle b)).symm
      have hb : G.Balanced D := by
        intro w
        have h := hF w
        rw [hsplit] at h
        have hC := C.2.balanced w
        have hdeg (endpoint : A → V) :
            (∑ b, if endpoint b = w then (C.counts + D) b else 0) =
              (∑ b, if endpoint b = w then C.counts b else 0) +
                ∑ b, if endpoint b = w then D b else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : endpoint b = w <;> simp [hb]
        unfold indegree outdegree at *
        rw [hdeg, hdeg] at h
        change (∑ b, if G.head b = w then C.counts b else 0) =
          ∑ b, if G.tail b = w then C.counts b else 0 at hC
        omega
      have hlt : (∑ b, D b) < ∑ b, F b := by
        apply Finset.sum_lt_sum (fun b _ => Nat.sub_le _ _)
        have hCa' : 0 < C.counts a := (C.2.counts_pos a).2 hCa
        exact ⟨a, Finset.mem_univ _, by change F a - C.counts a < F a; omega⟩
      obtain ⟨Cs, hCs, hsimple⟩ := ih D hlt hb
      refine ⟨C :: Cs, hsplit.trans (by rw [hCs]; rfl), ?_⟩
      intro P hP
      rcases List.mem_cons.mp hP with rfl | hP
      · exact ⟨(fun h => by rw [h] at hCa; cases hCa), hCn, hCv⟩
      · exact hsimple P hP

theorem integral_simple_circuit_decomposition (F : A → ℕ) (hF : G.Balanced F) :
    ∃ C : List G.Circuit, F = (C.map Circuit.counts).sum ∧
      ∀ P ∈ C, P.2.arcs.Nodup := by
  obtain ⟨C, hC, hsimple⟩ := G.integral_vertex_simple_circuit_decomposition F hF
  exact ⟨C, hC, fun P hP => (hsimple P hP).2.1⟩

theorem integral_circuit_decomposition (F : A → ℕ) (hF : G.Balanced F) :
    ∃ C : List G.Circuit, F = (C.map Circuit.counts).sum := by
  obtain ⟨C, hC, -⟩ := G.integral_simple_circuit_decomposition F hF
  exact ⟨C, hC⟩

end Circuits
end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A : Type} [Fintype A] (G : Network V A)

/-- Acyclicity of the positive arcs internal to a repair region. -/
def CoverAcyclic (p : A → ℚ) (W : Set V) : Prop :=
  ∀ a, 0 < p a → G.tail a ∈ W → G.head a ∈ W →
    ¬ G.directedReach (G.internalSupport (fun b => p b) W) (G.head a) (G.tail a)

/-- Cancel internal cycles without changing the boundary or any
divergence. This is used for the probe, the reoptimized upper flow,
and the final cancellation after redirection. -/
theorem cover_cancel_cycles (x : A → ℚ) (hx : ∀ a, 0 ≤ x a) (W : Set V) :
    ∃ p : A → ℚ, (∀ a, 0 ≤ p a ∧ p a ≤ x a) ∧
      (∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → p a = x a) ∧
      G.Balanced (fun a => x a - p a) ∧ G.CoverAcyclic p W := by
  let feasible (p : A → ℚ) := (∀ a, 0 ≤ p a ∧ p a ≤ x a) ∧
    (∀ a, ¬ (G.tail a ∈ W ∧ G.head a ∈ W) → p a = x a) ∧ G.Balanced (fun a => x a - p a)
  let support (p : A → ℚ) := Finset.univ.filter fun a => 0 < p a
  have hex : ∃ n, ∃ p, (support p).card = n ∧ feasible p :=
    ⟨(support x).card, x, rfl, fun a => ⟨hx a, le_rfl⟩, fun _ _ => rfl, by
      intro v
      simp [indegree, outdegree]⟩
  obtain ⟨p, hcard, hbox, hboundary, hbal⟩ := Nat.find_spec hex
  refine ⟨p, hbox, hboundary, hbal, ?_⟩
  intro a ha ht hh hreturn
  obtain ⟨P, hP⟩ := Walk.exists_of_directedReach hreturn
  let allowed (b : A) := 0 < p b ∧ G.tail b ∈ W ∧ G.head b ∈ W
  have hallowed (b : A) (hb : b ∈ P.arcs) : allowed b := by
    have hp := G.internalSupport_pos.1 (hP b hb)
    exact ⟨by exact_mod_cast hp.1, hp.2⟩
  obtain ⟨Q, hQ, hpos⟩ := P.exists_simple hallowed
  let C : G.Walk (G.tail a) (G.tail a) := .cons a Q
  have hCa : a ∈ C.arcs := List.mem_cons_self
  have hCn : C.arcs.Nodup := List.nodup_cons.mpr
    ⟨fun hm => Q.no_arc_from_endpoint hQ a hm rfl, Q.arcs_nodup hQ⟩
  have hCp (b : A) (hb : b ∈ C.arcs) : allowed b := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨ha, ht, hh⟩
    · exact hpos b hb
  have hne : C.arcs.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr hCa⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image C.arcs.toFinset p hne
  have hm : 0 < p e := (hCp e (List.mem_toFinset.mp he)).1
  let cut (b : A) : ℚ := p e * C.counts b
  let q (b : A) := p b - cut b
  have hcount (b : A) (hb : b ∈ C.arcs) : C.counts b = 1 := by
    have hu := List.nodup_iff_count.mp hCn b
    have hl := List.count_pos_iff.mpr hb
    unfold Walk.counts
    omega
  have hzero (b : A) (hb : b ∉ C.arcs) : cut b = 0 := by
    have hz := Nat.eq_zero_of_not_pos fun hp => hb ((C.counts_pos b).1 hp)
    simp [cut, hz]
  have hq (b : A) : 0 ≤ q b ∧ q b ≤ p b := by
    by_cases hb : b ∈ C.arcs
    · dsimp [q, cut]
      rw [hcount b hb, Nat.cast_one, mul_one]
      have hl := hmin b (List.mem_toFinset.mpr hb)
      exact ⟨sub_nonneg.mpr hl, sub_le_self _ hm.le⟩
    · rw [show q b = p b from by simp [q, hzero b hb]]
      exact ⟨(hbox b).1, le_rfl⟩
  have hcutBal : G.Balanced cut := by
    intro v
    have h (endpoint : A → V) :
        (∑ b, if endpoint b = v then cut b else 0) =
          p e * (↑(∑ b, if endpoint b = v then C.counts b else 0) : ℚ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : endpoint b = v <;> simp [hb, cut]
    unfold indegree outdegree
    rw [h G.head, h G.tail]
    congr 2
    exact C.balanced v
  have hbq : G.Balanced (fun b => x b - q b) := by
    intro v
    have heq : (fun b => x b - q b) = (fun b => (x b - p b) + cut b) := by
      funext b
      dsimp [q]
      ring
    rw [heq]
    have hs (endpoint : A → V) :
        (∑ b, if endpoint b = v then (x b - p b) + cut b else 0) =
          (∑ b, if endpoint b = v then x b - p b else 0) +
            ∑ b, if endpoint b = v then cut b else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : endpoint b = v <;> simp [hb]
    unfold indegree outdegree
    rw [hs G.head, hs G.tail]
    exact congrArg₂ (· + ·) (hbal v) (hcutBal v)
  have hfq : feasible q := ⟨fun b => ⟨(hq b).1, (hq b).2.trans (hbox b).2⟩, fun b hb => by
    have hnot : b ∉ C.arcs := fun h => hb (hCp b h).2
    simpa [q, hzero b hnot] using hboundary b hb, hbq⟩
  have hsub : support q ⊆ support p := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hb).2).trans_le (hq b).2⟩
  have hlt : (support q).card < (support p).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    have hm' : e ∈ support p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    have hpos' := (Finset.mem_filter.mp (heq.symm ▸ hm')).2
    change 0 < p e - p e * (C.counts e : ℚ) at hpos'
    simp [hcount e (List.mem_toFinset.mp he)] at hpos'
  rw [hcard] at hlt
  exact (not_lt_of_ge (Nat.find_min' hex ⟨q, rfl, hfq⟩)) hlt

end ATSP.Network

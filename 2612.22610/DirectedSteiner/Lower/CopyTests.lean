import DirectedSteiner.Lower.TestCalculus

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem guarded_tests {n : ℕ} {P : Prop} {Q : (I → ℝ) → Prop}
    (h : P → Tests n Q) : Tests n (fun w => P → Q w) := by
  by_cases hp : P
  · exact (h hp).imp le_rfl (fun _ _ hq _ => hq)
  · exact ⟨∅,by simp,by simp,fun _ _ _ hp' => (hp hp').elim⟩

private theorem load_tests {S : Shape} {C : I → Copy V} {x : I → Vector V}
    (h : ∀ i, (C i).Constraints G (x i) S) (l : ℕ) :
    Tests (Fintype.card V ^ 2) (fun w => l < S.levels → ∀ e ∈ G.arcs,
      ∑ p ∈ words V (l+1), (combo w C).flow p e ≤ 2 * (S.arity l : ℝ) * blend w x e) := by
  apply guarded_tests
  intro hl
  have ht := Tests.all G.arcs (fun e w =>
    mix w (fun i => ∑ p ∈ words V (l+1), (C i).flow p e) ≤
    mix w (fun i => 2 * (S.arity l : ℝ) * x i e))
    (fun e he => Tests.le _ _ (fun i => (h i).loads l hl e he))
  refine ht.imp (by rw [mul_one]; exact arc_count G) ?_
  intro w _ hw e he
  have ht' := hw e he
  simp only [combo,blend,mix,mul_sum] at ht' ⊢
  rw [sum_comm]
  exact ht'.trans_eq (sum_congr rfl (fun i _ => by ring))

private theorem prefix_tests {S : Shape} {C : I → Copy V} {x : I → Vector V}
    (h : ∀ i, (C i).Constraints G (x i) S) (p : List V) (hp : p.length ≤ S.levels) :
    Tests (rowSpace (Fintype.card V)) (fun w =>
      0 ≤ (combo w C).cap p ∧
      (∀ t, 0 ≤ (combo w C).mass p t ∧ (combo w C).mass p t ≤ (combo w C).cap p) ∧
      (p.length < S.levels → ∀ v, (combo w C).cap (v::p) ≤ (combo w C).cap p) ∧
      ((∃ l, l < S.levels ∧ p ∈ words V (l+1)) →
        G.Flow (fromEnd G.root p) (atEnd G.root p) ((combo w C).cap p) ((combo w C).flow p)) ∧
      (p.length < S.levels → ∀ e ∈ G.arcs, ∑ r ∈ words V (p.length+1), (combo w C).flow r e ≤
        2 * (S.arity p.length : ℝ) * blend w x e)) := by
  have cap := Tests.pos (fun i => (C i).cap p) (fun i => ((h i).rules.bounds p hp).1)
  have mass := Tests.all (univ : Finset V) (fun t w =>
      0 ≤ (combo w C).mass p t ∧ (combo w C).mass p t ≤ (combo w C).cap p) (n:=2)
    (fun t _ => (Tests.pos (fun i => (C i).mass p t) (fun i =>
      (((h i).rules.bounds p hp).2 t).1)).both
      (Tests.le (fun i => (C i).mass p t) (fun i => (C i).cap p)
        (fun i => (((h i).rules.bounds p hp).2 t).2)))
  have child : Tests (Fintype.card V)
      (fun w => p.length < S.levels → ∀ v, (combo w C).cap (v::p) ≤ (combo w C).cap p) := by
    apply guarded_tests
    intro hl
    have hh := Tests.all (univ : Finset V) (fun v w =>
      (combo w C).cap (v::p) ≤ (combo w C).cap p) (n:=1)
      (fun v _ => Tests.le (fun i => (C i).cap (v::p)) (fun i => (C i).cap p)
        (fun i => (h i).rules.child p hl v))
    exact hh.imp (by simp) (fun _ _ hw v => hw v (mem_univ _))
  have route : Tests (Fintype.card V ^ 2)
      (fun w => (∃ l, l < S.levels ∧ p ∈ words V (l+1)) →
        G.Flow (fromEnd G.root p) (atEnd G.root p) ((combo w C).cap p) ((combo w C).flow p)) := by
    apply guarded_tests
    rintro ⟨l,hl,hw⟩
    exact Tests.flow (z:=fun i => (C i).cap p) (y:=fun i => (C i).flow p)
      (fun i => (h i).routes l hl p hw)
  refine (cap.both (mass.both (child.both (route.both (load_tests h p.length))))).imp ?_ ?_
  · rw [card_univ,rowSpace]
    omega
  · intro w _ hw
    exact ⟨hw.1,fun t => hw.2.1 t (mem_univ _),hw.2.2⟩

theorem copy_tests {S : Shape} {C : I → Copy V} {x : I → Vector V}
    (h : ∀ i, (C i).Constraints G (x i) S) :
    Tests (rowSpace (Fintype.card V) * indices V S.levels)
      (fun w => (combo w C).Constraints G (blend w x) S) := by
  let D := (range (S.levels+1)).biUnion (words V)
  have hd (p : List V) : p ∈ D ↔ p.length ≤ S.levels := by
    simp [D,in_words]
  have hall := Tests.all D _ (fun p hp => prefix_tests h p ((hd p).mp hp))
  refine hall.imp ?_ ?_
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ card_biUnion_le
  intro w hw hrows
  have atPrefix (p : List V) (hp : p.length ≤ S.levels) := hrows p ((hd p).mpr hp)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp only [combo,fun i => (h i).rules.top,mix_const w hw]
  · intro t ht
    simp only [combo,fun i => (h i).rules.unit t ht,mix_const w hw]
  · intro p hp
    exact ⟨(atPrefix p hp).1,(atPrefix p hp).2.1⟩
  · intro p hp
    exact (atPrefix p hp.le).2.2.1 hp
  · intro p hp
    funext t
    simp only [combo,mix,Finset.sum_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [(h i).rules.add p hp,Finset.sum_apply,mul_sum]
  · intro p hp t
    by_cases ht : t = atEnd G.root p <;>
      simp [combo,fun i => (h i).rules.leaf p hp,ht,mix]
  · intro p hp t ht
    simp [combo,fun i => (h i).rules.labels p hp t ht,mix]
  · intro l hl p hp
    have he := in_words.mp hp
    exact (atPrefix p (by omega)).2.2.2.1 ⟨l,hl,hp⟩
  · intro l hl
    have he := (atPrefix (List.replicate l G.root) (by simp; omega)).2.2.2.2
    simpa only [List.length_replicate] using he (by simpa only [List.length_replicate] using hl)

end DirectedSteiner.Rounding.FiniteLP

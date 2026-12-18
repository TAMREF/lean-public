import DirectedSteiner.Counting.Product

/-! The witness subgraph uses one fixed truthful response per test.
Its final arcs are a product bijection. Each layer of payments costs one. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable (P : Protocol V Z W C B) (v : History V) (b : C → B)

def Honest := ∀ c, b c ∈ P.answers c ∧ P.Covers v c (b c)

def Follows (x y : Node V Z W C) :=
  ∃ z, P.Compatible v z ∧
    ((∃ i, x = parent (action z i (v i)) ∧ y = decideAt (action z i (v i))) ∨
     (∃ i, x = decideAt (action z i (v i)) ∧ y = next (action z i (v i)) (z i)) ∨
     (∃ c, x = finalAt z ∧ y = target (c,P.output c (b c) z)))

variable {P v b}

theorem follows_link (hb : ∀ c, b c ∈ P.answers c) {x y} (he : P.Follows v b x y) : P.Link x y := by
  rcases he with ⟨z,hz,⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨c,rfl,rfl⟩⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inl ⟨_,_,hz i,rfl,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_,c,_,hb c,rfl,rfl⟩))

theorem unique_prev (hb : P.Honest v b) {x x' y}
    (he : P.Follows v b x y) (he' : P.Follows v b x' y) : x = x' := by
  rcases he with ⟨z,hz,⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨c,rfl,rfl⟩⟩ <;>
    rcases he' with ⟨w,hw,⟨j,rfl,hj⟩|⟨j,rfl,hj⟩|⟨a,rfl,hj⟩⟩ <;> try cases hj
  · exact congrArg parent (Sum.inl.inj (Sum.inr.inj hj))
  · obtain ⟨hij,hp,_⟩ := next_same hj
    change i = j at hij
    subst j
    have he : restrictTo z i.val i.isLt.le = restrictTo w i.val i.isLt.le := state_inj hp
    rw [action,action,he]
  · have ht : (c,P.output c (b c) z) = (a,P.output a (b a) w) := by simpa [target] using hj
    have hca := (Prod.mk.inj ht).1
    subst a
    rw [output_injective (hb c).2 hz hw (Prod.mk.inj ht).2]

variable [Fintype W] [Fintype C] [Fintype Z] [∀ i, Fintype (V i)] {η₀ η₁ : ℝ}

def realize (P : Protocol V Z W C B) (v : History V) (b : C → B) : Finset (Edge V Z W C) :=
  univ.filter fun e => P.Follows v b e.1 e.2

@[simp] theorem mem_realize {x y} : (x,y) ∈ P.realize v b ↔ P.Follows v b x y := by
  simp [realize]

theorem realize_path {z} (hz : P.Compatible v z) (b : C → B) : P.Path (P.realize v b) z v := by
  intro i
  refine ⟨hz i, mem_realize.mpr ⟨z,hz,Or.inl ⟨i,rfl,rfl⟩⟩,?_⟩
  exact mem_realize.mpr ⟨z,hz,Or.inr (Or.inl ⟨i,rfl,(advance z i (v i)).symm⟩)⟩

theorem realize_spans (hb : P.Honest v b) : P.graph.Spans (P.realize v b) := by
  rintro ⟨c,t⟩
  obtain ⟨z,hz,rfl⟩ := output_surjective (hb c).2 t
  exact .step (realize_path hz b).reaches
    (mem_realize.mpr ⟨z,hz,Or.inr (Or.inr ⟨c,rfl,rfl⟩)⟩)

theorem realize_tree (hb : P.Honest v b) : P.graph.Tree (P.realize v b) := by
  refine ⟨fun _ _ h => follows_link (fun c => (hb c).1) (mem_realize.mp h),
    fun _ _ _ h h' => unique_prev hb (mem_realize.mp h) (mem_realize.mp h'),?_⟩
  intro x y he
  obtain ⟨z,hz,he'⟩ := mem_realize.mp he
  have q := realize_path hz b
  rcases he' with ⟨i,rfl,_⟩|⟨i,rfl,_⟩|⟨c,rfl,_⟩
  · exact q.at_row _ i.isLt.le
  · exact .step (q.at_row _ i.isLt.le) (q i).2.1
  · exact q.reaches

theorem realize_bill (H : P.Laws η₀ η₁) (v : History V) (b : C → B) :
    P.graph.cost (P.realize v b) = h * normalizer h W := by
  rw [← planted_bill H v]
  symm
  apply sum_subset
  · intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨z,hz,i,rfl⟩ := (planted_iff H).mp hd
    exact mem_realize.mpr ⟨z,hz,Or.inl ⟨i,rfl,rfl⟩⟩
  · rintro ⟨x,y⟩ he hn
    rcases mem_realize.mp he with ⟨z,hz,⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨c,rfl,rfl⟩⟩
    · exact (hn (mem_image.mpr ⟨_,(planted_iff H).mpr ⟨z,hz,i,rfl⟩,rfl⟩)).elim
    · exact price_odd i.val
    · change price h W (2*h) = 0
      rw [price,ite_eq_right (by omega)]

theorem complete (H : P.Laws η₀ η₁) (v : History V) (hv : P.witness v) :
    ∃ A, P.graph.Tree A ∧ P.graph.Spans A ∧ P.graph.cost A = h * normalizer h W ∧
      P.normalized A = h := by
  choose b hb hc using H.truthful v hv
  have ok : P.Honest v b := fun c => ⟨hb c,hc c⟩
  refine ⟨_,realize_tree ok,realize_spans ok,realize_bill H v b,?_⟩
  rw [normalized,realize_bill H,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr H.positive.ne')]

end DirectedSteiner.Protocol

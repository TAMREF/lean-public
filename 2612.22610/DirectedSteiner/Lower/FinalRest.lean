import DirectedSteiner.Lower.StageSpaces

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {L A : Type} [Fact p.Prime] {g : L → A → Bool}

private theorem encode_set (S : Low n d) :
    ∃ f : Fin d → Option (Fin n), ∀ i, i ∈ S.val ↔ ∃ j, f j = some i := by
  obtain ⟨e⟩ : Nonempty (S.val ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using S.property)
  refine ⟨fun j => if h : ∃ x, e x = j then some h.choose.val else none,?_⟩
  intro i
  constructor
  · intro hi
    let a : S.val := ⟨i,hi⟩
    have he : ∃ x, e x = e a := ⟨a,rfl⟩
    refine ⟨e a,?_⟩
    simp only [dite_eq_left he,e.injective he.choose_spec]
    rfl
  · rintro ⟨j,hj⟩
    dsimp only at hj
    split at hj
    · rename_i h
      exact (Option.some.inj hj) ▸ h.choose.property
    · cases hj

theorem final_rest {k : ℕ} (hk : k ≤ cutoff n) {f : Cube n × A → ZMod p}
    (hf : f ∈ rest n p g k) :
    ∃ C : A → Low n (cutoff n) → ZMod p, ∀ u a,
      f (u,a) = ∑ S, chi S.val u * C a S := by
  unfold rest at hf
  refine Submodule.span_induction (p:=fun f _ =>
    ∃ C : A → Low n (cutoff n) → ZMod p, ∀ u a,
      f (u,a) = ∑ S, chi S.val u * C a S) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S,hS,h,_,rfl⟩
    let T : Low n (cutoff n) := ⟨S,hS.trans hk⟩
    refine ⟨fun a U => if U = T then h a else 0,fun u a => ?_⟩
    simp [mul_ite,atom,T]
  · exact ⟨0,by intros; simp⟩
  · rintro f g _ _ ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,fun u a => ?_⟩
    simp only [Pi.add_apply,hC,hD,mul_add,sum_add_distrib]
  · rintro t f _ ⟨C,hC⟩
    refine ⟨t • C,fun u a => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,hC,mul_sum,mul_left_comm t]

theorem final_card (n : ℕ) :
    Fintype.card (Low n (cutoff n)) ≤ (n+1)^(cutoff n) := by
  choose f hf using fun S : Low n (cutoff n) => encode_set S
  have hinj : Function.Injective f := by
    intro S T h
    apply Subtype.ext
    ext i
    rw [hf S i,h,hf T i]
  simpa [Fintype.card_fun,Fintype.card_option] using Fintype.card_le_of_injective f hinj

end DirectedSteiner.Fixed.Odd.Construction

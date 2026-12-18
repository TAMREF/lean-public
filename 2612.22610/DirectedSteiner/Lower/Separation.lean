import DirectedSteiner.Lower.Circuits
import DirectedSteiner.Models.Sound
import DirectedSteiner.Models.Singleton

/-! Sections 15, 17 and 21. From the actual costs or availability of
spanning solutions to separation of the two families of circuit inputs. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

variable {I W : Type} [Fintype I] [Fintype W] {p d v N : ℕ}
    (S : Blocks I p d) (L : GGKS) (G : Circuit (S.Tuple N) W)
    (hd : 6 ≤ d) (hu : Fintype.card I ≤ v) (hv : L.threshold ≤ v) (hm : v ^ L.C ≤ N)

include hd hu hv hm

private theorem separation (hp : 0 < p) (ht : ∀ x, 0 < S.count x)
    (pos : ∀ x, G.accepts (S.positive x)) (neg : ∀ y, ¬ G.accepts (S.negative y)) :
    (v : ℝ) ^ (L.c * (d/3 : ℕ)) ≤ Fintype.card W := by
  let e := Fin.castLE hm
  have he : Function.Injective e := Fin.castLE_injective hm
  exact S.circuit L G hp hd ht hu hv rfl (fun _ => e)
    (fun y i => Function.extend e (y i) 0) (fun y i a => he.extend_apply _ _ a)
    pos (fun _ => neg _)

theorem singleton_circuit [NeZero N] (hp : 0 < p) {a : ℕ} {η : ℝ}
    (hη : η < 1) (hmargin : (a:ℝ) + 4 ≤ η * p)
    (hs : ∀ x, p ≤ S.count x + a)
    (yes : ∀ bad, (∃ D, Singleton.covers D ∧ Singleton.bill bad D ≤ p) → G.accepts bad)
    (no : ∀ bad, (∀ D, Singleton.covers D → (2-η)*p < Singleton.bill bad D) →
      ¬ G.accepts bad) :
    (v : ℝ) ^ (L.c * (d/3 : ℕ)) ≤ Fintype.card W := by
  have ha : a < p := by
    have h : (a:ℝ) < p := by
      linarith [mul_lt_mul_of_pos_right hη (Nat.cast_pos.mpr hp)]
    exact_mod_cast h
  have ht (x : Bits I) : 0 < S.count x := by
    have := hs x
    omega
  refine separation S L G hd hu hv hm hp ht (fun x => yes _ ?_) (fun y => no _ ?_)
  · refine ⟨_, Singleton.cover_assignment S.vars x, ?_⟩
    rw [Singleton.assignment_bill]
    change p + (violations (S.positive x) (S.history x)).card ≤ p
    rw [S.coherent, card_empty, add_zero]
  · intro D hc
    have hb : 2*p ≤ Singleton.bill (S.negative y) D + a := by
      apply Models.Singleton.singleton hc
      intro x
      have h := card_filter_add_card_filter_not (s := univ)
        (fun i => S.negative y i (S.history x i))
      rw [card_univ, Fintype.card_fin] at h
      have hh := hs (readTable x y)
      rw [← S.selected_count x y, violations] at hh
      change (univ.filter fun i => ¬ S.negative y i (S.history x i)).card ≤ a
      omega
    have hr : 2*(p:ℝ) ≤ Singleton.bill (S.negative y) D + (a:ℝ) := by exact_mod_cast hb
    linarith

variable {Z F C B : Type} [Fintype Z] [Fintype F] [Fintype C] [Nonempty C]
    {P : Protocol (S.Tuple N) Z F C B} {ε J m Γ ρ : ℝ}
    (H : P.Laws ε (1/J)) (hw : ∀ x, P.witness (S.history x))
    (ht : ∀ x, 0 < S.count x) (few : ∀ y, Few P (S.negative y) J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal p F C))

include H hw ht few hJ hk

theorem discount_circuit (htp : Truthful P) (hΓ : 1 ≤ Γ) (hpos : 0 ≤ m)
    (hgap : ρ*p < Γ*m / (1 + 3*Γ*m/J))
    (yes : ∀ bad, (∃ A, P.graph.Tree A ∧ P.graph.Spans A ∧ cost P bad Γ A ≤ p) →
      G.accepts bad)
    (no : ∀ bad, (∀ A, P.graph.Valid A → P.graph.Spans A → ρ*p < cost P bad Γ A) →
      ¬ G.accepts bad) :
    (v : ℝ) ^ (L.c * (d/3 : ℕ)) ≤ Fintype.card W := by
  refine separation S L G hd hu hv hm H.stages ht (fun x => yes _ ?_) (fun y => no _ ?_)
  · obtain ⟨A, htA, hsA, _, hc, _⟩ := tree H (hw x)
    exact ⟨A, htA, hsA, by simp [hc, S.coherent]⟩
  · intro A ok hs
    exact hgap.trans_le (sound_fraction H htp (few y) hJ hk hΓ hpos ok hs)

theorem availability_circuit (hpos : 0 < m) (hgap : ρ*p < J/3)
    (yes : ∀ bad, (∃ A, P.graph.Tree A ∧ P.graph.Spans A ∧ available bad A ∧
      P.normalized A ≤ p) → G.accepts bad)
    (no : ∀ bad, (∀ A, P.graph.Valid A → P.graph.Spans A → available bad A →
      ρ*p < P.normalized A) → ¬ G.accepts bad) :
    (v : ℝ) ^ (L.c * (d/3 : ℕ)) ≤ Fintype.card W := by
  refine separation S L G hd hu hv hm H.stages ht (fun x => yes _ ?_) (fun y => no _ ?_)
  · obtain ⟨A, htA, hsA, _, _, ha⟩ := tree H (hw x)
    obtain ⟨hA, hc⟩ := ha _ (S.coherent x)
    exact ⟨A, htA, hsA, hA, hc.le⟩
  · intro A ok hs ha
    exact hgap.trans_le (sound_available H (few y) hJ hk hpos ok hs ha)

end DirectedSteiner.Lower.Blocks

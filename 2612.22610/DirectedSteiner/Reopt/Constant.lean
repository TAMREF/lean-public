import DirectedSteiner.Reopt.CoverSound
import DirectedSteiner.Reopt.Footprint

/-! Constant increases. The only external premise is the set cover gap for the input language. The graph construction does not inspect the answer. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Cover
open Frame
variable {I S U : Type} {hit : S → U → Prop}

variable [Fintype S] [Fintype U] [Nonempty U]

theorem constant (Γ : ℕ) (hg : 2 ≤ Γ) (I : Type) [Fintype I] [Nonempty I]
    (hit : S → U → Prop) :
    let G := (laws I hit).instanceAt Γ
    G.tree.card < Γ*G.tree.card ∧
    ((∃ D, Covers hit D ∧ D.card ≤ Fintype.card I) → G.Value Γ G.tree.card) ∧
    ((∀ D, Covers hit D → (Γ+1)*Fintype.card I ≤ D.card) → G.Value Γ (Γ*G.tree.card)) := by
  refine ⟨Change.apart _ hg ((laws I hit).height_pos Γ),?_,?_⟩
  · rintro ⟨D,hd,hs⟩
    obtain ⟨F,hf⟩ := complete hit hd hs
    exact (laws I hit).yes (by omega) hf
  · intro hn
    apply (laws I hit).no le_rfl
    intro D hu
    obtain ⟨hc,hb⟩ := sound hu
    have h := (hn _ hc).trans hb
    rw [Nat.succ_mul] at h
    have := Fintype.card_pos (α:=I)
    omega

structure Input where
  s : ℕ
  m : ℕ
  u : ℕ
  hit : Fin (m+1) → Fin (u+1) → Prop

abbrev Input.Slots (J : Input) := Fin (J.s+1)
def Input.reduce (J : Input) (Γ : ℕ) := (laws J.Slots J.hit).instanceAt Γ

structure DinurSteurer {Z : Type} (Language : Z → Prop) (Γ : ℕ) where
  reduce : Z → Input
  yes : ∀ z, Language z → ∃ D, Covers (reduce z).hit D ∧ D.card ≤ (reduce z).s+1
  no : ∀ z, ¬Language z → ∀ D, Covers (reduce z).hit D → (Γ+1)*((reduce z).s+1) ≤ D.card

theorem reopt_constant {Z : Type} {Language : Z → Prop} {Γ : ℕ}
    (hg : 2 ≤ Γ) (ds : DinurSteurer Language Γ) (z : Z) :
    let G := (ds.reduce z).reduce Γ
    G.tree.card < Γ*G.tree.card ∧
    (Language z → G.Value Γ G.tree.card) ∧
    (¬Language z → G.Value Γ (Γ*G.tree.card)) := by
  obtain ⟨ha,hb,hc⟩ := constant Γ hg (ds.reduce z).Slots (ds.reduce z).hit
  simp only [Input.Slots,Fintype.card_fin] at hb hc
  exact ⟨ha,hb ∘ ds.yes z,hc ∘ ds.no z⟩

end Cover
end DirectedSteiner.Reopt

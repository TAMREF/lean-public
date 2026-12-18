import DirectedSteiner.Models.Exceptional

/-! Sections 15.3 and 16.1. Combine the two counts before fixing the
fraction of invalid decisions. The same estimate applies to both tests. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models
open Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
  {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)}
  {bad : Invalid V} {Γ J m η ζ : ℝ} [Fintype W] [Fintype C]
  [Fintype Z] [∀ i, Fintype (V i)]

theorem paid_penalty (H : P.Laws η (1/J))
    (bad : Invalid V) (A : Finset (Edge V Z W C)) :
    Γ * penalty bad A ≤ (normalizer h W:ℝ) * cost P bad Γ A := by
  have hp := (penalty_le bad A).trans
    ((Nat.le_add_right _ _).trans (charged H A))
  rw [cost,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr H.positive.ne')]
  have hc : (penalty bad A:ℝ) ≤ P.graph.cost A := by exact_mod_cast hp
  linarith

theorem charge (H : P.Laws η (1/J)) (hp : Truthful P) (few : Few P bad J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal h W C))
    (hΓ : 1 ≤ Γ) (hm : 0 ≤ m) (ok : P.graph.Valid A)
    (hs : P.graph.Spans A) (hu : UniqueParents A) :
    Γ * m * (1 - 3 * cost P bad Γ A / J) ≤ cost P bad Γ A := by
  let k := (Fintype.card (Terminal h W C):ℝ)
  have hk' : 0 < k := hJ.trans_le hk
  have hΓ' : 0 ≤ Γ := by linarith
  have hi := incidences hp hu (regular_path H ok hs hu bad m)
  have hb := exceptional_bound H few hJ hk hΓ ok
  have he : ((regular ok bad m).card:ℝ) + (exceptions ok bad m).card = k := by
    rw [← Nat.cast_add,regular,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have hreg : k * (1 - 3 * cost P bad Γ A / J) ≤ (regular ok bad m).card := by
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add',← sub_le_iff_le_add,
      le_div_iff₀ hJ,show k - (regular ok bad m).card = (exceptions ok bad m).card
        by linarith]
    unfold k
    linarith
  apply le_of_mul_le_mul_left _ hk'
  calc
    _ = Γ * (k * (1 - 3 * cost P bad Γ A / J) * m) := by ring
    _ ≤ Γ * ((regular ok bad m).card * m) := by gcongr
    _ ≤ Γ * ((Fintype.card C:ℝ) * Fintype.card W * penalty bad A) :=
      mul_le_mul_of_nonneg_left hi hΓ'
    _ = (Fintype.card C:ℝ) * Fintype.card W * (Γ * penalty bad A) := by ring
    _ ≤ (Fintype.card C:ℝ) * Fintype.card W * (normalizer h W * cost P bad Γ A) :=
      mul_le_mul_of_nonneg_left (paid_penalty H (Γ:=Γ) bad A) (by positivity)
    _ = _ := by unfold k; rw [term_factor H]; ring

/-- The exact intermediate denominator, for an arbitrary nonnegative
threshold m on the number of invalid decisions. -/
theorem sound_fraction (H : P.Laws η (1/J)) (hp : Truthful P) (few : Few P bad J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal h W C))
    (hΓ : 1 ≤ Γ) (hm : 0 ≤ m) (ok : P.graph.Valid A) (hs : P.graph.Spans A) :
    Γ * m / (1 + 3 * Γ * m / J) ≤ cost P bad Γ A := by
  obtain ⟨R,hsub,ht,hr⟩ := P.graph.prune ok
  apply le_trans _ (cost_mono _ _ hΓ hsub)
  have h := charge H hp few hJ hk hΓ hm ht.1 (fun t => (hr _).mpr (hs t)) ht.2.1
  have hΓ' : 0 < Γ := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_sub,mul_one,← mul_div_assoc] at h
  rw [mul_add,mul_one,← mul_div_assoc]
  linarith [show Γ * m * (3 * cost P bad Γ R) / J =
      cost P bad Γ R * (3 * Γ * m) / J by ring]

theorem sound_threshold (H : P.Laws η (1/J)) (hp : Truthful P) (few : Few P bad J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal h W C)) (hΓ : 1 ≤ Γ)
    (hm : 0 ≤ m) (hm' : m ≤ h) (hr : 3 * h * Γ ≤ ζ * J)
    (ok : P.graph.Valid A) (hs : P.graph.Spans A) :
    (m - ζ*h) * Γ ≤ cost P bad Γ A := by
  apply le_trans _ (sound_fraction H hp few hJ hk hΓ hm ok hs)
  have hΓ' : 0 < Γ := by linarith
  have hz : 0 ≤ ζ := nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ 3*h*Γ).trans hr) hJ
  have hratio : 3 * Γ * m / J ≤ ζ := by
    rw [div_le_iff₀ hJ]
    apply le_trans _ hr
    rw [mul_right_comm]
    gcongr
  have hstep : 1 + 3 * Γ * m / J ≤ 1 + ζ := by gcongr
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) hstep)
  rw [le_div_iff₀ (by positivity)]
  have hx : m - ζ*h ≤ (h:ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ ζ*Γ by positivity)]

/-- Proposition 'sound', price version. The hypothesis on J and Γ follows
from Γ ≤ √J and 3h/√J ≤ ζ. -/
theorem sound (H : P.Laws η (1/J)) (hp : Truthful P)
    (few : Few P bad J ((1-2*ζ)*h)) (hJ : 0 < J)
    (hk : J ≤ Fintype.card (Terminal h W C)) (hΓ : 2 ≤ Γ)
    (hz : 0 ≤ ζ) (hz' : 2*ζ ≤ 1) (hr : 3*h*Γ ≤ ζ*J)
    (ok : P.graph.Valid A) (hs : P.graph.Spans A) :
    (1-3*ζ)*h*Γ ≤ cost P bad Γ A := by
  rw [show (1-3*ζ)*(h:ℝ) = (1-2*ζ)*h - ζ*h by ring]
  exact sound_threshold H hp few hJ hk (by linarith) (by
    exact mul_nonneg (by linarith) (by positivity))
    (by nlinarith [mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) h)]) hr ok hs

/-- Section 16.1, checking every variable. Here m = (1-ζ)h and J = h^12. -/
theorem smallsave_sound (H : P.Laws η (1/((h:ℝ)^12))) (hp : Truthful P)
    (few : Few P bad ((h:ℝ)^12) ((1-ζ)*h))
    (hk : (h:ℝ)^12 ≤ Fintype.card (Terminal h W C)) (hΓ : 2 ≤ Γ)
    (hz : 0 ≤ ζ) (hz' : ζ ≤ 1) (hr : 3*h*Γ ≤ ζ*(h:ℝ)^12)
    (ok : P.graph.Valid A) (hs : P.graph.Spans A) :
    (1-2*ζ)*h*Γ ≤ cost P bad Γ A := by
  have hh := H.stages
  rw [show (1-2*ζ)*(h:ℝ) = (1-ζ)*h - ζ*h by ring]
  exact sound_threshold H hp few (by positivity) hk (by linarith)
    (mul_nonneg (sub_nonneg.mpr hz') (by positivity))
    (by nlinarith [mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) h)]) hr ok hs

variable [Nonempty C]

/-- Proposition 'sound', availability version. No truthful-prefix
assumption is needed when all invalid decisions have been removed. -/
theorem sound_available (H : P.Laws η (1/J)) (few : Few P bad J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal h W C))
    (hm : 0 < m) (ok : P.graph.Valid A) (hs : P.graph.Spans A) (ha : available bad A) :
    J / 3 ≤ P.normalized A := by
  obtain ⟨R,hsub,ht,hr⟩ := P.graph.prune ok
  have hspan : P.graph.Spans R := fun t => (hr _).mpr (hs t)
  have hall : exceptions ht.1 bad m = univ := by
    apply eq_univ_iff_forall.mpr
    intro t
    by_contra hn
    obtain ⟨z,v,b,hv,hb,_,hh⟩ := regular_path H ht.1 hspan ht.2.1 bad m t
      (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp (hm.trans_le hh))
    have hd : action z i (v i) ∈ penalized bad A :=
      mem_filter.mpr ⟨mem_decisions.mpr (hsub (hv i).2.1),(mem_filter.mp hi).2⟩
    rw [show penalized bad A = ∅ from ha] at hd
    exact notMem_empty _ hd
  have h := exceptional_bound H few hJ hk (le_refl (1:ℝ)) ht.1
  rw [hall,card_univ,cost,sub_self,zero_mul,add_zero,mul_assoc] at h
  have hv := le_of_mul_le_mul_left (show (Fintype.card (Terminal _ W C):ℝ) * J ≤
      Fintype.card (Terminal _ W C) * (3 * P.normalized R) by
    rw [mul_left_comm]; exact h) (Nat.cast_pos.mpr H.terminals)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3),mul_comm]
  exact hv.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (P.graph.monotone hsub)) (by positivity))
    (by norm_num))

end DirectedSteiner.Models

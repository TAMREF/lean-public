import DirectedSteiner.Models.Incidence

/-! Exceptional terminals for a *fixed input*. A global small-clear-mass
bound on all nonwitness histories is unnecessary. It suffices to bound the
clear responses on histories with too few invalid decisions. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models
open Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
  {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)}
  {bad : Invalid V} {Γ J m η : ℝ} [Fintype W] [Fintype C]

def Few (P : Protocol V Z W C B) (bad : Invalid V) (J m : ℝ) :=
  ∀ v, ((violations bad v).card : ℝ) < m →
    ∑ c, ((P.clear v c).card:ℝ) ≤ (Fintype.card C:ℝ) * (1/J)

variable [Fintype Z] [∀ i, Fintype (V i)]

def sparse (ok : P.graph.Valid A) (bad : Invalid V) (m : ℝ) :=
  (univ.filter (fun z : finals A => ((violations bad (reading ok z)).card:ℝ) < m)).biUnion
    (clearAt ok)

def exceptions (ok : P.graph.Valid A) (bad : Invalid V) (m : ℝ) :=
  sparse ok bad m ∪ P.flaggedSet A ∪ backups A

def regular (ok : P.graph.Valid A) (bad : Invalid V) (m : ℝ) :=
  univ \ exceptions ok bad m

theorem regular_path (H : P.Laws η (1/J)) (ok : P.graph.Valid A)
    (hs : P.graph.Spans A) (hu : UniqueParents A) (bad : Invalid V) (m : ℝ)
    (t : Terminal h W C) (ht : t ∈ regular ok bad m) :
    ∃ z v b, P.Path A z v ∧ b ∈ P.clear v t.1 ∧ t.2 = P.output t.1 b z ∧
      m ≤ (violations bad v).card := by
  obtain ⟨_,he⟩ := mem_sdiff.mp ht
  simp only [exceptions,mem_union,not_or] at he
  obtain ⟨hl,hb⟩ := he
  obtain ⟨hm,hf⟩ := hl
  have hu' : t ∈ unflaggedSet ok := by
    have hc := covered H ok hu (P.graph.mem_reached.mpr (hs t))
    simpa only [mem_union,iff_false_intro hb,iff_false_intro hf,or_false] using hc
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu'
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp hx
  obtain ⟨b,hclear,rfl⟩ := mem_image.mp hc
  refine ⟨x.val,reading ok x,b,reading_path ok x,hclear,rfl,le_of_not_gt ?_⟩
  intro hn
  exact hm (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hn⟩,hx⟩)

theorem sparse_bound (H : P.Laws η (1/J)) (few : Few P bad J m) (ok : P.graph.Valid A) :
    ((sparse ok bad m).card:ℝ) ≤
      (Fintype.card C:ℝ) * Fintype.card W * (1/J) * ordinary A := by
  let S := univ.filter (fun z : finals A => ((violations bad (reading ok z)).card:ℝ) < m)
  refine (union_bound S (clearAt ok)).trans ?_
  have hn := H.nonnegative₁
  calc
    _ ≤ ∑ _ ∈ S, (Fintype.card C:ℝ) * (1/J) := by
      apply sum_le_sum
      intro z hz
      refine (union_bound univ (fun c => (P.clear (reading ok z) c).image
        (fun b => (c,P.output c b z.val)))).trans ?_
      exact (sum_le_sum (fun _ _ => Nat.cast_le.mpr card_image_le)).trans
        (few (reading ok z) (mem_filter.mp hz).2)
    _ ≤ ∑ _ : finals A, (Fintype.card C:ℝ) * (1/J) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (finals A).card * ((Fintype.card C:ℝ) * (1/J)) := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ (Fintype.card W:ℝ) * ordinary A * ((Fintype.card C:ℝ) * (1/J)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast final_bound H ok) (by positivity)
    _ = _ := by ring

theorem base_le (H : P.Laws η (1/J)) (bad : Invalid V) (hΓ : 1 ≤ Γ)
    (A : Finset (Edge V Z W C)) :
    (P.graph.cost A:ℝ) ≤ (normalizer h W:ℝ) * cost P bad Γ A := by
  rw [cost,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr H.positive.ne')]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hΓ) (by positivity))

omit [Fintype Z] [∀ i, Fintype (V i)] in
theorem term_factor (H : P.Laws η (1/J)) :
    (Fintype.card (Terminal h W C):ℝ) =
      (Fintype.card C:ℝ) * Fintype.card W * normalizer h W := by
  rw [count_terminals,H.expand,Nat.cast_mul,Nat.cast_mul,mul_assoc]

/-- Private paths and the two classes of exceptional histories. -/
theorem exceptional_bound (H : P.Laws η (1/J)) (few : Few P bad J m)
    (hJ : 0 < J) (hk : J ≤ Fintype.card (Terminal h W C))
    (hΓ : 1 ≤ Γ) (ok : P.graph.Valid A) :
    ((exceptions ok bad m).card:ℝ) * J ≤
      3 * Fintype.card (Terminal h W C) * cost P bad Γ A := by
  have hc : (ordinary A:ℝ) + (backups A).card * (normalizer h W:ℝ) ≤
      (normalizer h W:ℝ) * cost P bad Γ A :=
    le_trans (by exact_mod_cast charged H A) (base_le H bad hΓ A)
  have h₁ := (le_add_of_nonneg_right (by positivity :
    (0:ℝ) ≤ (backups A).card * (normalizer h W:ℝ))).trans hc
  have h₂ := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (ordinary A))).trans hc
  let k : ℝ := Fintype.card (Terminal h W C)
  have hfirst : (Fintype.card C:ℝ) * Fintype.card W * (1/J) * ordinary A * J ≤
      k * cost P bad Γ A := by
    unfold k
    rw [term_factor H]
    calc
      _ = (Fintype.card C:ℝ) * Fintype.card W * (ordinary A:ℝ) := by field_simp
      _ ≤ _ := by rw [mul_assoc _ (normalizer h W:ℝ)]; gcongr
  have hlast : ((backups A).card:ℝ) * J ≤ k * cost P bad Γ A := by
    apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (backups A).card)).trans
    unfold k
    rw [term_factor H]
    calc
      _ = (Fintype.card C:ℝ) * Fintype.card W * ((backups A).card * (normalizer h W:ℝ)) :=
        by ring
      _ ≤ _ := by rw [mul_assoc _ (normalizer h W:ℝ)]; gcongr
  have hu : ((exceptions ok bad m).card:ℝ) ≤ (sparse ok bad m).card +
      ((P.flaggedSet A).card:ℝ) + (backups A).card := by
    exact_mod_cast (card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le (sparse ok bad m) (P.flaggedSet A)) (backups A).card)
  have hx := add_le_add (sparse_bound H few ok) (flagged_count H A)
  apply (mul_le_mul_of_nonneg_right (hu.trans (add_le_add_left hx _)) hJ.le).trans
  rw [add_mul,add_mul]
  change _ ≤ 3 * k * cost P bad Γ A
  linarith

end DirectedSteiner.Models

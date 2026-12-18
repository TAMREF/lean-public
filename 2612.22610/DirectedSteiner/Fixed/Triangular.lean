import DirectedSteiner.Fixed.Shift

/-! An evaluation times the monomials with distinct attainable
leading positions gives a linearly independent family. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian

variable {K : Type} [Field K] [Fintype K] {p q e : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

private theorem coord_injective : Function.Injective (@coord q) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun i : Key q => i.2) h)

private theorem form_below (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    {f : Form K q} (i j : Key q) (hmax : ∀ a ∈ f.support, wt a ≤ wt i)
    {w : ℕ} (h : wt i + wt j < w) :
    evaluate K q f * ev j ∈ below K q w := by
  have expand : evaluate K q f = ∑ a ∈ f.support, f a • ev a :=
    Finsupp.linearCombination_apply K f
  rw [expand,sum_mul]
  apply Submodule.sum_mem
  intro a ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (bounded_product hq hK a j
    ((Nat.add_le_add_right (hmax a ha) _).trans_lt h))

private theorem form_leading (hq : 2 ≤ q) (hK : Fintype.card K = q^2)
    {f : Form K q} (i j : Key q) (hi : i ∈ f.support)
    (hmax : ∀ a ∈ f.support, wt a ≤ wt i)
    (k : Box q) (hk : wt i + wt j = wt (coord k)) :
    evaluate K q f * ev j - f i • ev (coord k) ∈ below K q (wt (coord k)) := by
  have expand : evaluate K q f = ∑ a ∈ f.support, f a • ev a :=
    Finsupp.linearCombination_apply K f
  rw [expand,sum_mul,← add_sum_erase _ _ hi,add_sub_right_comm,
    smul_mul_assoc,← smul_sub]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (top_product hq hK i j k hk)
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨hne,has⟩ := mem_erase.mp ha
  have hlt : wt a < wt i := lt_of_le_of_ne (hmax a has) (fun h => hne (weight_inj h))
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (bounded_product hq hK a j
    ((Nat.add_lt_add_right hlt _).trans_eq hk))

theorem triangular [CharP K p] (hp : p.Prime) (hq : q = p^e) (he : 0 < e)
    (hK : Fintype.card K = q^2) {f : Form K q} (i : Key q) (hi : i ∈ f.support)
    (hmax : ∀ a ∈ f.support, wt a ≤ wt i) (A : Finset (Box q))
    (j : ↥A → Key q) (hj : ∀ k, wt i + wt (j k) = wt (coord k.val)) :
    LinearIndependent K (fun k : ↥A => evaluate K q f * ev (j k)) := by
  have hq2 : 2 ≤ q := hq.symm ▸ hp.two_le.trans (Nat.le_self_pow he.ne' p)
  apply linearIndependent_iff'.mpr
  intro s g hsum a ha
  by_contra hga
  let t := s.filter fun b => g b ≠ 0
  have ht : t.Nonempty := ⟨a,mem_filter.mpr ⟨ha,hga⟩⟩
  obtain ⟨k,hk,hgreatest⟩ := exists_max_image t (fun b => wt (coord b.val)) ht
  obtain ⟨hks,hgk⟩ := mem_filter.mp hk
  let B := below K q (wt (coord k.val))
  have hterm : g k • (evaluate K q f * ev (j k)) ∈ B := by
    rw [← add_sum_erase _ _ hks] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    apply B.neg_mem
    apply B.sum_mem
    intro b hb
    obtain ⟨hne,hbs⟩ := mem_erase.mp hb
    by_cases hgb : g b = 0
    · rw [hgb,zero_smul]
      exact B.zero_mem
    have hlt : wt (coord b.val) < wt (coord k.val) := by
      apply lt_of_le_of_ne (hgreatest b (mem_filter.mpr ⟨hbs,hgb⟩))
      exact fun h => hne (Subtype.ext (coord_injective (weight_inj h)))
    exact B.smul_mem _ (form_below hq2 hK i (j b) hmax ((hj b).trans_lt hlt))
  have htop : f i • ev (coord k.val) ∈ B := by
    have h := B.sub_mem ((B.smul_mem_iff hgk).mp hterm)
      (form_leading hq2 hK i (j k) hi hmax k.val (hj k))
    rwa [sub_sub_cancel] at h
  have hout : ev (coord k.val) ∉ B :=
    (independent hp hq he hK).notMem_span_image
      (s := {b | wt (coord b) < wt (coord k.val)}) (lt_irrefl (wt (coord k.val)))
  exact hout ((B.smul_mem_iff (Finsupp.mem_support_iff.mp hi)).mp htop)

end DirectedSteiner.Fixed.Hermitian

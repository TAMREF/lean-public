import ATSP.Transport

open scoped BigOperators

namespace ATSP

noncomputable section
open Classical

variable {V : Type*}

/-- Each member is a nonempty vertex set. Distinct intersecting members are nested. -/
def Laminar (family : Finset (Finset V)) : Prop :=
  (∀ L ∈ family, L.Nonempty) ∧
    ∀ L ∈ family, ∀ J ∈ family, Disjoint L J ∨ L ⊆ J ∨ J ⊆ L

def descendants (family : Finset (Finset V)) (W : Finset V) : Finset (Finset V) :=
  family.filter (· ⊂ W)

def missed (family : Finset (Finset V)) (W B : Finset V) : Finset (Finset V) :=
  (descendants family W).filter (Disjoint B)

def children (family : Finset (Finset V)) (W B : Finset V) : Finset (Finset V) :=
  (missed family W B).filter fun L => ∀ J ∈ missed family W B, ¬ L ⊂ J

def volume (family : Finset (Finset V)) (weight : Finset V → ℝ) (W : Finset V) : ℝ :=
  ∑ J ∈ descendants family W, weight J

def coverage (family : Finset (Finset V)) (weight : Finset V → ℝ) (W B : Finset V) : ℝ :=
  ∑ J ∈ (descendants family W).filter (fun J => ¬ Disjoint B J), weight J

theorem child_disjoint {family : Finset (Finset V)} (hf : Laminar family)
    {W B L J : Finset V} (hL : L ∈ children family W B) (hJ : J ∈ children family W B)
    (hne : L ≠ J) : Disjoint L J := by
  obtain ⟨hLm, hLmax⟩ := Finset.mem_filter.mp hL
  obtain ⟨hJm, hJmax⟩ := Finset.mem_filter.mp hJ
  have in_family {K : Finset V} (hK : K ∈ missed family W B) : K ∈ family :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).1
  rcases hf.2 L (in_family hLm) J (in_family hJm) with h | h | h
  · exact h
  · exact False.elim (hLmax J hJm (lt_of_le_of_ne h hne))
  · exact False.elim (hJmax L hLm (lt_of_le_of_ne h hne.symm))

/-- The missed descendants are partitioned by their maximal missed ancestor.
The weight convention can incorporate the factor two in `eq:laminar-partition`. -/
theorem laminar_partition {family : Finset (Finset V)} (hf : Laminar family)
    (weight : Finset V → ℝ) (W B : Finset V) :
    volume family weight W = coverage family weight W B +
      ∑ L ∈ children family W B, (weight L + volume family weight L) := by
  let block (L : Finset V) := family.filter (· ⊆ L)
  have hdisj : (↑(children family W B) : Set (Finset V)).PairwiseDisjoint block := by
    intro L hL J hJ hne
    apply Finset.disjoint_left.mpr
    intro K hKL hKJ
    obtain ⟨hK, hsubL⟩ := Finset.mem_filter.mp hKL
    have hsubJ := (Finset.mem_filter.mp hKJ).2
    obtain ⟨v, hv⟩ := hf.1 K hK
    exact Finset.disjoint_left.mp (child_disjoint hf hL hJ hne) (hsubL hv) (hsubJ hv)
  have hblocks : (children family W B).biUnion block = missed family W B := by
    ext K
    constructor
    · intro hK
      obtain ⟨L, hL, hKL⟩ := Finset.mem_biUnion.mp hK
      obtain ⟨hKf, hsub⟩ := Finset.mem_filter.mp hKL
      obtain ⟨hLd, hLmiss⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hL).1
      have hLW := (Finset.mem_filter.mp hLd).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hKf, lt_of_le_of_lt hsub hLW⟩, hLmiss.mono_right hsub⟩
    · intro hK
      let candidates := (missed family W B).filter (K ⊆ ·)
      have hne : candidates.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨hK, le_rfl⟩⟩
      obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
      obtain ⟨hLm, hsub⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr ⟨hLm, ?_⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).1, hsub⟩⟩
      intro J hJ hLJ
      exact (not_lt_of_ge (hmax J (Finset.mem_filter.mpr ⟨hJ, hsub.trans hLJ.le⟩)))
        (Finset.card_lt_card hLJ)
  have hblock (L : Finset V) (hL : L ∈ children family W B) :
      block L = insert L (descendants family L) := by
    have hLf : L ∈ family :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1
    ext K
    unfold descendants
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hK, hKL⟩
      rcases lt_or_eq_of_le hKL with h | h
      · exact Or.inr ⟨hK, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hK, hKL⟩)
      · exact ⟨hLf, le_rfl⟩
      · exact ⟨hK, hKL.le⟩
  have hfilter : (children family W B).biUnion block =
      (descendants family W).filter (Disjoint B) := hblocks
  unfold volume coverage
  rw [← Finset.sum_filter_not_add_sum_filter (descendants family W) (Disjoint B),
    ← hfilter, Finset.sum_biUnion hdisj]
  congr 1
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [hblock L hL, Finset.sum_insert]
  simp [descendants]

end
end ATSP

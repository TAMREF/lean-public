import DirectedSteiner.Fixed.Rectangle

/-! Count the leading positions reached by products. For a fixed positive
weight w at most one unreached position lies in each residue modulo w. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Hermitian

variable {q : ℕ}

def pivots (i : Key q) :=
  univ.filter fun k : Box q => ∃ j : Key q, wt i + wt j = wt (coord k)

set_option maxHeartbeats 2000000

private theorem closed (i k : Key q) : ∃ j : Key q, wt i + wt k = wt j := by
  by_cases h : i.2.val + k.2.val < q
  · exact ⟨(i.1+k.1,⟨_,h⟩), by simp only [wt]; ring⟩
  · let r := i.2.val+k.2.val-q
    have hr : r < q := by unfold r; omega
    have he : i.2.val+k.2.val = q+r := by unfold r; omega
    refine ⟨(i.1+k.1+(q+1),⟨r,hr⟩),?_⟩
    simp only [wt]
    linear_combination (q+1)*he

private theorem iterate (i k : Key q) (a : ℕ) :
    ∃ j : Key q, wt k + a * wt i = wt j := by
  induction a with
  | zero => exact ⟨k,by simp⟩
  | succ a ih =>
    obtain ⟨u,hu⟩ := ih
    rw [Nat.succ_mul,← add_assoc,hu]
    exact closed u i

private theorem residue (i : Key q) (a b : Box q) (hb : b ∉ pivots i)
    (he : wt (coord a) % wt i = wt (coord b) % wt i) :
    wt (coord b) ≤ wt (coord a) := by
  by_contra! h
  have hd : wt i ∣ wt (coord b) - wt (coord a) :=
    (Nat.modEq_iff_dvd' h.le).mp he
  obtain ⟨n,hn⟩ := hd
  cases n with
  | zero => simp at hn; omega
  | succ n =>
    rw [Nat.mul_succ,mul_comm (wt i) n] at hn
    obtain ⟨j,hj⟩ := iterate i (coord a) n
    exact hb (mem_filter.mpr ⟨mem_univ _,j,by omega⟩)

theorem pivot_count (i : Key q) : q^3 ≤ (pivots i).card + wt i := by
  have he : Fintype.card (Box q) = q^3 := by
    unfold Box; rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pow_succ q 2]
  have hh : ((pivots i)ᶜ).card ≤ wt i := by
    by_cases hw : wt i = 0
    · have hall : pivots i = univ := by
        apply eq_univ_iff_forall.mpr
        exact fun k => mem_filter.mpr ⟨mem_univ _,coord k,by rw [hw,zero_add]⟩
      simp [hall]
    rw [← card_range (wt i)]
    apply card_le_card_of_injOn (fun a : Box q => wt (coord a) % wt i)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    intro a ha b hb hab
    have h : coord a = coord b := weight_inj (le_antisymm
      (residue i b a (mem_compl.mp ha) hab.symm)
      (residue i a b (mem_compl.mp hb) hab))
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun z : Key q => z.2) h)
  rw [← he,← card_add_card_compl (pivots i)]
  exact Nat.add_le_add_left hh _

end DirectedSteiner.Fixed.Hermitian

import DirectedSteiner.Tradeoff.Tapes

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s : ℕ} (F : Formula s) (a : Formula.Assignment s) (k : ℕ)

def splice (b : Formula.Assignment s) : Formula.Assignment s :=
  fun i => if i.val < k then a i else b i

def satisfied (c : Fin s) :=
  ∃ j, (F.name ⟨c,j⟩).val < k ∧ a (F.name ⟨c,j⟩) = F.sign ⟨c,j⟩

def clause (c : Fin s) : Finset (Fin (3*s) × Bit) :=
  if satisfied F a k c then
    let i : Fin (3*s) := ⟨c.val,by omega⟩
    {(i,0),(i,1)}
  else
    (univ.filter fun j => k ≤ (F.name ⟨c,j⟩).val).image fun j => (F.name ⟨c,j⟩,F.sign ⟨c,j⟩)

def lit (c : Fin s) : Fin (clause F a k c).card ≃ ↥(clause F a k c) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

theorem residual_width (c : Fin s) : (clause F a k c).card ≤ 3 := by
  unfold clause
  split
  · dsimp
    exact (card_insert_le ..).trans (by simp)
  · exact card_image_le.trans ((card_filter_le ..).trans (by simpa using F.width c))

theorem residual_sat (b : Formula.Assignment s) (c : Fin s) :
    (∃ j, b (lit F a k c j).val.1 = (lit F a k c j).val.2) ↔
      ∃ j, splice a k b (F.name ⟨c,j⟩) = F.sign ⟨c,j⟩ := by
  rw [(lit F a k c).exists_congr_left]
  simp only [Equiv.apply_symm_apply]
  constructor
  · rintro ⟨⟨⟨i,v⟩,h⟩,hb⟩
    by_cases hs : satisfied F a k c
    · obtain ⟨j,hk,he⟩ := hs
      exact ⟨j,by rw [splice,ite_eq_left hk,he]⟩
    rw [clause,ite_eq_right hs] at h
    obtain ⟨j,hj,hv⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    exact ⟨j,by rw [splice,ite_eq_right (not_lt.mpr (mem_filter.mp hj).2)]; exact hb⟩
  · rintro ⟨j,hj⟩
    by_cases hs : satisfied F a k c
    · let i : Fin (3*s) := ⟨c.val,by omega⟩
      refine ⟨⟨(i,b i),?_⟩,rfl⟩
      have h01 : ∀ v : Bit, v = 0 ∨ v = 1 := by decide
      rw [clause,ite_eq_left hs]
      rcases h01 (b i) with h|h <;> rw [h] <;> simp [i]
    have hk : k ≤ (F.name ⟨c,j⟩).val := by
      by_contra! h
      exact hs ⟨j,h,by simpa [splice,h] using hj⟩
    refine ⟨⟨(F.name ⟨c,j⟩,F.sign ⟨c,j⟩),?_⟩,by simpa [splice,not_lt.mpr hk] using hj⟩
    rw [clause,ite_eq_right hs]
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

end DirectedSteiner.SAT.Decide

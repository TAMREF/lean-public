import DirectedSteiner.MasterCounting

/-! One independent encoding coordinate per query, including repeated
queries. Fiber sizes multiply even when several queries use the same map. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Copies


variable {I Z W : Type} [Fintype W]

theorem bijection [DecidableEq W] {D : Finset Z} {f : Z → W}
    (hd : D.card = Fintype.card W) (hf : (D.image f).card = Fintype.card W) :
    Set.BijOn f D Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _,injOn_of_card_image_eq (hf.trans hd.symm),?_⟩
  intro y _
  have he := eq_univ_of_card _ hf
  have hy : y ∈ D.image f := he.symm ▸ mem_univ y
  exact mem_image.mp hy

omit [Fintype W] in
theorem uniform [DecidableEq W] {D : Finset Z} {f : Z → W} {m : ℕ}
    (hc : ∀ y ∈ D.image f, (D.filter fun x => f x = y).card = m) :
    (D.image f).card * m = D.card := by
  calc
    _ = ∑ _ ∈ D.image f, m := by rw [sum_const,smul_eq_mul]
    _ = ∑ y ∈ D.image f, (D.filter fun x => f x = y).card :=
      sum_congr rfl (fun y hy => (hc y hy).symm)
    _ = _ := (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem f).symm

variable [Fintype I] [DecidableEq I]

def applyAll (f : I → Z → W) (z : I → Z) := fun i => f i (z i)

omit [Fintype W] in
theorem image_all [DecidableEq W] (D : I → Finset Z) (f : I → Z → W) :
    (Fintype.piFinset D).image (applyAll f) = Fintype.piFinset (fun i => (D i).image (f i)) := by
  ext w
  rw [mem_image,Fintype.mem_piFinset]
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    exact mem_image_of_mem (f i) (Fintype.mem_piFinset.mp hz i)
  · intro h
    choose z hz he using fun i => mem_image.mp (h i)
    exact ⟨z,Fintype.mem_piFinset.mpr hz,funext he⟩

theorem amplify [DecidableEq W] (D : I → Finset Z) (f : I → Z → W) (e : I → ℕ)
    (hi : ∀ i, ((D i).image (f i)).card * 2^(e i) = Fintype.card W) :
    ((Fintype.piFinset D).image (applyAll f)).card * 2 ^ (∑ i, e i) =
      Fintype.card (I → W) := by
  rw [image_all,Fintype.card_piFinset,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  simp only [hi,prod_const,card_univ,Fintype.card_fun]

def repeatCode (r : ℕ) (D : I → Finset Z) :=
  Fintype.piFinset fun p : I × Fin r => D p.1

def repeatMap (r : ℕ) (f : I → Z → W) := applyAll (fun p : I × Fin r => f p.1)

theorem size (r : ℕ) (D : I → Finset Z) (hd : ∀ i, (D i).card = Fintype.card W) :
    (repeatCode r D).card = Fintype.card (I × Fin r → W) := by
  simp [repeatCode,Fintype.card_piFinset,hd]

theorem repeat_image [DecidableEq W] (r : ℕ) (D : I → Finset Z) (f : I → Z → W) (e : I → ℕ)
    (hi : ∀ i, ((D i).image (f i)).card * 2^(e i) = Fintype.card W) :
    ((repeatCode r D).image (repeatMap r f)).card * 2^(r * ∑ i, e i) =
      Fintype.card (I × Fin r → W) := by
  have he : r * ∑ i, e i = ∑ p : I × Fin r, e p.1 := by
    rw [Fintype.sum_prod_type,mul_sum]
    simp
  rw [he]
  exact amplify _ _ _ fun p => hi p.1

omit [DecidableEq I] in
theorem errors (p : I → Prop) [DecidablePred p] :
    ∑ i, (if p i then 1 else 0 : ℕ) = (univ.filter p).card := by
  rw [← sum_filter]; simp

end DirectedSteiner.Copies

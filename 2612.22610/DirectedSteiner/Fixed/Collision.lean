import DirectedSteiner.Fixed.Projection
import DirectedSteiner.Fixed.Polynomial

/-! The selected coordinates depend on the pair of symbols, and are fixed
before counting queries. Their joint distribution is exactly uniform. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Code

variable {K : Type} [Field K] {d b w m : ℕ} (B : Code K (d*b) w m)

def rows (s : Finset (Fin m)) (c : Query K d w) (j : s) := B.point c j

theorem rows_bijective {s : Finset (Fin m)} (hb : Function.Bijective (B.readAt s)) :
    Function.Bijective (B.rows s) := by
  constructor
  · intro x y h
    funext i
    apply hb.1
    exact funext fun j => congrFun (congrFun h j) i
  · intro z
    choose c hc using fun i => hb.2 (fun j => z j i)
    exact ⟨c,funext fun j => funext fun i => congrFun (hc i) j⟩

variable [Fintype K]

def collisions (x y : Symbol K d b w) :=
  univ.filter fun c : Query K d w => B.answer c x = B.answer c y

theorem collision {x y : Symbol K d b w} (hne : x ≠ y) :
    ((B.collisions x y).card : ℝ) ≤ Fintype.card (Query K d w) *
      ((d*b:ℕ) / (Fintype.card K:ℝ))^w := by
  let z := x-y
  obtain ⟨v,hv⟩ : ∃ v, z v ≠ 0 := by
    by_contra! h
    exact hne (sub_eq_zero.mp (funext h))
  obtain ⟨s,hs,hn,hb⟩ := B.independent hv
  let p (j : s) := B.poly z j
  have hp (j : s) : p j ≠ 0 := by
    intro h
    have h' := B.coefficient z j v
    change (p j).coeff _ = _ at h'
    rw [h,AddMonoidAlgebra.coeff_zero,zero_apply] at h'
    exact hn j h'.symm
  have bij := B.rows_bijective hb
  have hs' : (B.collisions x y).image (B.rows s) ⊆
      Fintype.piFinset (fun j => SAT.zeros (p j)) := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    have hz : B.answer c z = 0 := by
      rw [show z = x-y by rfl,map_sub,(mem_filter.mp hc).2,sub_self]
    exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨mem_univ _,congrFun hz j.val⟩
  have h := card_le_card hs'
  rw [card_image_of_injective _ bij.1,Fintype.card_piFinset] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_prod,Fintype.card_congr (Equiv.ofBijective _ bij),Fintype.card_fun,
    Fintype.card_coe,hs,Nat.cast_pow,← mul_pow]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ =>
    SAT.sz (hp j) (B.degree z j))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_coe,hs]

theorem few (hq : 2*(d*b) ≤ Fintype.card K) {x y : Symbol K d b w} (hne : x ≠ y) :
    (∀ c (r : K), B.answer c (x + r • y) = B.answer c x + r • B.answer c y) ∧
    ((B.collisions x y).card : ℝ) ≤ Fintype.card (Query K d w) * (1/(2:ℝ)^w) ∧
    ∀ c a, a ∈ B.family (d*b+1) → a ≠ B.answer c x →
      3*m ≤ 4*(univ.filter (fun j => a j ≠ B.answer c x j)).card := by
  refine ⟨fun c r => by rw [map_add,map_smul],(B.collision hne).trans ?_,
    fun c _ h he => B.distance h (B.truthful x c) he⟩
  rw [← one_pow (M:=ℝ) w,← div_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hq

end DirectedSteiner.Fixed.Code

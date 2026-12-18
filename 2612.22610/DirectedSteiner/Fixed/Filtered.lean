import DirectedSteiner.Fixed.Distance

/-! Zeros from the growth of a multiplicative filtration. -/
noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed

set_option maxHeartbeats 4000000

variable {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {m : ℕ}
    (F : ℕ → Submodule K A) (E : A →ₐ[K] Vec K m) [∀ u, Module.Finite K (F u)]

private theorem growth {k u v : ℕ} (d : ℕ → ℕ) (hd : ∀ j, d j ≤ j+1)
    (h : ∀ j, v ≤ j → k+d j ≤ d (u+j)) : k ≤ u := by
  have steps (n : ℕ) : n*k ≤ d (n*u+v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Nat.succ_mul,add_comm (n*k),add_comm (n*u),add_assoc]
      exact (Nat.add_le_add_left ih _).trans (h _ (Nat.le_add_left ..))
  by_contra! hk
  have hn := ((Nat.mul_le_mul_left (v+2) (show u+1 ≤ k from hk)).trans
    (steps (v+2))).trans (hd _)
  rw [Nat.mul_add,Nat.mul_one] at hn
  omega

theorem evaluation_bound (hm : Monotone F)
    (hprod : ∀ {u v} {x y : A}, x ∈ F u → y ∈ F v → x*y ∈ F (u+v))
    (hd : ∀ u, Module.finrank K (F u) ≤ u+1)
    (hs : ∃ v, ∀ y, ∃ x ∈ F v, E x = y) {u : ℕ} {x : A} (hx : x ∈ F u) (hne : x ≠ 0) :
    (zeros (E x)).card ≤ u := by
  obtain ⟨v,hv⟩ := hs
  apply growth (v:=v) (fun j => Module.finrank K (F j)) hd
  intro j hj
  let Z := zeros (E x)
  let g : F (u+j) →ₗ[K] (↥Z → K) :=
    (LinearMap.funLeft K K Subtype.val).comp (E.toLinearMap.domRestrict (F (u+j)))
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a,ha,he⟩ := hv (Function.extend (@Subtype.val _ (· ∈ Z)) y 0)
    refine ⟨⟨a,hm (hj.trans (Nat.le_add_left ..)) ha⟩,?_⟩
    funext z
    change E a z.val = _
    rw [he]
    exact Subtype.val_injective.extend_apply _ _ z
  let f : F j →ₗ[K] F (u+j) :=
    ((LinearMap.mulLeft K x).domRestrict (F j)).codRestrict (F (u+j))
      (fun a => hprod hx a.property)
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (mul_right_injective₀ hne (congrArg Subtype.val he))
  have hsub : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext z
    change E (x * a.val) z.val = 0
    rw [map_mul,Pi.mul_apply,(mem_filter.mp z.property).2,zero_mul]
  have hdim := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hf] at hdim
  have hsum := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,Module.finrank_pi,Fintype.card_coe] at hsum
  exact (Nat.add_le_add_left hdim _).trans_eq hsum

theorem spaces_of_filtration {g : ℕ} (h1 : (1:A) ∈ F 0) (hm : Monotone F)
    (hprod : ∀ {u v} {x y : A}, x ∈ F u → y ∈ F v → x*y ∈ F (u+v))
    (hd : ∀ u, Module.finrank K (F u) ≤ u+1)
    (hs : ∃ v, ∀ y, ∃ x ∈ F v, E x = y)
    (hr : ∀ u, u+1 ≤ Module.finrank K (F u) + g) :
    Nonempty (Spaces K g m) := by
  refine ⟨{ F := A
            add := inferInstance
            modK := inferInstance
            pole := F
            finite := inferInstance
            rr := hr
            eval := E.toLinearMap
            constants := ⟨1,h1,E.map_one⟩
            nested := hm
            products := ?_
            divisor := fun {_ _} hx hn => evaluation_bound F E hm hprod hd hs hx hn }⟩
  rintro u v _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨x*y,hprod hx hy,E.map_mul x y⟩

end DirectedSteiner.Fixed

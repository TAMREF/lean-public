import DirectedSteiner.Counting.Theorem

/-! The one-stage example after Theorem 8.1. Both a witnessing and a
nonwitnessing choice exist. The latter realizes fraction 2/m − 1/m². -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Sharp
open Protocol
variable (m : ℕ) [NeZero m]

abbrev Choices (_ : Fin 1) := Bool

def pair (a : Bool) (x : Fin m) := (a,x)

def game : Protocol Choices (Bool × Fin m) (Fin m) (Fin m) Unit where
  codes _ a := univ.image (pair m a)
  answers _ := {()}
  read c _ _ z := if z.1 = true ∨ c = 0 then z.2 else 0
  witness v := v 0 = true
  flag c _ v := if v 0 = true ∨ c = 0 then none else some 0

def δ : ℝ := 1/(m:ℝ)

theorem balance : (m:ℝ)*δ m = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem allowed (v : History Choices) (i : Fin 1) (z : Bool × Fin m) :
    z ∈ (game m).codes i (v i) ↔ z.1 = v 0 := by
  have hi : i = 0 := Subsingleton.elim ..
  subst i
  rcases z with ⟨a,x⟩
  simp [game,pair]
  exact eq_comm

theorem laws (hm : 2 ≤ m) : (game m).Laws (δ m) (δ m) := by
  have hδ : 0 ≤ δ m := by unfold δ; positivity
  refine ⟨by decide,by simpa using hm,hδ,hδ,?_,?_,?_,?_,?_⟩
  · intro i a
    have hi : Function.Injective (pair m a) := fun _ _ h => (Prod.mk.inj h).2
    exact (card_image_of_injective _ hi).trans (card_univ)
  · intro v hv c
    change v 0 = true at hv
    refine ⟨(),mem_singleton_self _,fun i => ⟨fun _ _ => Set.mem_univ _,?_,?_⟩⟩
    · intro x hx y hy he
      have h₁ := ((allowed m v i x).mp hx).trans hv
      have h₂ := ((allowed m v i y).mp hy).trans hv
      exact Prod.ext (h₁.trans h₂.symm) (by simpa [game,h₁,h₂] using he)
    · intro y _
      exact ⟨(true,y),(allowed m v i _).mpr hv.symm,by simp [game]⟩
  · intro c b _ v w i he hf
    simpa only [game,he 0 (Fin.zero_le _)] using hf
  · intro v hv
    change ¬v 0 = true at hv
    have hc (c : Fin m) : (((game m).clear v c).card:ℝ) = if c = 0 then 1 else 0 := by
      by_cases he : c = 0 <;> simp [clear,game,hv,he]
    simp only [hc,Fintype.card_fin,balance]
    simp
  · intro v c i
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    rw [Fintype.card_fin,mul_comm,balance]
    by_cases he : v 0 = true ∨ c = 0
    · have h : (game m).bad v c 0 = ∅ := by simp [bad,game,he]
      simp [mass,keys,h]
    have h : (game m).bad v c 0 = {()} := by simp [bad,game,he]
    simp only [mass,keys,h,image_singleton,sum_singleton]
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro x hx y hy
    simp only [mem_image] at hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    have h₁ := (allowed m v 0 a).mp ha
    have h₂ := (allowed m v 0 b).mp hb
    simp [key,game,h₁,h₂,he]

def poor := (game m).realize (fun _ => false) (fun _ => ())

def many : Finset (Terminal 1 (Fin m) (Fin m)) := {0} ×ˢ univ
def few : Finset (Terminal 1 (Fin m) (Fin m)) := (univ.erase 0) ×ˢ {fun _ => 0}

theorem valid : (game m).graph.Valid (poor m) :=
  fun _ _ h => follows_link (fun _ => mem_singleton_self _) (mem_realize.mp h)

theorem reached : (game m).graph.reached (poor m) = many m ∪ few m := by
  ext ⟨c,w⟩
  rw [Layered.mem_reached]
  have he : (c,w) ∈ many m ∪ few m ↔ c = 0 ∨ w = (fun _ => 0) := by
    by_cases hc : c = 0 <;> simp [many,few,hc,Ne.symm,or_iff_right]
    exact eq_comm
  rw [he]
  constructor
  · intro hr
    change Reach origin (poor m) (target (c,w)) at hr
    obtain ⟨x,_,hx⟩ := hr.last (by intro h; cases h)
    rcases mem_realize.mp hx with ⟨z,hz,⟨_,_,e⟩|⟨_,_,e⟩|⟨a,_,e⟩⟩
    · cases e
    · cases e
    have h : (c,w) = (a,(game m).output a () z) := by simpa [target] using e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    by_cases hc : c = 0
    · exact Or.inl hc
    right
    funext i
    have h₁ : (z i).1 = false := (allowed m (fun _ => false) i (z i)).mp (hz i)
    simp [output,game,h₁,hc]
  · intro h
    let z (i : Fin 1) := (false,w i)
    have hz : (game m).Compatible (fun _ => false) z :=
      fun i => (allowed m (fun _ => false) i (z i)).mpr rfl
    have ho : w = (game m).output c () z := by
      funext i
      rcases h with rfl|rfl <;> simp [z,output,game]
    exact .step (realize_path hz (fun _ => ())).reaches
      (mem_realize.mpr ⟨z,hz,Or.inr (Or.inr ⟨c,rfl,congrArg (fun x => target (c,x)) ho⟩)⟩)

theorem sharpness (hm : 2 ≤ m) :
    (game m).Laws (δ m) (δ m) ∧ (game m).graph.Valid (poor m) ∧
    (game m).normalized (poor m) = 1 ∧
    (game m).graph.fraction (poor m) = 2*δ m - δ m^2 := by
  refine ⟨laws m hm,valid m,?_,?_⟩
  · rw [normalized,poor,realize_bill (laws m hm)]
    simp [normalizer]
  · have hd : Disjoint (many m) (few m) := by
      apply disjoint_left.mpr
      rintro ⟨c,t⟩ ha hb
      exact (mem_erase.mp (mem_product.mp hb).1).1 (mem_singleton.mp (mem_product.mp ha).1)
    rw [Layered.fraction,reached,card_union_of_disjoint hd,count_terminals]
    simp only [many,few,card_product,card_singleton,card_univ,Fintype.card_fun,Fintype.card_fin,
      one_mul,pow_one,card_erase_of_mem (mem_univ _),mul_one,Nat.cast_add,Nat.cast_sub
        (show 1 ≤ m by omega),Nat.cast_one,Nat.cast_mul,δ]
    field_simp
    ring

end DirectedSteiner.Sharp

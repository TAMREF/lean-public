import DirectedSteiner.Lower.ArcModel
import DirectedSteiner.Models.Expanded

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models.Singleton

variable {p : ℕ} {I X : Type} (s : Fin p → Finset I)
abbrev Site (s : Fin p → Finset I) (X : Type) := Option (Choice s X ⊕ Target s X)
abbrev Arc (s : Fin p → Finset I) (X : Type) := Site s X × Site s X

def buy {s : Fin p → Finset I} (y : Choice s X) : Arc s X := (none,some (.inl y))

def pairGraph (s : Fin p → Finset I) (X : Type) : Layered (Site s X) (Target s X) where
  root := none
  term := ⟨fun t => some (.inr t),fun _ _ h => Sum.inr.inj (Option.some.inj h)⟩
  height := 2
  rank
    | none => 0
    | some (.inl _) => 1
    | some (.inr _) => 2
  link
    | none, some (.inl _) => True
    | some (.inl y), some (.inr t) => serves y t
    | _,_ => False
  price i := if i = 0 then 1 else 0
  start := rfl
  finish _ := rfl
  last := by rintro (_|(_|_)) <;> simp
  up := by rintro (_|(_|_)) (_|(_|_)) h <;> first | rfl | contradiction

variable {s}
def purchases [Fintype X] (A : Finset (Arc s X)) :=
  univ.filter fun y : Choice s X => buy y ∈ A

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

variable [Fintype X]
omit [Fintype X] in
private theorem buy_inj : Function.Injective (buy (X:=X) (s:=s)) :=
  fun _ _ h => Sum.inl.inj (Option.some.inj (congrArg Prod.snd h))

private theorem purchases_mem {y : Choice s X} {A : Finset (Arc s X)} :
    y ∈ purchases A ↔ buy y ∈ A := by
  simp [purchases]

theorem pair_cover {A : Finset (Arc s X)} (ho : (pairGraph s X).Valid A)
    (hs : (pairGraph s X).Spans A) : covers (purchases A) := by
  intro t
  obtain ⟨v,hv,he⟩ := (hs t).last (by simp [pairGraph])
  have hl := ho he
  rcases v with _|⟨y|t'⟩ <;> try contradiction
  obtain ⟨u,_,he'⟩ := hv.last (by simp [pairGraph])
  have hu := ho he'
  rcases u with _|⟨z|w⟩ <;> try contradiction
  exact ⟨y,purchases_mem.mpr he',hl⟩

theorem pair_price {A : Finset (Arc s X)} (ho : (pairGraph s X).Valid A) :
    (pairGraph s X).cost A = (purchases A).card := by
  let G := pairGraph s X
  have eq : (purchases A).image buy = A.filter (fun e => G.rank e.1 = 0) := by
    ext e
    constructor
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨purchases_mem.mp hy,rfl⟩
    · intro he
      obtain ⟨hA,hzero⟩ := mem_filter.mp he
      have hl := ho hA
      rcases e with ⟨(_|(_|_)),(_|(y|t))⟩ <;> try contradiction
      exact mem_image.mpr ⟨y,purchases_mem.mpr hA,rfl⟩
  rw [← card_image_of_injective _ buy_inj,eq,card_filter]
  exact sum_congr rfl (fun _ _ => rfl)

theorem pair_solution (x : I → X) :
    ∃ A, (pairGraph s X).Valid A ∧ (pairGraph s X).Spans A ∧
      purchases A = assignment s x ∧ (pairGraph s X).cost A = p := by
  let R := assignment s x
  let B := (R ×ˢ (univ : Finset (Target s X))).filter fun e => serves e.1 e.2
  let link : Choice s X × Target s X → Arc s X :=
    fun z => (some (.inl z.1),some (.inr z.2))
  let A := R.image buy ∪ B.image link
  have ok : (pairGraph s X).Valid A := by
    intro u v h
    rcases mem_union.mp h with h|h
    · obtain ⟨y,_,he⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact True.intro
    · obtain ⟨e,he,hf⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
      exact (mem_filter.mp he).2
  have picked : purchases A = R := by
    ext y
    rw [purchases_mem,show A = _ from (rfl : A = R.image buy ∪ B.image link),mem_union]
    simp [mem_image,link,buy]
  refine ⟨A,ok,?_,picked,?_⟩
  · intro t
    obtain ⟨y,hy,hs⟩ := cover_assignment s x t
    have he : (y,t) ∈ B := mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_univ _⟩,hs⟩
    exact .step (.step .root (mem_union_left _ (mem_image_of_mem buy hy)))
      (mem_union_right _ (mem_image_of_mem link he))
  · have hi : Function.Injective (pick s x) := fun _ _ he => congrArg Sigma.fst he
    rw [pair_price ok,picked]
    simp [R,assignment,card_image_of_injective _ hi]

end DirectedSteiner.Models.Singleton

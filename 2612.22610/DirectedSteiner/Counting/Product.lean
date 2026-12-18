import DirectedSteiner.Counting.Sound

/-! The product of all local encoding sets, with its projection to
the decisions in any one layer. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable (P : Protocol V Z W C B) (v : History V)

def leaves := Fintype.piFinset fun i => P.codes i (v i)

def prefixes (i : Fin h) :=
  Fintype.piFinset fun j : Fin i.val => P.codes (j.castLE i.isLt.le) (v (j.castLE i.isLt.le))

def layerChoices (i : Fin h) : Finset (Decision V Z) :=
  (P.prefixes v i).image fun x => ⟨i,x,v i⟩

def planted := univ.biUnion (P.layerChoices v)

variable {P v} {η₀ η₁ : ℝ}

@[simp] theorem mem_leaves {z : Fin h → Z} : z ∈ P.leaves v ↔ P.Compatible v z :=
  Fintype.mem_piFinset

theorem in_layer {z : Fin h → Z} (hz : P.Compatible v z) (i : Fin h) :
    action z i (v i) ∈ P.layerChoices v i := by
  refine mem_image.mpr ⟨restrictTo z _ i.isLt.le,Fintype.mem_piFinset.mpr (fun j => ?_),rfl⟩
  exact hz _

theorem layer_index {i : Fin h} {d : Decision V Z} (hd : d ∈ P.layerChoices v i) : d.1 = i := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hd
  rfl

theorem planted_disjoint (P : Protocol V Z W C B) (v : History V) :
    (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint (P.layerChoices v) := by
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hd he => hij ((layer_index hd).symm.trans (layer_index he))

theorem output_injective {c : C} {b : B} (hc : P.Covers v c b) {z y : Fin h → Z}
    (hz : P.Compatible v z) (hy : P.Compatible v y) (he : P.output c b z = P.output c b y) :
    z = y := by
  funext i
  exact (hc i).injOn (hz i) (hy i) (congrFun he i)

theorem output_surjective {c : C} {b : B} (hc : P.Covers v c b) (t : Fin h → W) :
    ∃ z, P.Compatible v z ∧ P.output c b z = t := by
  have hx (i : Fin h) : ∃ a ∈ P.codes i (v i), P.read c b i a = t i :=
    (hc i).surjOn (Set.mem_univ (t i))
  choose z hz he using hx
  exact ⟨z,hz,funext he⟩

variable [Fintype W] [Fintype C]

theorem product_card (H : P.Laws η₀ η₁) (v : History V) :
    (P.leaves v).card = Fintype.card W ^ h := by
  simp only [leaves,Fintype.card_piFinset,H.size,prod_const,card_univ,Fintype.card_fin]

theorem layer_card (H : P.Laws η₀ η₁) (v : History V) (i : Fin h) :
    (P.layerChoices v i).card = Fintype.card W ^ i.val := by
  have inj : Function.Injective (fun x : Fin i.val → Z => (⟨i,x,v i⟩ : Decision V Z)) := by
    intro x y he
    simpa using he
  rw [layerChoices,card_image_of_injective _ inj]
  simp only [prefixes,Fintype.card_piFinset,H.size,prod_const,card_univ,Fintype.card_fin]

theorem planted_iff (H : P.Laws η₀ η₁) {d : Decision V Z} :
    d ∈ P.planted v ↔ ∃ z, P.Compatible v z ∧ ∃ i, action z i (v i) = d := by
  constructor
  · intro hd
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hd
    obtain ⟨x,hword,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz⟩ := card_pos.mp ((pow_pos H.pos h).trans_eq (product_card H v).symm)
    let y (j : Fin h) := if hj : j.val < i.val then x ⟨j.val,hj⟩ else z j
    refine ⟨y,?_,i,?_⟩
    · intro j
      unfold y
      split
      · rename_i hj
        exact Fintype.mem_piFinset.mp hword (⟨j.val,hj⟩ : Fin i.val)
      · exact (mem_leaves.mp hz) j
    · have he : restrictTo y i.val i.isLt.le = x := by
        funext j
        exact dite_eq_left j.isLt
      simp only [action,he]
  · rintro ⟨z,hz,i,rfl⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,in_layer hz i⟩

theorem layer_price (H : P.Laws η₀ η₁) (v : History V) (i : Fin h) :
    ∑ d ∈ P.layerChoices v i, fee W d.1 = normalizer h W := by
  calc
    _ = ∑ _ ∈ P.layerChoices v i, fee W i := sum_congr rfl (fun _ hd => by rw [layer_index hd])
    _ = _ := by
      rw [sum_const,smul_eq_mul,layer_card H,fee,← pow_add,normalizer,
        Nat.add_sub_of_le (show i.val ≤ h-1 by omega)]

theorem planted_bill (H : P.Laws η₀ η₁) (v : History V) :
    P.graph.cost ((P.planted v).image paid) = h * normalizer h W := by
  rw [bill_paid,planted,sum_biUnion (P.planted_disjoint v)]
  simp only [layer_price H,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end DirectedSteiner.Protocol

import DirectedSteiner.Encoding.Detector

/-! Each coordinate is a subset of a prescribed size. The scalar
product counts subsets of the set difference, grouped by size. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Encoding


abbrev Universe (a : ℕ) := Fin a × Fin a
abbrev Index (a : ℕ) := Fin a → Fin a
abbrev Chunk (a P : ℕ) := Σ j : Fin P, ↥(univ.powersetCard j.val : Finset (Finset (Universe a)))

variable {a P : ℕ}

def graph (x : Index a) := univ.image fun i => (i,x i)

theorem graph_card (x : Index a) : (graph x).card = a := by
  have hi : Function.Injective (fun i => (i,x i)) := fun _ _ he => (Prod.mk.inj he).1
  rw [graph,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem subset_graph {x y : Index a} (h : graph x ⊆ graph y) : x = y := by
  funext i
  have hx : (i,x i) ∈ graph x := mem_image_of_mem (fun j => (j,x j)) (mem_univ i)
  obtain ⟨j,_,he⟩ := mem_image.mp (h hx)
  obtain ⟨rfl,ht⟩ := Prod.mk.inj he
  exact ht.symm

theorem diff_range {x y : Index a} (h : x ≠ y) :
    0 < (graph x \ graph y).card ∧ (graph x \ graph y).card ≤ a := by
  refine ⟨card_pos.mpr (sdiff_nonempty.mpr fun hs => h (subset_graph hs)),
    (card_le_card sdiff_subset).trans_eq (graph_card _)⟩

def left (P : ℕ) (r : R) (I : Finset (Universe a)) (e : Chunk a P) :=
  if e.2.val ⊆ I then coefficient P r e.1.val else 0

def right (P : ℕ) (J : Finset (Universe a)) (e : Chunk a P) : R :=
  if Disjoint e.2.val J then 1 else 0

private theorem parts (s I J : Finset (Universe a)) : s ⊆ I \ J ↔ s ⊆ I ∧ Disjoint s J := by
  constructor
  · intro h
    exact ⟨fun _ hx => (mem_sdiff.mp (h hx)).1,disjoint_left.mpr fun _ hx =>
      (mem_sdiff.mp (h hx)).2⟩
  · rintro ⟨h,hd⟩ i hi
    exact mem_sdiff.mpr ⟨h hi,disjoint_left.mp hd hi⟩

theorem slice (I J : Finset (Universe a)) (j : Fin P) (r : R) :
    ∑ s : ↥(univ.powersetCard j.val : Finset (Finset (Universe a))),
      left P r I ⟨j,s⟩ * right P J ⟨j,s⟩ = coefficient P r j.val * ((I \ J).card.choose j.val:R) := by
  let f (s : Finset (Universe a)) : R := if s ⊆ I \ J then coefficient P r j.val else 0
  calc
    _ = ∑ s : ↥(univ.powersetCard j.val : Finset (Finset (Universe a))), f s := by
      apply sum_congr rfl
      intro s _
      simp only [left,right,f,parts]
      split_ifs <;> simp_all
    _ = ∑ s ∈ univ.powersetCard j.val, f s := sum_coe_sort _ f
    _ = _ := by
      have he : (univ.powersetCard j.val).filter (fun s => s ⊆ I \ J) =
          (I \ J).powersetCard j.val := by
        ext s
        simp only [mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
      unfold f
      rw [← sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

theorem chunk_product (I J : Finset (Universe a)) {p b : ℕ} {r : R}
    (hp : p.Prime) (hr : r*p = 0) (hP : P = p^b) :
    ∑ e : Chunk a P, left P r I e * right P J e =
      if P ∣ (I \ J).card then 0 else r := by
  rw [Fintype.sum_sigma,← detect hp hr hP,← combination (hP.symm ▸ pow_pos hp.pos b)]
  simp only [slice]
  exact Fin.sum_univ_eq_sum_range (fun j => coefficient P r j * ((I \ J).card.choose j:R)) P

theorem chunk_size (a P : ℕ) :
    Fintype.card (Chunk a P) = ∑ j ∈ range P, (a^2).choose j := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_prod,
    Fintype.card_fin,← sq]
  exact Fin.sum_univ_eq_sum_range (Nat.choose (a^2)) P

end DirectedSteiner.Encoding

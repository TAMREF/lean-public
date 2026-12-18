import DirectedSteiner.Lower.CubeReader
import DirectedSteiner.Lower.OddVolume

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Filter
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {J : Type} [Fintype J]

def mask {A : Type} [Fact p.Prime] (e : J ↪ Cube n) (α : A → Cube n)
    (i : J) (s : A) (v : Vec n p) : ZMod p :=
  ∑ S, chi S.val (flips (e i) (α s)) * v S

private theorem change_image {X Y : Type} {d e : DecidableEq Y} (f : X → Y) (s : Finset X) :
    @Finset.image X Y d f s = @Finset.image X Y e f s := by
  rw [Subsingleton.elim d e]

theorem table_retrieval [Fact p.Prime] (hn : 8 ≤ n) (hp : GoodPrime n p)
    (hJ : Fintype.card J ≤ 2^n) :
    ∃ (Ω : Type) (fo : Fintype Ω) (_ho : Nonempty Ω)
      (e : J ↪ Cube n) (α : Ω → Cube n) (τ : J → Equiv.Perm Ω)
      (A : (J → Bit) → Ω → ZMod p) (C : (J → Bit) → Ω → Vec n p),
      @Fintype.card Ω fo ≤ 2^(bitBudget n (rounds n)) ∧
      ∀ x i s, A x (τ i s) + mask e α i s (C x s) = bit (x i) := by
  have hJ' : Fintype.card J ≤ Fintype.card (Cube n) := by
    simpa [Cube,Fintype.card_fun] using hJ
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJ'
  obtain ⟨Ω,fo,ho,α,τ,hΩ,H⟩ := cube_reader hn hp
  let f (x : J → Bit) := Function.extend e (fun i => bit (p:=p) (x i)) (fun _ => 0)
  choose A C hAC using (fun x => H (f x))
  refine ⟨Ω,fo,ho,e,α,fun i => τ (e i),A,C,hΩ,?_⟩
  intro x i s
  exact (hAC x (e i) s).symm.trans
    (e.injective.extend_apply (fun j => bit (p:=p) (x j)) (fun _ => 0) i)

theorem odd_short_reader :
    ∃ B : ℝ, 0 < B ∧ ∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J →
    ∃ (n p : ℕ) (hp : Fact p.Prime)
      (Ω : Type) (fo : Fintype Ω) (ho : Nonempty Ω) (dec : DecidableEq Ω)
      (e : J ↪ Cube n) (α : Ω → Cube n) (τ : J → Equiv.Perm Ω)
      (A : (J → Bit) → Ω → ZMod p) (C : (J → Bit) → Ω → Vec n p),
      letI : Fintype Ω := fo
      letI : Nonempty Ω := ho
      letI : DecidableEq Ω := dec
      letI : Fact p.Prime := hp
      2 < p ∧ GoodPrime n p ∧
      (∀ x i s, A x (τ i s) + mask e α i s (C x s) = bit (x i)) ∧
      (wireBits n : ℝ) ≤ two (B * Binary.Design.psiOne (Fintype.card J)) ∧
      Fintype.card (Fin 2 → Entry Ω (Vec n p) p) ≤ 2^wireBits n ∧
      Fintype.card (Fin 2 → Output Ω) ≤ Fintype.card (Fin 2 → Entry Ω (Vec n p) p) ∧
      ∃ R : Reader J (Fin 2 → Entry Ω (Vec n p) p) (Fin 2 → Output Ω),
        R.blank = (fun z j => blank (z j)) ∧
        R.ask = (fun i β z j => query τ (mask e α) i β (z j)) ∧
        (∀ x, R.entries x = Fintype.piFinset (fun _ => univ.image (tag A C x))) ∧
        (∀ x i β, x i ≠ β →
          ((R.entries x).image (R.ask i β)).card = (2 * Fintype.card Ω)^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp choose_field
  obtain ⟨B,hB,h⟩ := choose_width (max N 8)
  refine ⟨B,hB,?_⟩
  intro J _ hJ
  obtain ⟨n,hn,hM,hbits⟩ := h _ hJ
  obtain ⟨p,hp⟩ := hN n (le_trans (le_max_left _ _) hn)
  let : Fact p.Prime := ⟨hp.1⟩
  have hn' : 8 ≤ n := le_trans (le_max_right _ _) hn
  have h2 : 2 < p := lt_of_le_of_lt
    (le_trans (by decide : 2 ≤ 2^8) (Nat.pow_le_pow_right (by decide) hn')) hp.2.1
  obtain ⟨Ω,fo,ho,e,α,τ,A,C,hΩ,hx⟩ := table_retrieval hn' hp hM
  let : Fintype Ω := fo
  let : Nonempty Ω := ho
  let : DecidableEq Ω := Classical.typeDecidableEq Ω
  refine ⟨n,p,inferInstance,Ω,fo,ho,inferInstance,e,α,τ,A,C,h2,hp,hx,hbits,
    wire_card hp.2.2.1 hΩ,output_card,?_⟩
  obtain ⟨R,hb,hq,he,hf⟩ := Odd.reader h2.le A C τ (mask e α) hx
  refine ⟨R,hb,hq,?_,hf⟩
  intro x
  rw [he x]
  apply congrArg Fintype.piFinset
  funext j
  exact change_image _ _

end DirectedSteiner.Fixed.Odd.Construction

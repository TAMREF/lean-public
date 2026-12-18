import DirectedSteiner.Fixed.Initial
import DirectedSteiner.Fixed.Birth
import DirectedSteiner.Fixed.Levels

/-! Full regularity data for the rational function field. -/
noncomputable section
namespace DirectedSteiner.Fixed.Split
open Finset Polynomial
open scoped Classical WithZero
variable {K : Type} [Field K] [Fintype K] {q : ℕ}
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem bottom_level (hq : 2 ≤ q) (hK : Fintype.card K = q^2) : HasLevel K q 0 0 := by
  let B := Localization.Away (X^q + X : K[X])
  obtain ⟨hdom,C,hx⟩ := initial_chart K hq
  obtain ⟨a,ha⟩ := choose_parameter C
  obtain ⟨φ,hφ⟩ := initial_branches K hq hK
  have h₀ : (0:K)^q+0 = 0 := by rw [zero_pow (by omega : q ≠ 0),zero_add]
  have hvalue (c : K) (hc : c^q+c = 0) : hasValue (φ c) (C.x 0) c := by
    rw [hx]
    exact (hφ c hc).2.1
  have htrace (c : K) (hc : c^q+c = 0) :
      φ c (traceBase C) = (seriesX K)^q + seriesX K := by
    rw [traceBase,hx]
    exact (hφ c hc).2.2
  let P := (IsScalarTower.toAlgHom K K[X] B).range
  let U (i : Offshoot K q) := regularAt (φ i.val)
  have hreg (x : B) : x ∈ P ↔ x ∈ regularAt (φ 0) ∧ ∀ i, x ∈ U i := by
    rw [initial_regularity hq hK φ (fun c hc => (hφ c hc).2.1)]
    constructor
    · exact fun h => ⟨h 0 h₀,fun i => h i.val i.property.2⟩
    · rintro ⟨hu,h⟩ c hc
      by_cases he : c = 0
      · rwa [he]
      exact h ⟨c,he,hc⟩
  obtain ⟨hpos,hrr,_⟩ := initial_dimension hq C hx
  obtain ⟨p,e,hchar,hp,_,he⟩ := split_parameters hq hK
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP B p := charP_of_injective_algebraMap (algebraMap K B).injective p
  have hpow (x y : B) : (x+y)^q = x^q+y^q :=
    (congrArg (fun n : ℕ => (x+y)^n = x^n+y^n) he).mpr (add_pow_char_pow _ _ p e)
  refine ⟨B,inferInstance,inferInstance,hdom,⟨C,a,ha,φ 0,htrace 0 h₀,?_,
    Offshoot K q,inferInstance,(fun _ => 0),(fun _ => le_rfl),?_,U,?_,
    P,hreg,base_infinity hq C hx,hpos,fun u => (hrr u).trans (Nat.le_add_right _ _)⟩⟩
  · intro i
    rw [show i = 0 by omega]
    exact hvalue 0 h₀
  · intro f
    simp [offshoot_count hq hK]
  · intro i
    exact branch_birth hq hpow C a ha (φ i.val) (htrace i.val i.property.2)
      i.val i.property.1 i.property.2 (Hermitian.norm_fixed hK _) (hvalue i.val i.property.2)
      (fun j => Fin.elim0 j)

end DirectedSteiner.Fixed.Split

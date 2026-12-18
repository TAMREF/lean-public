import DirectedSteiner.Lower.StageSpaces

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

def basisBit (i : Fin n) (x : Cube n) := x i

private theorem sign_degree [Fact p.Prime] (i : Fin n) :
    (fun u : Cube n => sg (K:=ZMod p) (u i)) ∈
      degSpace (gens (ZMod p) (basisBit (n:=n))) 1 := by
  have he : (fun u : Cube n => sg (K:=ZMod p) (u i)) =
      (fun _ => 1) - (2:ZMod p) • gens (ZMod p) basisBit i := by
    funext u
    have hbit (c : Bool) : sg (K:=ZMod p) c = 1 - 2 * bitVal c := by
      cases c <;> simp [sg,bitVal]
      ring
    exact hbit (u i)
  rw [he]
  exact Submodule.sub_mem _ (deg_const _) (Submodule.smul_mem _ _ (deg_var _))

private theorem character_degree [Fact p.Prime] (S : Finset (Fin n)) :
    (fun u : Cube n => chi (K:=ZMod p) S u) ∈
      degSpace (gens (ZMod p) (basisBit (n:=n))) S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [chi,prod_empty]
    exact deg_const _
  | @insert i S hi ih =>
    have h := deg_mul (sign_degree (p:=p) i) ih
    rw [Nat.add_comm] at h
    simpa only [chi,prod_insert hi,card_insert_of_notMem hi] using h

theorem initial_rest [Fact p.Prime] (h2 : (2:ZMod p) ≠ 0) (f : Cube n → ZMod p) :
    (fun x : Cube n × Cube n => f (flips x.1 x.2)) ∈ rest n p basisBit n := by
  have he : (fun x : Cube n × Cube n => f (flips x.1 x.2)) =
      ∑ S : Finset (Fin n), walsh f S • atom S (fun u => chi S u) := by
    funext x
    rw [Finset.sum_apply,← walsh_inversion h2 f (flips x.1 x.2)]
    apply sum_congr rfl
    intro S _
    rw [chi_flips,Pi.smul_apply,smul_eq_mul,atom,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro S _
  apply Submodule.smul_mem
  have hs : S.card ≤ n := by simpa using card_le_univ S
  apply Submodule.subset_span
  exact ⟨S,hs,_,deg_mono (by omega) (character_degree S),rfl⟩

end DirectedSteiner.Fixed.Odd.Construction

import GroupSteiner.Main.Selection

/-! Nonnegative rational costs are cleared exactly. The edge and group
types are the explicitly listed indices, so parallel edges, repeated
groups and empty groups all have their usual meaning. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

structure Instance (V E G : Type) where
  root : V
  left : E → V
  right : E → V
  cost : E → ℚ
  nonneg : ∀ e, 0 ≤ cost e
  groups : V → Finset G

namespace Instance
variable {V E G : Type} [Fintype E] (I : Instance V E G)

def denom := ∏ e, (I.cost e).den

def integral : Network V E G where
  root := I.root
  left := I.left
  right := I.right
  price e := (I.cost e).num.natAbs * (I.denom / (I.cost e).den)
  groups := I.groups

def feasible (S : Finset E) :=
  ∃ U, I.integral.Tree S U ∧ ∀ i : G, ∃ v ∈ U, i ∈ I.groups v

def value (S : Finset E) := ∑ e ∈ S, I.cost e

theorem denom_pos : 0 < I.denom := prod_pos fun i _ => (I.cost i).den_pos

theorem scales (e : E) : (I.integral.price e:ℚ) = I.denom*I.cost e := by
  let q := I.cost e
  have hd : q.den ∣ I.denom := dvd_prod_of_mem (fun i => (I.cost i).den) (mem_univ e)
  have hq : (q.num.natAbs:ℚ) = q.num := by
    have h : 0 ≤ q.num := Rat.num_nonneg.mpr (I.nonneg e)
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg h]
  have he : (↑(I.denom/q.den):ℚ) * q.den = I.denom := by exact_mod_cast Nat.div_mul_cancel hd
  change (↑(q.num.natAbs * (I.denom/q.den)):ℚ) = (I.denom:ℚ)*q
  rw [Nat.cast_mul,hq]
  calc
    _ = ((↑(I.denom/q.den):ℚ) * q.den) * (q.num/q.den:ℚ) := by
      have hp : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
      field_simp
    _ = _ := by rw [he,q.num_div_den]

theorem bill_value (S : Finset E) : (I.integral.bill S:ℚ) = I.denom * I.value S := by
  rw [Network.bill,Nat.cast_sum,value,mul_sum]
  exact sum_congr rfl fun e _ => I.scales e

theorem feasible_iff [Fintype G] (S : Finset E) :
    I.feasible S ↔ I.integral.Feasible S := by
  constructor
  · rintro ⟨U,ht,hc⟩
    refine ⟨⟨U,ht⟩,?_⟩
    intro i _
    obtain ⟨v,hv,hg⟩ := hc i
    exact ⟨v,ht.visits hv,hg⟩
  · rintro ⟨⟨U,ht⟩,hc⟩
    refine ⟨U,ht,?_⟩
    intro i
    obtain ⟨v,hr,hg⟩ := hc i (mem_univ _)
    exact ⟨v,ht.only hr,hg⟩

variable [Fintype V] [Fintype G] [DecidableEq G]

def solve := I.integral.algorithm

theorem none_iff : I.solve = none ↔ ¬∃ S, I.feasible S := by
  rw [solve,Network.failure]
  simp only [I.feasible_iff]

theorem exact_result {T : Finset E} (h : I.solve = some T) :
    I.feasible T ∧ ∀ S, I.feasible S → I.value T ≤ (2048:ℚ)*I.integral.rounds*I.value S := by
  obtain ⟨ht,hr⟩ := I.integral.result h
  refine ⟨(I.feasible_iff T).mpr ht,?_⟩
  intro S hs
  have hp : (0:ℚ) < I.denom := by exact_mod_cast I.denom_pos
  apply le_of_mul_le_mul_left _ hp
  rw [← I.bill_value T,← mul_assoc,mul_comm (I.denom:ℚ),mul_assoc,← I.bill_value S]
  exact_mod_cast hr S ((I.feasible_iff _).mp hs)

end Instance
end GroupSteiner

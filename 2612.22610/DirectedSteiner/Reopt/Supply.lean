import DirectedSteiner.Reopt.Reader
import DirectedSteiner.Reopt.Roles
import DirectedSteiner.Reopt.Reduction

/-! The inverse-prefix map, the truthful decision and the chosen accepting responses supply the lift required by the certificate. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Fintype C]

theorem complete (U : Reader P) {η₀ η₁ : ℝ} (H : P.Laws η₀ η₁) {v : History V}
    (hv : P.witness v) : Nonempty (layout U).Choice := by
  choose b hb hc using H.truthful v hv
  have hh : P.Honest v b := fun c => ⟨hb c,hc c⟩
  choose a ha hs using U.branch v
  choose e he ht using U.ending v hh
  exact ⟨⟨U.lifted v,a,e,U.retract v,ha,hs,he,ht⟩⟩

theorem toll_le {η₀ η₁ : ℝ} (H : P.Laws η₀ η₁) (i : ℕ) :
    toll h W i ≤ normalizer h W := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact price_bound H i

def purchase (P : Protocol V Z W C B) (d : Decision V Z) : EdgeID P :=
  takeArc (.pay d)
def chain (P : Protocol V Z W C B) (d : Initial h W) : EdgeID P :=
  stock (.pay d)

omit [Fintype W] in
theorem purchase_inj : Function.Injective (purchase P) := by
  intro d e he
  simpa [purchase,takeArc] using he

omit [Fintype W] in
theorem chain_inj : Function.Injective (chain P) := by
  intro d e he
  simpa [chain,stock] using he

@[simp] theorem purchase_cost (U : Reader P) (d : Decision V Z) :
    (layout U).plan.cost (purchase P d) = fee W d.1 := by
  change price h W (2*d.1.val) = _
  exact price_even d.1.isLt

@[simp] theorem chain_cost (U : Reader P) (d : Initial h W) :
    (layout U).plan.cost (chain P d) = fee W d.1 := by
  change price h W (2*d.1.val) = _
  exact price_even d.1.isLt

end Exact
end DirectedSteiner.Reopt

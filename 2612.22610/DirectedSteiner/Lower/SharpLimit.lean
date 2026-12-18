import DirectedSteiner.Counting.Sharp
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Sharp
open Protocol
variable (m : ℕ) [NeZero m]

abbrev Remaining (_ : Fin 1) := Unit
def deleted : Protocol Remaining (Bool × Fin m) (Fin m) (Fin m) Unit where
  codes i _ := (game m).codes i false
  answers := (game m).answers
  read := (game m).read
  witness _ := (game m).witness (fun _ => false)
  flag c b _ := (game m).flag c b (fun _ => false)

def surviving := (deleted m).realize (fun _ => ()) (fun _ => ())

set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem realize_reached {u : ℕ} {V : Fin 1 → Type} [∀ i, Fintype (V i)]
    (P : Protocol V (Bool × Fin u) (Fin u) (Fin u) Unit)
    (v : History V) (c : Fin u) (w : Fin 1 → Fin u) :
    (c,w) ∈ P.graph.reached (P.realize v (fun _ => ())) ↔
    ∃ z, P.Compatible v z ∧ w = P.output c () z := by
  rw [Layered.mem_reached]
  constructor
  · intro hr
    change Reach origin (P.realize v (fun _ => ())) (target (c,w)) at hr
    obtain ⟨x,_,hx⟩ := hr.last (by intro h; cases h)
    rcases mem_realize.mp hx with ⟨z,hz,⟨_,_,e⟩|⟨_,_,e⟩|⟨a,_,e⟩⟩
    · cases e
    · cases e
    have he : (c,w) = (a,P.output a () z) := by simpa [target] using e
    obtain ⟨rfl,hw⟩ := Prod.mk.inj he
    exact ⟨z,hz,hw⟩
  · rintro ⟨z,hz,rfl⟩
    exact .step (realize_path hz (fun _ => ())).reaches
      (mem_realize.mpr ⟨z,hz,Or.inr (Or.inr ⟨c,rfl,rfl⟩)⟩)

theorem poor_excludes :
    ¬ ∃ z v, (game m).Path (poor m) z v ∧ (game m).witness v := by
  rintro ⟨z,v,hq,hv⟩
  change v 0 = true at hv
  have he := (hq 0).2.1
  unfold poor paid at he
  rcases mem_realize.mp he with ⟨y,_,⟨i,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩⟩
  · have eq := Sum.inl.inj (Sum.inr.inj e)
    have hf : v 0 = false := congrArg (fun d : Decision Choices (Bool × Fin m) => d.2.2) eq
    simp [hv] at hf
  · cases e
  · cases e

theorem deleted_example (hm : 2 ≤ m) :
    (deleted m).Laws (δ m) (δ m) ∧ (¬ ∃ v, (deleted m).witness v) ∧
    (deleted m).graph.Valid (surviving m) ∧ (deleted m).normalized (surviving m) = 1 ∧
    (deleted m).graph.fraction (surviving m) = 2*δ m - δ m^2 := by
  have hd : (deleted m).Laws (δ m) (δ m) := by
    have h := laws m hm
    refine ⟨h.stages,h.branching,h.nonnegative₀,h.nonnegative₁,
      fun i _ => h.size i false,?_,?_,?_,?_⟩
    · intro v hv
      simp [deleted,game] at hv
    · exact fun _ _ _ _ _ _ _ hf => hf
    · exact fun _ hn => h.unflagged (fun _ => false) hn
    · exact fun _ c i => h.flagged (fun _ => false) c i
  refine ⟨hd,by simp [deleted,game],
    fun _ _ h => follows_link (fun _ => mem_singleton_self _) (mem_realize.mp h),?_,?_⟩
  · rw [normalized,surviving,realize_bill hd]
    simp [normalizer]
  · have he : (deleted m).graph.reached (surviving m) = (game m).graph.reached (poor m) := by
      ext ⟨c,w⟩
      rw [surviving,poor,realize_reached,realize_reached]
      rfl
    rw [Layered.fraction,he]
    exact (sharpness m hm).2.2.2

theorem sharp_limit {c : ℝ} (hc : c < 2) (N : ℕ) :
    ∃ m : ℕ, ∃ _ : NeZero m, 2 ≤ m ∧ N ≤ m ∧
      c * δ m < (game m).graph.fraction (poor m) ∧
      c * δ m < (deleted m).graph.fraction (surviving m) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(2-c))
  let m := n+N+2
  have hm : 2 ≤ m := by unfold m; omega
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by unfold m; omega)
  have hne : NeZero m := ⟨by omega⟩
  have hd : 0 < δ m := by unfold δ; positivity
  have hδ : δ m < 2-c := (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    ((div_lt_iff₀' (by linarith : 0 < 2-c)).mp (hn.trans_le hmn))
  refine ⟨m,hne,hm,by unfold m; omega,?_⟩
  rw [(sharpness m hm).2.2.2,(deleted_example m hm).2.2.2.2]
  constructor <;> linarith only [mul_lt_mul_of_pos_right hδ hd]

end DirectedSteiner.Sharp

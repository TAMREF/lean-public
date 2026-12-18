import DirectedSteiner.Weights.Training
import DirectedSteiner.Rounding.Linear
import DirectedSteiner.Weights.Dyadic

/-! One cost threshold suffices. The union of root shortcuts is a fallback comparison tree and bounds the threshold by k times any feasible cost. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding

namespace Net
variable {V : Type} (G : Net V) (c : Cost V) {A : Arcs V}

def limit := ∑ t ∈ G.terminals, G.dist c G.root t
def backup := G.repair c G.terminals

theorem limit_zero : 0 ≤ G.limit c := sum_nonneg (fun _ _ => G.distance_pos ..)
theorem backup_bound : c.bill (G.backup c) ≤ G.limit c := G.repair_bill ..

theorem backup_ok (hf : G.Feasible G.arcs) : G.Feasible (G.backup c) :=
  ⟨G.repair_valid ..,fun t ht => G.repair_reaches hf c (Subset.refl _) t ht⟩

variable {G}

theorem Feasible.full (h : G.Feasible A) : G.Feasible G.arcs :=
  ⟨Subset.refl _,fun _ ht => (h.2 _ ht).mono h.1⟩

theorem Feasible.individual (h : G.Feasible A) {t : V} (ht : t ∈ G.terminals) :
    G.dist c G.root t ≤ c.bill A := G.distance_bound c _ _ h.1 (h.2 _ ht)

theorem Feasible.limit_le (h : G.Feasible A) :
    G.limit c ≤ G.terminals.card * c.bill A := by
  apply (sum_le_sum (fun _ ht => h.individual c ht)).trans_eq
  rw [sum_const,nsmul_eq_mul]

theorem Feasible.shorter (h : G.Feasible A) :
    ∃ B, G.Feasible B ∧ c.bill B ≤ G.limit c ∧ c.bill B ≤ c.bill A := by
  rcases le_total (c.bill A) (G.limit c) with h'|h'
  · exact ⟨A,h,h',le_rfl⟩
  · exact ⟨G.backup c,G.backup_ok c h.full,G.backup_bound c,(G.backup_bound c).trans h'⟩

end Net

variable {V : Type} [Fintype V]

def training (G : Net V) (c : Cost V) (j i : ℕ) : Market V :=
  ⟨G,c,j,G.limit c,discount i⟩

def trained (G : Net V) (c : Cost V) (j i : ℕ) :=
  let M := training G c j i
  (M.allocation M.learned).inflate j

def fastTrial (G : Net V) (c : Cost V) (j i : ℕ) :=
  (trained G c j i).experiment G c j

theorem budget_nn (S : Shape) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ budget S q := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg _ (by positivity)
  unfold Allocation.price
  split <;> first | exact hq | exact zero_le_one

theorem fast_trial {G : Net V} {A : Arcs V} {c : Cost V} {j : ℕ} (h : G.Feasible A)
    (ht : G.terminals.Nonempty) (hp : 0 < G.limit c) (hj : 0 < j) (i : ℕ) :
    Regular G c (↑(j+1 : ℕ)) (fastTrial G c j i) ∧
    expected G.terminals (discount i) (fastTrial G c j i) ≤
      (2*budget (varying G.terminals.card hj i) (discount i) + 1)*c.bill A := by
  let S := varying G.terminals.card hj i
  let M := training G c j i
  obtain ⟨B,hB,hb,hba⟩ := h.shorter c
  obtain ⟨H⟩ := shallow hB ht S (varying_wide _ _ hj)
  have hl : M.Limits := ⟨hj,hp,(discount_pos i).le,discount_le i⟩
  have hp' : Paths M.G B S := H
  obtain ⟨hz,hc⟩ := Market.compete (M:=M) hl hp' hB.1 hb rfl ht
  have hr := hz.rules ht
  refine ⟨hr.inflated.regular (hr.inflated_live (M.live _)) c,?_⟩
  change expected M.G.terminals M.q (((M.allocation M.learned).inflate M.j).experiment M.G M.c M.j) ≤ _
  rw [hr.inflated.cost hl.depth]
  apply (hr.inflated_value M.c hl.low).trans
  have hk : (0:ℝ) < G.terminals.card := by exact_mod_cast card_pos.mpr ht
  have hδ : G.limit c / (2*G.terminals.card) ≤ c.bill A / 2 :=
    (div_le_iff₀ (by positivity)).mpr ((h.limit_le c).trans_eq (by ring))
  have he := mul_le_mul_of_nonneg_left hba (budget_nn S (discount_pos i).le)
  change M.value M.learned ≤ budget S (discount i) * c.bill B +
    G.limit c / (2*G.terminals.card) at hc
  change 2*M.value M.learned ≤ (2*budget S (discount i)+1)*c.bill A
  linarith only [hc,hδ,he]

end DirectedSteiner.Rounding

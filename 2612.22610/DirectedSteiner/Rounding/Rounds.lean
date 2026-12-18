import DirectedSteiner.Rounding.Repetition

/-! Sum discounted trial costs, then prune the paths. The last term
pays for at most one label's worth of repairs. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


def discount (i : ℕ) : ℝ := 1 / (2:ℝ)^i

theorem discount_pos (i : ℕ) : 0 < discount i := by unfold discount; positivity
theorem discount_le (i : ℕ) : discount i ≤ 1 :=
  (div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)).mpr
    (by rw [one_mul]; exact one_le_pow₀ (by norm_num))

theorem discount_succ (i : ℕ) : discount (i+1) = discount i / 2 := by
  rw [discount,discount,pow_succ,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

variable {V : Type} {G : Net V} {c : Cost V} {r m : ℕ}

def rounds (r : ℕ) (f : ℕ → Gamble V) : ℕ → List (Gamble V)
  | 0 => []
  | m+1 => rounds r f m ++ List.replicate r (f m)

theorem safe_prepend {g : Gamble V} {gs : List (Gamble V)}
    (h : Regular G c r g) (hl : Safe G c r gs) :
    Safe G c r (List.replicate r g ++ gs) := by
  intro y hy
  rcases List.mem_append.mp hy with he | he
  · exact (List.mem_replicate.mp he).2.symm ▸ h
  · exact hl _ he

variable {f : ℕ → Gamble V}

theorem safe_rounds (h : ∀ i < m, Regular G c r (f i)) : Safe G c r (rounds r f m) := by
  induction m with
  | zero => simp [rounds,Safe]
  | succ m ih =>
    intro y hy
    rw [rounds] at hy
    rcases List.mem_append.mp hy with he|he
    · exact ih (fun i hi => h i (by omega)) y he
    · exact (List.mem_replicate.mp he).2.symm ▸ h m (by omega)

def total (T : Finset V) (f : ℕ → Gamble V) (m : ℕ) :=
  ∑ i ∈ range m, expected T (discount i) (f i)

theorem rounds_bound (hr : 0 < r) (h : ∀ i < m, Regular G c r (f i))
    {gs : List (Gamble V)} (hs : Safe G c r gs) :
    estimate G c r 1 (rounds r f m ++ gs) ≤
      r * total G.terminals f m + estimate G c r (discount m) gs := by
  induction m generalizing gs with
  | zero => simp [rounds,total,discount]
  | succ m ih =>
    have hm := h m (by omega)
    rw [rounds,List.append_assoc]
    apply (ih (fun i hi => h i (by omega)) (safe_prepend hm hs)).trans
    have hb := batch hr hm (discount_pos m).le hs
    unfold total
    rw [discount_succ,sum_range_succ]
    linarith only [hb]

def rounded [Fintype V] (G : Net V) (c : Cost V) (r : ℕ) (f : ℕ → Gamble V) (m : ℕ) :=
  G.prune (run G c r (rounds r f m) G.terminals)

theorem rounding [Fintype V] (hr : 0 < r) (h : ∀ i < m, Regular G c r (f i))
    (hg : G.Feasible G.arcs) (hm : G.terminals.card ≤ 2^m)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ t ∈ G.terminals, G.dist c G.root t ≤ b) :
    G.Tree (rounded G c r f m) ∧
    c.bill (rounded G c r f m) ≤ r*total G.terminals f m + b := by
  obtain ⟨ht,hx⟩ := run_full (safe_rounds h) (by exact_mod_cast hr) hg
  have hyp := rounds_bound hr h (gs:=[]) (by simp [Safe])
  rw [List.append_nil] at hyp
  refine ⟨ht,(hx.trans hyp).trans (add_le_add le_rfl ?_)⟩
  rw [estimate,initial,zero_add]
  simp only [credit]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum he) (discount_pos m).le).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_of_le_one_left hb
  rw [discount,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact_mod_cast hm

end DirectedSteiner.Rounding

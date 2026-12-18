import GroupSteiner.EntropyExchange.Entropy

/-! Prefixes, legal replacements and the accumulated cost of changing a history.
A record list is a function on the finite record type, e.g. Fin m. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner

abbrev Word (α : Type*) (t : ℕ) := Fin t → α
variable {α ι : Type*} {t : ℕ}

def pref (s : ℕ) (w : Word α t) : List α := (List.ofFn w).take s

@[simp] theorem pref_zero (w : Word α t) : pref 0 w = [] := by simp [pref]

@[simp] theorem pref_full (w : Word α t) : pref t w = List.ofFn w :=
  List.take_of_length_le (by simp)

theorem pref_full_iff (w v : Word α t) : pref t w = pref t v ↔ w = v := by
  rw [pref_full, pref_full, List.ofFn_injective.eq_iff]

theorem pref_nested {a b : ℕ} (hab : a ≤ b) (w : Word α t) :
    (pref b w).take a = pref a w := by simp [pref, List.take_take, min_eq_left hab]

theorem pref_mono {a b : ℕ} (hab : a ≤ b) {w v : Word α t} (h : pref b w = pref b v) :
    pref a w = pref a v := by rw [← pref_nested hab, ← pref_nested hab v, h]

def lastLetter (ht : 0 < t) (w : Word α t) : α := w ⟨t-1, by omega⟩

def appendLetter (w : Word α t) (a : α) : Word α (t+1) :=
  Fin.snoc (α := fun _ => α) w a

@[simp] theorem last_append (w : Word α t) (a : α) (ht : 0 < t + 1) :
    lastLetter ht (appendLetter w a) = a := by
  exact Fin.snoc_last (α := fun _ => α) a w

theorem append_inj {w v : Word α t} {a b : α} :
    appendLetter w a = appendLetter v b ↔ w = v ∧ a = b :=
  Fin.snoc_inj (α := fun _ => α)

theorem pref_append {s : ℕ} (hs : s ≤ t) (w : Word α t) (a : α) :
    pref s (appendLetter w a) = pref s w := by
  unfold pref
  rw [List.ofFn_succ', List.concat_eq_append, List.take_append_of_le_length (by simpa)]
  simp [appendLetter]

def agreements (w v : Word α t) : Finset ℕ :=
  (range (t+1)).filter (fun s => pref s w = pref s v)

theorem agreements_nonempty (w v : Word α t) : (agreements w v).Nonempty :=
  ⟨0, by simp [agreements]⟩

def lcp (w v : Word α t) : ℕ := (agreements w v).max' (agreements_nonempty w v)

theorem lcp_spec (w v : Word α t) : lcp w v ≤ t ∧ pref (lcp w v) w = pref (lcp w v) v := by
  have hh : lcp w v ∈ agreements w v := max'_mem _ _
  simpa [agreements, Nat.lt_succ_iff] using hh

theorem le_lcp {s : ℕ} {w v : Word α t} (hs : s ≤ t) :
    s ≤ lcp w v ↔ pref s w = pref s v := by
  refine ⟨fun h => pref_mono h (lcp_spec w v).2, fun h => ?_⟩
  exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

def changeCost (w v : Word α t) : ℕ := t - lcp w v

@[simp] theorem cost_self (w : Word α t) : changeCost w w = 0 :=
  Nat.sub_eq_zero_of_le ((le_lcp le_rfl).mpr rfl)

theorem cost_le {w v : Word α t} {d : ℕ} (hp : pref (t-d) w = pref (t-d) v) :
    changeCost w v ≤ d := by
  have := (le_lcp (Nat.sub_le _ _)).mpr hp
  unfold changeCost
  omega

theorem cost_triangle (u v w : Word α t) :
    changeCost u w ≤ changeCost u v + changeCost v w := by
  have h1 := lcp_spec u v
  have h2 := lcp_spec v w
  have h3 : min (lcp u v) (lcp v w) ≤ lcp u w :=
    (le_lcp (by omega)).mpr ((pref_mono (min_le_left _ _) h1.2).trans
      (pref_mono (min_le_right _ _) h2.2))
  unfold changeCost
  omega

/-- Donors come from the current list, keep the last letter, and cannot
distinguish two records with identical current histories. -/
structure Copy (ht : 0 < t) (W W' : ι → Word α t) : Prop where
  old : ∀ i, ∃ j, W j = W' i
  last : ∀ i, lastLetter ht (W' i) = lastLetter ht (W i)
  together : ∀ i j, W i = W j → W' i = W' j

theorem Copy.refl (ht : 0 < t) (W : ι → Word α t) : Copy ht W W :=
  ⟨fun i => ⟨i,rfl⟩,fun _ => rfl,fun _ _ h => h⟩

theorem Copy.trans {ht : 0 < t} {W U V : ι → Word α t}
    (h : Copy ht W U) (k : Copy ht U V) : Copy ht W V := by
  refine ⟨?_,fun i => (k.last i).trans (h.last i), fun i j e => k.together i j (h.together i j e)⟩
  intro i
  obtain ⟨j,hj⟩ := k.old i
  exact (h.old j).imp (fun _ hk => hk.trans hj)

variable [Fintype ι] [Nonempty ι]

def prefixes (W : ι → Word α t) (s : ℕ) : ι → List α := fun i => pref s (W i)

def potential (W : ι → Word α t) : ℝ :=
  ∑ s ∈ range t, entropy (prefixes W (s+1))

theorem potential_nonneg (W : ι → Word α t) : 0 ≤ potential W :=
  sum_nonneg fun _ _ => entropy_nonneg _

theorem potential_nil (W : ι → Word α 0) : potential W = 0 := by simp [potential]

theorem entropy_full (W : ι → Word α t) : entropy (prefixes W t) = entropy W :=
  entropy_congr (fun i j => pref_full_iff (W i) (W j))

theorem potential_append (W : ι → Word α t) (Z : ι → α) :
    potential (fun i => appendLetter (W i) (Z i)) =
      potential W + entropy (fun i => (W i, Z i)) := by
  rw [potential, sum_range_succ, entropy_full]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (entropy_congr ?_)
  · intro s hs
    congr 1
    funext i
    exact pref_append (mem_range.mp hs) _ _
  · intro i j
    simp only [append_inj, Prod.mk.injEq]

def meanCost (W V : ι → Word α t) : ℝ :=
  (rows ι).avg (fun i => (changeCost (W i) (V i) : ℝ))

end GroupSteiner

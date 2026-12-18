import ATSP.Components
import ATSP.Merging

open scoped BigOperators
open Classical

namespace ATSP

/-- A piece crosses a set when it meets the set and its complement. -/
def Crosses {V : Type*} (piece region : Set V) : Prop :=
  (piece ∩ region).Nonempty ∧ (piece \ region).Nonempty

theorem crosses_of_between {V : Type*} {C W Z K : Set V}
    (hmeet : (C ∩ W).Nonempty) (hWZ : W ⊆ Z) (hZK : Z ⊆ K)
    (hout : (C \ K).Nonempty) : Crosses C Z := by
  obtain ⟨u, hu, huW⟩ := hmeet
  obtain ⟨v, hv, hvK⟩ := hout
  exact ⟨⟨u, hu, hWZ huW⟩, ⟨v, hv, fun h => hvK (hZK h)⟩⟩

/-- A retained region rules out a later cover charge at any of its
initialization indices. Pruning gives the later circuit a vertex outside
the now larger component, and its anchored raw bound makes it cross the
earlier retained region at an inadmissibly low price. -/
theorem no_later_cover_charge {V : Type*} {W Z K C : Set V}
    {threshold earlierSlack laterSlack raw : ℝ}
    (hthreshold : 0 ≤ threshold)
    (hslack : laterSlack ≤ earlierSlack)
    (hWZ : W ⊆ Z) (hZK : Z ⊆ K)
    (hmeet : (C ∩ W).Nonempty) (hout : (C \ K).Nonempty)
    (hcheap : raw ≤ threshold * laterSlack)
    (hsearchFailed : Crosses C Z → threshold * earlierSlack < raw) :
    False := by
  have hcross := crosses_of_between hmeet hWZ hZK hout
  exact (not_lt_of_ge (hcheap.trans (mul_le_mul_of_nonneg_left hslack hthreshold)))
    (hsearchFailed hcross)

/-- A retained search merges its index with a smaller one. That smaller
index remains present under component growth, preventing any subsequent
charge to the old minimum. -/
theorem no_later_search_charge {V : Type*} {rank : V → ℕ} {Z K : Set V} {i : ℕ}
    (hZK : Z ⊆ K) (hmerge : ∃ v ∈ Z, rank v < i)
    (hlater : ∀ v ∈ K, i ≤ rank v) : False := by
  obtain ⟨v, hv, hlt⟩ := hmerge
  exact (not_lt_of_ge (hlater v (hZK hv))) hlt

/-- A union retains all paths previously committed to a component. -/
theorem Network.retained_region_subset {V A : Type*} (G : Network V A)
    {F H : A → ℕ} {u v : V} {Z : Set V}
    (hgrowth : ∀ a, F a ≤ H a)
    (hcontains : ∀ w ∈ Z, G.weakReach F u w)
    (hanchor : G.weakReach H v u) :
    Z ⊆ {w | G.weakReach H v w} :=
  fun w hw => hanchor.trans (G.weakReach_mono hgrowth (hcontains w hw))

/-- Once the charge call is unique, the cover's degree bound bounds the
total number of passages charged at the vertex across all calls. -/
theorem charged_visits_card {P T : Type*} (visits : Finset P) (call : P → T)
    (hone : ∀ a ∈ visits, ∀ b ∈ visits, call a = call b)
    (hdegree : ∀ t, (visits.filter (fun p => call p = t)).card ≤ 2) :
    visits.card ≤ 2 := by
  classical
  rcases visits.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · have heq : visits.filter (fun a => call a = call p) = visits :=
      Finset.filter_true_of_mem (fun a ha => hone a ha p hp)
    simpa [heq] using hdegree (call p)

/-- The retained prices at one anchor contribute at most twice its final
maximum, using the degree bound at its unique charge call. -/
theorem charged_price_bound {P T : Type*} (visits : Finset P) (call : P → T)
    {price : P → ℝ} {maxPrice : ℝ} (hmax : 0 ≤ maxPrice)
    (hprice : ∀ p ∈ visits, price p ≤ maxPrice)
    (hone : ∀ a ∈ visits, ∀ b ∈ visits, call a = call b)
    (hdegree : ∀ t, (visits.filter (fun p => call p = t)).card ≤ 2) :
    (∑ p ∈ visits, price p) ≤ 2 * maxPrice := by
  classical
  have hcard : (visits.card : ℝ) ≤ 2 := by
    exact_mod_cast charged_visits_card visits call hone hdegree
  calc
    _ ≤ ∑ _ ∈ visits, maxPrice := Finset.sum_le_sum fun p hp => hprice p hp
    _ = (visits.card : ℝ) * maxPrice := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hmax

end ATSP

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A : Type*} (G : Network V A)

theorem weakReach_add_left {F H : A → ℕ} {u v : V} (h : G.weakReach F u v) :
    G.weakReach (F + H) u v :=
  G.weakReach_mono (fun a => Nat.le_add_right (F a) (H a)) h

theorem weakReach_add_right {F H : A → ℕ} {u v : V} (h : G.weakReach H u v) :
    G.weakReach (F + H) u v :=
  G.weakReach_mono (fun a => Nat.le_add_left (H a) (F a)) h

/-- In a disconnected tentative union, crossing a current component
gives a new arc in a whole cover component disjoint from the backbone.
Keeping that entire cover component preserves balance and strictly
enlarges the support of the retained multiset. -/
theorem retain_cover_component [Fintype A] {H F : A → ℕ} {root v : V} {localArc : A → Prop}
    (hF : G.Balanced F) (hsep : ¬ G.weakReach (H + F) root v)
    (hcross : ∃ a, 0 < F a ∧ G.enters {z | G.weakReach H v z} a)
    (hlocal : ∀ a, 0 < F a → ¬ G.weakReach F root (G.tail a) → localArc a) :
    ∃ K : A → ℕ, G.Balanced K ∧ (∀ a, K a ≤ F a) ∧
      (∀ a, 0 < K a → localArc a) ∧
      ∃ a, H a = 0 ∧ 0 < K a := by
  obtain ⟨a, ha, htail, hhead⟩ := hcross
  let K := G.componentArcs F (G.tail a)
  have hnear : G.weakReach (H + F) (G.tail a) v :=
    (G.weakReach_add_right (G.weakReach_arc ha)).trans
      (G.weakReach_add_left (G.weakReach_symm hhead))
  have hK (b : A) (hb : 0 < K b) : G.weakReach F (G.tail a) (G.tail b) := by
    by_contra hn
    simp [K, componentArcs, hn] at hb
  refine ⟨K, G.balanced_component hF _, G.componentArcs_le _ _, ?_, ?_⟩
  · intro b hb
    apply hlocal b (hb.trans_le (G.componentArcs_le _ _ b))
    intro hbr
    exact hsep ((G.weakReach_add_right (hbr.trans (G.weakReach_symm (hK b hb)))).trans hnear)
  · refine ⟨a, Nat.eq_zero_of_not_pos ?_, ?_⟩
    · intro hp
      exact htail (hhead.trans (G.weakReach_symm (G.weakReach_arc hp)))
    · have hr : G.weakReach F (G.tail a) (G.tail a) := .refl
      simpa [K, componentArcs, hr] using ha

/-- Connectivity of the retention process, independently of prices.
The oracle is invoked on the actual current components. Retention can
continue while the tentative union is disconnected because it adds a
new local arc, of which there are finitely many. -/
theorem merging_connectivity [Fintype A] {root : V} {localArc : A → Prop}
    (oracle : ∀ H : A → ℕ, G.Balanced H → (∀ a, 0 < H a → localArc a) →
      ∃ F : A → ℕ, G.Balanced F ∧
        (∀ v, ¬ G.weakReach H root v →
          ∃ a, 0 < F a ∧ G.enters {z | G.weakReach H v z} a) ∧
        (∀ a, 0 < F a → ¬ G.weakReach F root (G.tail a) → localArc a))
    (H : A → ℕ) (hH : G.Balanced H) (hlocal : ∀ a, 0 < H a → localArc a) :
    ∃ H' F : A → ℕ, G.Balanced H' ∧ (∀ a, 0 < H' a → localArc a) ∧
      (∀ a, H a ≤ H' a) ∧ G.Balanced F ∧ ∀ v, G.weakReach (H' + F) root v := by
  classical
  let unused (H : A → ℕ) := (Finset.univ.filter fun a => H a = 0).card
  induction H using (measure unused).wf.induction with
  | h H ih =>
    obtain ⟨F, hF, hcross, hFLocal⟩ := oracle H hH hlocal
    by_cases hconn : ∀ v, G.weakReach (H + F) root v
    · exact ⟨H, F, hH, hlocal, fun _ => le_rfl, hF, hconn⟩
    · push Not at hconn
      obtain ⟨v, hv⟩ := hconn
      obtain ⟨K, hK, -, hKLocal, a, ha, ha'⟩ := G.retain_cover_component hF hv
        (hcross v (fun hr => hv (G.weakReach_add_left hr))) hFLocal
      have hlt : unused (H + K) < unused H := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro b hb
          have hz := (Finset.mem_filter.mp hb).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Pi.add_apply] at hz; omega⟩
        · intro heq
          have hmem : a ∈ Finset.univ.filter (fun b => H b = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
          have hz := (Finset.mem_filter.mp (heq.symm ▸ hmem)).2
          simp only [Pi.add_apply] at hz
          omega
      obtain ⟨H', F', hH', hHLocal, hle, hF', hreach⟩ :=
        ih (H + K) hlt (G.balanced_add hH hK)
          (fun b hb => by
            change 0 < H b + K b at hb
            by_cases hpos : 0 < H b
            · exact hlocal b hpos
            · exact hKLocal b (by omega))
      exact ⟨H', F', hH', hHLocal, fun b => (Nat.le_add_right (H b) (K b)).trans (hle b),
        hF', hreach⟩

end ATSP.Network

namespace ATSP.Network

open scoped BigOperators
open Classical

variable {V A E : Type*}

/-- Charges at one initialization index occur in one call. The region
retained after a call stays connected in the permanent multiset, so later
pruning rules out any later circuit charged at the same index. -/
theorem unique_cover_charge_call (G : Network V A) (events : Finset E)
    (call : E → ℕ) (H : ℕ → A → ℕ) (anchor : V) (W : Set V)
    (region piece : E → Set V) (raw slack : E → ℝ) {threshold indexSlack : ℝ}
    (hthreshold : 0 ≤ threshold)
    (hgrowth : ∀ n m, n ≤ m → ∀ a, H n a ≤ H m a)
    (hinclude : ∀ e ∈ events, W ⊆ region e)
    (hretained : ∀ e ∈ events, ∀ v ∈ region e, G.weakReach (H (call e + 1)) anchor v)
    (hmeet : ∀ e ∈ events, (piece e ∩ W).Nonempty)
    (hpruned : ∀ e ∈ events, (piece e \ {v | G.weakReach (H (call e)) anchor v}).Nonempty)
    (hslack : ∀ e ∈ events, indexSlack ≤ slack e)
    (hcheap : ∀ e ∈ events, raw e ≤ threshold * indexSlack)
    (hfailed : ∀ e ∈ events, ∀ f ∈ events, Crosses (piece f) (region e) →
      threshold * slack e < raw f) :
    ∀ e ∈ events, ∀ f ∈ events, call e = call f := by
  have hno (e) (he : e ∈ events) (f) (hf : f ∈ events) (hlt : call e < call f) : False := by
    have hsub : region e ⊆ {v | G.weakReach (H (call f)) anchor v} :=
      G.retained_region_subset (hgrowth (call e + 1) (call f) (by omega)) (hretained e he) .refl
    exact no_later_cover_charge hthreshold (hslack e he) (hinclude e he) hsub
      (hmeet f hf) (hpruned f hf) (hcheap f hf) (hfailed e he f hf)
  intro e he f hf
  rcases lt_trichotomy (call e) (call f) with hlt | heq | hgt
  · exact (hno e he f hf hlt).elim
  · exact heq
  · exact (hno f hf e he hgt).elim

end ATSP.Network

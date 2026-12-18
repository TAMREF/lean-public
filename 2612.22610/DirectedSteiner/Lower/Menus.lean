import DirectedSteiner.Lower.Success

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower

variable {X T : Type} [Fintype X] {N : ℕ} {G : Layered X T}
    {w : Strings N → X × X → ℝ} {ρ z R : ℝ}

def LocalCommon (G : Layered X T) (ok : (X × X → ℝ) → Prop) (ρ z : ℝ) :=
  ∃ (r E : Type) (fr : Fintype r) (a : AddCommGroup E) (m : Module ℝ E),
    letI : Fintype r := fr
    letI : AddCommGroup E := a
    letI : Module ℝ E := m
    (Fintype.card r:ℝ) ≤ z ∧ Selects G ok ρ 0 r E

def CoversAll (G : Layered X T) (w : Strings N → X × X → ℝ) (ρ z : ℝ) (b : ℕ) :=
  ∃ ok : Strings b → (X × X → ℝ) → Prop,
    (∀ t, LocalCommon G (ok t) ρ z) ∧ ∀ y, ∃ t, ok t (w y)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem full_menu (hg : G.Spans G.arcs) (hz : 1 ≤ z) (hr : 1 ≤ ρ)
    (hn : ∀ y e, 0 ≤ w y e) : CoversAll G w ρ z N := by
  refine ⟨fun t u => u = w t,?_,fun t => ⟨t,rfl⟩⟩
  intro t
  let F := univ.filter fun A => G.Valid A ∧ G.Spans A
  let cost (A : Finset (X × X)) := ∑ e ∈ A, w t e
  have hne : F.Nonempty := ⟨G.arcs,mem_filter.mpr
    ⟨mem_univ _,G.valid_iff.mpr (Subset.refl _),hg⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image F cost hne
  let Y (A : Finset (X × X)) := (cost A - cost U) • (1 : Mat Unit)
  refine ⟨Unit,ℝ,inferInstance,inferInstance,inferInstance,by simpa using hz,
    fun i => i.elim0,0,0,fun _ => Y,fun _ _ => Matrix.entryLinearMap ℝ ℝ () (),
    fun _ _ => cost U,?_⟩
  intro y hy A ha _ _
  change y = w t at hy
  subst y
  have hval : cost U ≤ cost A := hmin _ (mem_filter.mpr ⟨mem_univ _,ha.1.1,ha.2.1⟩)
  refine ⟨Matrix.PosSemidef.one.smul (sub_nonneg.mpr hval),rfl,?_,?_⟩
  · change Y A () () + cost U = cost A
    simp [Y]
  · intro Z hz _ q hq
    obtain ⟨hu,hsp⟩ := (mem_filter.mp hU).2
    have hcost : 0 ≤ cost U := sum_nonneg fun e _ => hn _ e
    have hx : cost U ≤ Z () () + cost U := le_add_of_nonneg_left hz.diag_nonneg
    exact ((hq U hu hsp).trans hx).trans (le_mul_of_one_le_left (hcost.trans hx) hr)

omit [Fintype X] in
private theorem local_menu_bound (hz : 1 ≤ z) (ht : Thin G w ρ (2*z) R)
    {ok : (X × X → ℝ) → Prop} (h : LocalCommon G ok ρ z) :
    ((univ.filter fun y => ok (w y)).card:ℝ) ≤ two R := by
  obtain ⟨r,E,fr,ae,me,hsize,hsel⟩ := h
  let _ := fr
  let _ := ae
  let _ := me
  apply ht 0 r E ok hsel
  push_cast
  linarith

theorem menu_bit_bounds (hg : G.Spans G.arcs) (hz : 1 ≤ z) (hr : 1 ≤ ρ)
    (hn : ∀ y e, 0 ≤ w y e) (ht : Thin G w ρ (2*z) R) :
    ∃ b : ℕ, IsLeast {j | CoversAll G w ρ z j} b ∧
      (N:ℝ)-R ≤ b ∧ b ≤ N ∧ CoversAll G w 1 z N := by
  have hN := full_menu hg hz hr hn
  have ex : ∃ j, CoversAll G w ρ z j := ⟨N,hN⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩,?_,
    Nat.find_min' ex hN,full_menu hg hz le_rfl hn⟩
  obtain ⟨ok,hs,hc⟩ := Nat.find_spec ex
  apply menu (fun t => univ.filter fun y => ok t (w y))
    (fun j => local_menu_bound hz ht (hs j))
  intro y
  obtain ⟨t,hy⟩ := hc y
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

set_option linter.unusedSectionVars false in
theorem menu_random {A : Type} [Fintype A] (q : A → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hm : ∑ a, q a = 1) (hz : 1 ≤ z)
    (ht : Thin G w ρ (2*z) R) (ok : A → (X × X → ℝ) → Prop)
    (ho : ∀ a, LocalCommon G (ok a) ρ z) :
    (∑ a, q a * (univ.filter fun y => ok a (w y)).card) /
      (Fintype.card (Strings N) : ℝ) ≤ two (-(N:ℝ)+R) := by
  exact independent q hq hm (fun a => univ.filter fun y => ok a (w y))
    (fun a => local_menu_bound hz ht (ho a))

end DirectedSteiner.Lower

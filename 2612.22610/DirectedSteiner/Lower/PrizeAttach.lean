import DirectedSteiner.Lower.PrizeTrial
import DirectedSteiner.Lower.PrizeCut

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem attach_bound {p : V → ℝ} {v : V} {A : Arcs V} {D R : ℝ}
    (hp : ∀ t ∈ G.terminals, 0 ≤ p t) (hd : 0 < D) (hv : inside G c R v)
    (ha : A ⊆ (ball G c R v).arcs) (hpos : 0 < value (ball G c R v) p A) :
    let B := attach G c (ball G c R v) p A D
    B ⊆ G.arcs ∧ c.bill B ≤ R + D ∧
    value (ball G c R v) p A ≤ (1 + 2*c.bill A / D) * value G p B := by
  let H := ball G c R v
  have hcut : ∃ x, isCut H c p A D x := by
    obtain ⟨S,hs,_,⟨w,E,hr,hE,hc,hcov⟩,hval⟩ := cut_tree (c:=c) (G:=H) hd hp hpos
    let F : Net V := ⟨w,H.terminals,E⟩
    have sub : S ⊆ hits F E := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (hs hx)).1,hcov x hx⟩
    have hg : gain p S ≤ value F p E :=
      sum_le_sum_of_subset_of_nonneg sub fun x hx _ => hp x (mem_filter.mp hx).1
    exact ⟨(w,E),hr,hE,hc,hval.trans (mul_le_mul_of_nonneg_left hg (by positivity))⟩
  dsimp only
  rw [attach,dite_eq_left hcut]
  let x := hcut.choose
  let F : Net V := ⟨x.1,H.terminals,x.2⟩
  obtain ⟨hr,hsub,hcost,hval⟩ : isCut H c p A D x := hcut.choose_spec
  have hw := ball_closed hv (hr.mono ha)
  obtain ⟨he,hreach,_⟩ := G.route_spec c G.root x.1 hw.1
  let E := G.route c G.root x.1 ∪ x.2
  have sub : hits F x.2 ⊆ hits G E := by
    intro y hy
    obtain ⟨ht,hr'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ht,concatenate hreach hr' subset_union_left subset_union_right⟩
  have hg : value F p x.2 ≤ value G p E :=
    sum_le_sum_of_subset_of_nonneg sub fun y hy _ => hp y (mem_filter.mp hy).1
  have hp' : 0 ≤ value F p x.2 := sum_nonneg fun y hy => hp y (mem_filter.mp hy).1
  have hq : 0 ≤ 2*c.bill A / D :=
    div_nonneg (mul_nonneg (by norm_num) (c.nonneg _)) hd.le
  exact ⟨union_subset he (hsub.trans (ha.trans (filter_subset _ _))),
    (c.union _ _).trans (add_le_add hw.2 hcost),
    hval.trans (mul_le_mul (add_le_add le_rfl (Nat.floor_le hq)) hg hp' (by positivity))⟩

end DirectedSteiner.Rounding.Prize

import DirectedSteiner.Lower.PrizeSearch

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem search_transfer {p : V → ℝ} {k : ℕ} {B cap β : ℝ} {s : Scales}
    (hp : ∀ t ∈ G.terminals, 0 ≤ p t) (hk : G.terminals.card ≤ k)
    (hb : 0 ≤ B) (hu : B ≤ cap) (hr : 1 ≤ β) (h : handles G c k j B cap β s) :
    guarantee G c p B cap (2*β) (search G c p k j B cap s) := by
  let pool := (candidates G c p k j B s).filter fun Y => Y ⊆ G.arcs ∧ c.bill Y ≤ cap
  have he : pool.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_insert_self ..,empty_subset _,?_⟩⟩
    simpa [Cost.bill] using hb.trans hu
  let Y := search G c p k j B cap s
  have best : Y ∈ pool ∧ ∀ Z ∈ pool, value G p Z ≤ value G p Y := by
    have hY : Y = (exists_max_image pool (value G p) he).choose := dite_eq_left he
    rw [hY]
    exact (exists_max_image pool (value G p) he).choose_spec
  have hβ : 0 ≤ β := zero_le_one.trans hr
  have hY : 0 ≤ value G p Y := sum_nonneg fun x hx => hp x (mem_filter.mp hx).1
  obtain ⟨hleg,hcap⟩ := (mem_filter.mp best.1).2
  refine ⟨hleg,hcap,?_⟩
  intro A ha hc
  rcases prize_start (c:=c) (B:=B) hp with hz|⟨t,ht,hp',hb',hr',hcost,hgain⟩
  · rw [hz A ha hc]
    exact mul_nonneg (by positivity) hY
  have ht' : t ∈ G.terminals := (mem_filter.mp ht).1
  have hk' : 0 < k := (card_pos.mpr ⟨t,ht'⟩).trans_le hk
  let f := restricted G c B p
  let q := floorPrize (p t) k f
  have selected (Z : Arcs V) (hz : Z ∈ options G c q k j s)
      (hz' : Z ⊆ G.arcs) (hz'' : c.bill Z ≤ cap) : value G p Z ≤ value G p Y :=
    best.2 Z (mem_filter.mpr ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨t,ht',hz⟩),hz',hz''⟩)
  by_cases hm : p t ≤ value G p A
  · obtain ⟨Z,hz,hz',hz'',hzq⟩ := h q (scale_prizes hp' hk' hk hb').1 A ha hc
    have hel := eligible_hits (c:=c) (B:=B) hp
    have heq : value G f A = value G p A := (hel.2 A ha hc).2
    have hcmp : value G f A ≤ 2*β * value G f Z :=
      recover_scale hp' hk' hk hb' (filter_subset _ _) (filter_subset _ _)
        (hm.trans_eq heq.symm) hβ hzq
    exact heq.symm.trans_le (hcmp.trans (mul_le_mul_of_nonneg_left
      ((hel.1 Z).trans (selected Z hz hz' hz'')) (by positivity)))
  · have hz : G.route c G.root t ∈ options G c q k j s :=
      mem_union_right _ (mem_biUnion.mpr ⟨t,mem_univ _,mem_union_left _ (mem_insert_self ..)⟩)
    exact (le_of_not_ge hm).trans (hgain.trans
      ((selected _ hz hr' (hcost.trans hu)).trans (le_mul_of_one_le_left hY (by linarith))))

end DirectedSteiner.Rounding.Prize

import DirectedSteiner.Lower.WaitBalance
import DirectedSteiner.Lower.WaitMonomial
import DirectedSteiner.Lower.WaitRecover

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow.Early
open Matrix

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {X T : Type} [Fintype X] [Fintype T] (G : Layered X Empty) (t : T ↪ X)

omit [Fintype T] in
private theorem from_rows {G : Layered X T} (hh : 0 < G.height)
    {y : Moments X T} (unit : y ∅ = 1)
    (mh : ∀ A : Finset (Var X T), A.card ≤ G.height+1 →
      ∀ r, 0 ≤ affine G (positive y A) r)
    (t : T) : Lifted G t (mixed y t) := by
  let M := fun A B : Arcs X =>
    (A.image fun e => ((none : Option T),e)) ∪ (B.image fun e => (some t,e))
  let u (A B : Arcs X) := positive y (M A B)
  have yu (A B : Arcs X) : u A B none = mixed y t A B := rfl
  have yx (A B : Arcs X) (e : X × X) :
      u A B (some (none,e)) = mixed y t (insert e A) B := by
    simp only [u,M,positive,mixed,image_insert,insert_union]
  have yf (A B : Arcs X) (e : X × X) :
      u A B (some (some t,e)) = mixed y t A (insert e B) := by
    simp only [u,M,positive,mixed,image_insert,union_insert]
  have row (A B : Arcs X) (hab : A.card + B.card ≤ G.height+1) (r : Row X T) :
      0 ≤ affine G (u A B) r := by
    apply mh
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
      hab)
  have balance (B : Arcs X) (hb : B.card ≤ G.height) (v : X) :
      (∑ e ∈ outgoing G v, mixed y t ∅ (insert e B)) -
      (∑ e ∈ incoming G v, mixed y t ∅ (insert e B)) -
      (if v = G.root then mixed y t ∅ B else 0) +
      (if v = G.term t then mixed y t ∅ B else 0) = 0 := by
    have hlen : (∅ : Arcs X).card+B.card ≤ G.height+1 := by rw [card_empty]; omega
    have hp := row ∅ B hlen (.inr (.inr (.inr (.inr (true,t,v)))))
    have hn := row ∅ B hlen (.inr (.inr (.inr (.inr (false,t,v)))))
    simp only [affine,ite_true,Bool.false_eq_true,ite_false,yf,yu] at hp hn
    exact le_antisymm (neg_nonneg.mp hn) hp
  have hunit : mixed y t ∅ ∅ = 1 := by simp [mixed,unit]
  refine ⟨hunit,?_,?_,?_,?_,?_,?_⟩
  · intro A B hab
    exact row A B hab (.inl ())
  · intro A B hab e _
    have hh' := row A B (by omega) (.inr (.inr (.inl (t,e))))
    simpa only [affine,yx,yf,sub_nonneg] using hh'
  · intro A B hab e _
    have hh' := row A B (by omega) (.inr (.inl (false,none,e)))
    simpa only [affine,Bool.false_eq_true,ite_false,yx,yu,sub_nonneg] using hh'
  · intro A B hab v _
    have hh' := row A B (by omega) (.inr (.inr (.inr (.inl v))))
    simpa only [affine,yx,yu,sub_nonneg] using hh'
  · have no : incoming G G.root = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hv : e.2 = G.root := (mem_filter.mp he).2
      have hup : G.rank e.2 = G.rank e.1 + 1 := G.up (G.mem_arcs.mp (mem_filter.mp he).1)
      rw [hv,G.start] at hup
      omega
    have ne : G.root ≠ G.term t := by
      intro he
      have h' := G.start
      rw [he,G.finish] at h'
      omega
    simpa [no,ne,hunit,sub_eq_zero] using balance ∅ (by simp) G.root
  · intro B hb v hv ht
    simpa [hv,ht,sub_eq_zero] using balance B hb v

private theorem early_row {d : ℕ} {y : Moments X T} (h : earlySA G t d y ∨ earlySOS G t d y)
    (A : Finset (Var X T)) (ha : A.card ≤ d) (r : Row X T) :
    0 ≤ rows G t (positive y A) r := by
  rcases h with h|h
  · have he : literal y A ∅ = positive y A := by funext v; simp [literal]
    rw [← he]
    exact h.2 A ∅ (by simpa using ha) r
  · let i : Mono (Var X T) d := ⟨A,ha⟩
    have hh := Cone.qpos (h.2 r) (Pi.single i 1)
    rw [Cone.q,single_one_dotProduct,mulVec_single_one] at hh
    change 0 ≤ rows G t (positive y (A ∪ A)) r at hh
    rw [union_self] at hh
    exact hh

theorem padded_lift {d : ℕ} (hd : G.height+1 ≤ d) (hh : 0 < G.height)
    {y : Moments X T} (h : earlySA G t d y ∨ earlySOS G t d y)
    (i : T) : Lifted (network G t) i (mixed (inflate G t y) i) := by
  refine from_rows (G:=network G t) (y:=inflate G t y) hh ?_ ?_ i
  · exact (inflate_unit G t y).trans (h.elim And.left And.left)
  intro S hS r
  rw [inflate_row]
  split
  · rw [any_eq]
    have hcard : (takeOld G S).card ≤ d :=
      card_image_le.trans ((card_filter_le _ _).trans (hS.trans hd))
    have hr := extend_feasible G t _ (early_row G t h _ hcard) r
    rw [Subsingleton.elim (Fintype.ofInjective t t.injective) (inferInstance : Fintype T)] at hr
    exact hr
  · obtain ⟨L,hL⟩ := affine_linear (network G t)
    rw [← hL,map_zero]
    exact le_rfl

theorem early_levels_suffice (ht : 0 < Fintype.card T) (hh : 0 < G.height)
    (hs : ∀ i, Reach G.root G.arcs (t i))
    {d : ℕ} (hd : G.height+1 ≤ d) {y : Moments X T} (h : earlySA G t d y ∨ earlySOS G t d y)
    (c : Rounding.Cost X) :
    ∃ B, G.Valid B ∧ (∀ i, Reach G.root B (t i)) ∧
      c.bill B ≤ (((G.height:ℝ)+1)*((Nat.clog 2 (Fintype.card T):ℝ)+1)+1) * oldBill G y c := by
  obtain ⟨hv,hs',hb⟩ := round_lifted (G:=network G t) ht hh (padded_spans G t hs)
    (padded_lift G t hd hh h) (cost G c)
  obtain ⟨ha,hb',hc⟩ := wait_recovery G t hv hs' c
  rw [original_bill G t y _ (inflate_single G t y) c] at hb
  exact ⟨_,ha,hb',hc.trans hb⟩

end DirectedSteiner.Lower.Flow.Early

import DirectedSteiner.Lower.WidthStrategy

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models Cslib.Communication.Lifting

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

private theorem block_power {v : ℕ} (hv : 2 ≤ v) :
    2^(1000 * Nat.clog 2 v) ≤ v^2000 := by
  have hl : 1 ≤ Nat.clog 2 v := Nat.clog_pos (by decide : 1 < 2) hv
  have hm : 2^Nat.clog 2 v ≤ v^2 := by
    have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < v from hv)
    have h : 2^Nat.clog 2 v = 2^(Nat.clog 2 v - 1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel hl]
    rw [h, sq]
    exact Nat.mul_le_mul hp.le hv
  rw [show (2000 : ℕ) = 2 * 1000 by rfl]
  generalize (1000 : ℕ) = k
  rw [mul_comm k, pow_mul, pow_mul v]
  exact Nat.pow_le_pow_left hm k

theorem index_dag {I B W : Type} [Fintype W] {m N n : ℕ}
    (R : B → Bits I → Prop) (e : I ↪ Fin n) (hm : m ≤ N)
    (f : W → (I → Fin N) → ℝ) (g : W → Table I N → ℝ)
    (H : Search ((I → Fin N) × Table I N) B W
        (fun b xy => R b (readTable xy.1 xy.2))
        (fun a xy => f a xy.1 > g a xy.2)) :
    Nonempty (TriangleDag (Cslib.Communication.Lifting.lift (m := m) (encodedRelation R e))
      (Fintype.card W)) := by
  let cast := Fin.castLE hm
  have inj : Function.Injective cast := Fin.castLE_injective hm
  let X := fun (x : Fin n → Fin m) (j : I) => cast (x (e j))
  let Y := fun (y : Fin n → Fin m → Bool) (j : I) =>
    Function.extend cast (fun a => booleanBit (y (e j) a)) 0
  refine real_triangles _ (fun w x => f w (X x)) (fun w y => g w (Y y))
    ⟨H.root, fun z => H.full (X z.1,Y z.2), H.height, ?_⟩
  intro w
  rcases H.step w with ⟨b,h⟩ | ⟨u,v,hu,hv,cover⟩
  · refine Or.inl ⟨b,?_⟩
    rintro ⟨x,y⟩ hxy
    have bits : readTable (X x) (Y y) = fun j => booleanBit (y (e j) (x (e j))) :=
      funext fun j => inj.extend_apply (fun a => booleanBit (y (e j) a)) 0 (x (e j))
    have hb : R b (readTable (X x) (Y y)) := h (X x,Y y) hxy
    rw [bits] at hb
    exact hb
  · exact Or.inr ⟨u,v,hu,hv,fun z => cover (X z.1,Y z.2)⟩

theorem ggks : ∃ L : GGKS, L.C = 2000 ∧ L.c = 1 ∧ L.threshold = 2 := by
  refine ⟨⟨2000, by decide, 1, zero_lt_one, 2, ?_⟩, rfl, rfl, rfl⟩
  intro A B W _ _ _ w v m R hcard hv hm htotal hhard f g H
  rw [one_mul, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · rw [hw, pow_zero]
    exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos_iff.mpr ⟨H.root⟩)
  let e : A ↪ Fin v := (Fintype.equivFinOfCardEq hcard).toEmbedding
  have hblock : 2^(1000*Nat.clog 2 v) ≤ m := (block_power hv).trans_eq hm.symm
  obtain ⟨D⟩ := index_dag R e hblock f g H
  obtain ⟨S⟩ := width_strategy e hhard
  have hwv : w ≤ v := (width_lt htotal hhard).le.trans_eq hcard
  have hlo := triangle_lower S hv hw hwv D
  have hnat : v^w ≤ Fintype.card W := by
    apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) v) w).trans
    rw [← pow_mul]
    exact hlo.le
  exact_mod_cast hnat

end DirectedSteiner.Lower

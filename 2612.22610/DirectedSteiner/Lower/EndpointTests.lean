import DirectedSteiner.Lower.TestCalculus

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem row_bounds {p : I → Endpoint.Point V}
    (h : ∀ i, (p i []).Bounds) :
    Tests (2 + Fintype.card V * 2) (fun w => (combineRows w p []).Bounds) := by
  have lo := Tests.pos (fun i => (p i []).cap) (fun i => (h i).lo)
  have hi := Tests.le (fun i => (p i []).cap) (fun _ => 1) (fun i => (h i).hi)
  have hm := Tests.all (n:=2) (univ : Finset V)
    (fun t w => 0 ≤ (combineRows w p []).mass t ∧
      (combineRows w p []).mass t ≤ (combineRows w p []).cap) (fun t _ =>
        (Tests.pos (fun i => (p i []).mass t) (fun i => ((h i).mass t).1)).both
          (Tests.le (fun i => (p i []).mass t) (fun i => (p i []).cap)
            (fun i => ((h i).mass t).2)))
  refine ((lo.both hi).both hm).imp (by simp) ?_
  intro w hw hh
  exact ⟨hh.1.1,hh.1.2.trans_eq (mix_const w hw 1),fun t => hh.2 t (mem_univ _)⟩

omit [Fintype V] in
private theorem merged {p : I → Endpoint.Point V} {u : I → ℝ}
    (h : ∀ i, p i [] = Endpoint.Row.both (u i)
      (Endpoint.left (p i) []) (Endpoint.right (p i) [])) (w : I → ℝ) :
    combineRows w p [] = Endpoint.Row.both (mix w u)
      (Endpoint.left (combineRows w p) []) (Endpoint.right (combineRows w p) []) := by
  simp only [Endpoint.left,Endpoint.right] at h ⊢
  simp only [combineRows,h,Endpoint.Row.both,mix,Pi.add_apply,mul_add,sum_add_distrib]
  unfold blend
  simp only [mix,Pi.add_apply,mul_add,sum_add_distrib]
  rfl

theorem system_tests {E : Endpoint.System V} {p : I → Endpoint.Point V}
    (h : ∀ i, E.Valid G (p i)) :
    Tests (rowSpace (Fintype.card V) * E.size)
      (fun w => E.Valid G (combineRows w p)) := by
  induction E generalizing p with
  | dead =>
    refine Tests.imp (P:=fun _ => True) (Tests.zero fun _ _ => trivial) (Nat.zero_le _) ?_
    intro w _ _
    simp only [Endpoint.System.Valid] at h ⊢
    simp [combineRows,h,Endpoint.Row.blank,mix]
    refine ⟨rfl,?_⟩
    funext e
    simp [blend,mix]
  | edge v z =>
    have hr := row_bounds (p:=p) (fun i => (h i).1)
    have hf := Tests.flow (G:=G) (u:=v) (v:=z)
      (z:=fun i => (p i []).cap) (y:=fun i => (p i []).flow) (fun i => (h i).2.2)
    refine (hr.both hf).imp ?_ ?_
    · rw [Endpoint.System.size,mul_one]
      unfold rowSpace
      omega
    · intro w _ hh
      refine ⟨hh.1,?_,hh.2⟩
      intro t ht
      simp [combineRows,mix,fun i => (h i).2.1 t ht]
  | choice a b ia ib =>
    have ha := ia (p:=fun i => Endpoint.left (p i)) (fun i => (h i).1)
    have hb := ib (p:=fun i => Endpoint.right (p i)) (fun i => (h i).2.1)
    have hr := row_bounds (p:=p) (fun i => (h i).2.2.1)
    refine ((ha.both hb).both hr).imp ?_ ?_
    · rw [Endpoint.System.size,mul_add,mul_add,mul_one]
      unfold rowSpace
      omega
    · intro w _ hh
      refine ⟨hh.1.1,hh.1.2,hh.2,?_⟩
      have hs := merged (p:=p) (u:=fun i => (Endpoint.left (p i) []).cap +
        (Endpoint.right (p i) []).cap) (fun i => (h i).2.2.2) w
      simp only [mix,mul_add,sum_add_distrib] at hs
      exact hs
  | joint a b ia ib =>
    have ha := ia (p:=fun i => Endpoint.left (p i)) (fun i => (h i).1)
    have hb := ib (p:=fun i => Endpoint.right (p i)) (fun i => (h i).2.1)
    have hr := row_bounds (p:=p) (fun i => (h i).2.2.1)
    refine ((ha.both hb).both hr).imp ?_ ?_
    · rw [Endpoint.System.size,mul_add,mul_add,mul_one]
      unfold rowSpace
      omega
    · intro w _ hh
      refine ⟨hh.1.1,hh.1.2,hh.2,?_,?_,?_⟩
      · exact congrArg (mix w) (funext fun i => (h i).2.2.2.1)
      · exact congrArg (mix w) (funext fun i => (h i).2.2.2.2.1)
      · exact merged (p:=p) (u:=fun i => (p i []).cap) (fun i => (h i).2.2.2.2.2) w

theorem endpoint_tests {s : ℕ} {p : I → Endpoint.Point V} {x : I → Vector V}
    (h : ∀ i, Endpoint.LP G s (x i) (p i)) :
    Tests (rowSpace (Fintype.card V) * (Endpoint.system G s).size + Fintype.card V ^ 2)
      (fun w => G.Base (blend w x) → Endpoint.LP G s (blend w x) (combineRows w p)) := by
  have hs := system_tests (p:=p) (fun i => (h i).valid)
  have hc := Tests.all (n:=1) G.arcs
    (fun e w => (combineRows w p []).flow e ≤ blend w x e)
    (fun e he => Tests.le (fun i => (p i []).flow e) (fun i => x i e)
      (fun i => (h i).charge e he))
  refine (hs.both hc).imp ?_ ?_
  · rw [mul_one]
    exact Nat.add_le_add_left (arc_count G) _
  · intro w hw hh hbase
    refine ⟨hbase,hh.1,?_,?_,hh.2⟩
    · simp only [combineRows,fun i => (h i).unit,mix_const w hw]
    · intro t ht
      simp only [combineRows,fun i => (h i).full t ht,mix_const w hw]

end DirectedSteiner.Rounding.FiniteLP

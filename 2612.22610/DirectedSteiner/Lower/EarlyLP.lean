import DirectedSteiner.Lower.FiniteAssembly
import DirectedSteiner.Lower.EarlyPaths
import DirectedSteiner.Lower.EarlyCharge
import DirectedSteiner.Lower.UniformProduct

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.FiniteLP

variable {I V : Type} [Fintype I] [Fintype V] {G : Net V}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem paid {S : Shape} {r : V → ℕ} {x : I → Vector V} {C : I → Copy V}
    (h : ∀ i, LayerPlan G r S (x i) (C i)) :
    Tests (S.levels*G.arcs.card) (fun w => ∀ l, l < S.levels → ∀ e ∈ G.arcs,
      (∑ p ∈ words V (l+1), (combo w C).flow p e) ≤ if r e.1 = l then blend w x e else 0) := by
  have a (l : ℕ) (hl : l < S.levels) (e) (he : e ∈ G.arcs) :
      Tests 1 (fun w =>
        (∑ p ∈ words V (l+1), (combo w C).flow p e) ≤ if r e.1 = l then blend w x e else 0) := by
    have t := Tests.le (fun i => ∑ p ∈ words V (l+1), (C i).flow p e)
      (fun i => if r e.1 = l then x i e else 0) (fun i => (h i).2.2 l hl e he)
    refine t.imp le_rfl ?_
    intro w _ ht
    simp only [mix,mul_sum] at ht
    rw [sum_comm] at ht
    by_cases hh : r e.1 = l <;> simpa only [combo,blend,mix,hh,ite_true,ite_false,
      mul_zero,sum_const_zero] using ht
  have b (l) (hl : l ∈ range S.levels) := Tests.all G.arcs _ (fun e he => a l (mem_range.mp hl) e he)
  have t := Tests.all (range S.levels) _ b
  rw [card_range,mul_one] at t
  exact t.imp le_rfl (fun _ _ H l hl => H l (mem_range.mpr hl))

private theorem enough (n k H : ℕ) (hk : k ≤ n) (hn : 2 ≤ n)
    (hv : Fintype.card V = n) :
    n^2 + (2*n^2*(1+k) + (rowSpace n * indices V H + H*G.arcs.card)) ≤ n^(H+12) := by
  have hgeom (d : ℕ) : indices V d ≤ 2*n^d := by
    induction d with
    | zero => simp [indices,num_words]
    | succ d ih =>
      unfold indices at *
      rw [sum_range_succ,num_words,hv]
      have := Nat.mul_le_mul_right (n^d) hn
      rw [pow_succ]
      nlinarith
  have hh : H ≤ n^H := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  have he : G.arcs.card ≤ n^2 := by rw [← hv]; exact arc_count _
  have hr : rowSpace n ≤ 20*n^2 := by unfold rowSpace; nlinarith
  have hi : 1 ≤ n^H := Nat.one_le_pow _ _ (by omega)
  have hbase : n^2 + 2*n^2*(1+k) ≤ 4*n^3 := by
    have := Nat.mul_le_mul_left (n^2) hk
    have := Nat.mul_le_mul_left (n^2) hn
    nlinarith
  have hpow : 45*n^3 ≤ n^12 := by
    rw [show 12 = 9+3 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 45 ≤ 2^9).trans (Nat.pow_le_pow_left hn _))
  calc
    _ = (n^2 + 2*n^2*(1+k)) + rowSpace n * indices V H + H*G.arcs.card := by ring
    _ ≤ (4*n^3)*n^H + 20*n^2*(2*n^H) + n^H*n^2 :=
      Nat.add_le_add (Nat.add_le_add (hbase.trans (Nat.le_mul_of_pos_right _ hi))
        (Nat.mul_le_mul hr (hgeom H))) (Nat.mul_le_mul hh he)
    _ ≤ n^H*(45*n^3) := by nlinarith [Nat.mul_le_mul_left (n^H*n^2) hn]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hpow

theorem padded_lp {H : ℕ} {r : V → ℕ} (hh : 0 < H) (ht : G.terminals.Nonempty)
    (hn : 2 ≤ Fintype.card V) (hr : Ranked G r H) :
    Represents G (Fintype.card V ^ (H+12))
      (fun x => (∃ C, LayerPlan G r (fixed G.terminals.card hh) x C) ∧
        RoundsTo G (((H:ℝ)+1) * batches G.terminals.card + 1) x) := by
  let n := Fintype.card V
  let k := G.terminals.card
  let S := fixed k hh
  let m := 2*n^2*(1+k) + (rowSpace n * indices V H + H*G.arcs.card)
  have h : Represents G (n^2+m) (fun x => ∃ C, LayerPlan G r S x C) := by
    refine project ?_
    intro J _ A ha
    have ex (i : J) : ∃ C, LayerPlan G r S (incidence (A i)) C := by
      obtain ⟨P,hp⟩ := padded_paths (S:=S) hr (ha i)
      exact padded_exact (ha i) ht hp
    choose C hc using ex
    have hb := base_tests fun i => (hc i).1
    have hcopies := copy_tests fun i => (hc i).2.1
    exact (hb.both (hcopies.both (paid hc))).imp le_rfl fun w _ h => ⟨combo w C,h⟩
  refine h.imp (enough n k H (card_le_univ _) hn rfl) ?_
  rintro x ⟨C,hC⟩
  exact ⟨⟨C,hC⟩,fun c => ⟨_,padded_bound hC c⟩⟩

end DirectedSteiner.Rounding.FiniteLP

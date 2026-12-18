import DirectedSteiner.Lower.Selection
import DirectedSteiner.Lower.ParityStrategy
import DirectedSteiner.Lower.FullRange

noncomputable section
open Filter Finset
open scoped Classical
namespace DirectedSteiner.Lower.Blocks
open Models

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

private theorem shattered_bound {I W : Type} [Fintype I] [Fintype W] {p d N M K : ℕ}
    (S : Blocks I p d) (G : Circuit (S.Tuple N) W)
    (hp : 0 < p) (hd : 1 ≤ d) (hu : d ≤ Fintype.card I)
    (hv : Fintype.card I ≤ 2^K) (hK : 1 ≤ K) (hN : 2 ≤ N) (hM : 0 < M)
    (hfit : Fintype.card I * 2^(1000*K) ≤ M)
    (hsize : Fintype.card W ≤ 2^(K*d))
    (hP : ∀ x, G.accepts (S.positive x)) :
    (univ.filter fun x : Strings N => ¬ G.accepts (S.negative (fun _ => x))).card ≤ N^M := by
  apply few_strings _ hN hM
  intro incl ext hm he
  let n := 2^K
  let m := 2^(1000*Nat.clog 2 n)
  have hn : Nat.clog 2 n = K := Nat.clog_pow _ _ (by decide)
  have hn2 : 2 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) hK
  obtain ⟨pos⟩ : Nonempty (I ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hv)
  obtain ⟨place⟩ : Nonempty (I × Fin m ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by
      unfold m
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hn]
      exact hfit)
  -- Disjoint fibers of place allow one rejected string to supply all the tables.
  let X := fun (x : Fin n → Fin m) (j : I) => incl (place (j,x (pos j)))
  let fill := fun (y : Fin n → Fin m → Bool) =>
    Function.extend place (fun z => booleanBit (y (pos z.1) z.2)) (0 : Strings M)
  let Y := fun (y : Fin n → Fin m → Bool) (_ : I) => ext (fill y)
  have dagger : Nonempty (Cslib.Communication.Lifting.TriangleDag
      (Cslib.Communication.Lifting.lift (m:=m) (S.relation pos)) (Fintype.card W)) := by
    refine real_triangles _ (fun w x => G.val w (S.positive (X x)))
      (fun w y => G.val w (S.negative (Y y)))
      (G.triangles hp (fun x => S.positive (X x)) (fun y => S.negative (Y y))
        (fun _ => hP _) (fun y => (mem_filter.mp (hm (fill y))).2) _ ?_)
    intro i a x y ha hb
    have eq : a = S.history (X x) i := not_not.mp ha
    subst a
    have bits : readTable (X x) (Y y) = fun j => booleanBit (y (pos j) (x (pos j))) := by
      funext j
      change ext (fill y) (incl (place (j,x (pos j)))) = _
      rw [he]
      exact place.injective.extend_apply (fun z => booleanBit (y (pos z.1) z.2)) 0
        (j,x (pos j))
    have bad := (S.selected _ _ _).mp hb
    rw [bits] at bad
    exact bad
  obtain ⟨D⟩ := dagger
  obtain ⟨strategy⟩ := S.strategy pos
  have h := Cslib.Communication.Lifting.triangle_lower strategy hn2 hd (hu.trans hv) D
  rw [hn] at h
  exact h.not_ge hsize

private theorem large_indices {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop, 8000 ≤ a*L ∧ lg L ≤ a*L/8000 := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (8000/a)),
    ht.eventually ((Real.isLittleO_pow_logb_id_atTop (b:=2) (n:=1)).bound
      (by positivity : 0 < a/8000))] with L hL h
  change ‖lg L ^ 1‖ ≤ a/8000 * ‖(L:ℝ)‖ at h
  rw [pow_one,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ L)] at h
  exact ⟨(div_le_iff₀' ha).mp hL,
    ((le_abs_self (lg L)).trans h).trans_eq (by ring)⟩

theorem shared_rejections {«λ₀» : ℝ} (hl : 0 < «λ₀») (hu : «λ₀» < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ (I W : Type) [Fintype I] [Fintype W] (p d : ℕ)
      (S : Blocks I p d) (G : Circuit (S.Tuple (2^L)) W),
      0 < p → 1 ≤ d → d ≤ Fintype.card I → Fintype.card I ≤ L →
      (Fintype.card W:ℝ) ≤ two («λ₀»*L*d/8000) →
      (∀ x, G.accepts (S.positive x)) →
      ((univ.filter fun x : Strings (2^L) => ¬ G.accepts (S.negative (fun _ => x))).card:ℝ)
         ≤ two (two («λ₀»*L)) := by
  filter_upwards [large_indices hl] with L hL I W _ _ p d S G hp hd hi hiL hsize hP
  have hpos : 1 ≤ (L:ℝ) := by
    linarith only [hL.1,mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg L)]
  have hN : 2 ≤ 2^L := Nat.pow_le_pow_right (by decide : 0 < 2) (by exact_mod_cast hpos : 1 ≤ L)
  let K := ⌊«λ₀»*L/4000⌋₊
  have hlo : «λ₀»*L/8000 ≤ (K:ℝ) := by
    have hh : «λ₀»*L/4000 < (K:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hL.1,hh]
  have hK : 1 ≤ K := by exact_mod_cast (by linarith only [hL.1,hlo] : 1 ≤ (K:ℝ))
  have hhi : (K:ℝ) ≤ «λ₀»*L/4000 := Nat.floor_le (by positivity)
  have hn : L ≤ 2^K := by
    have h := (le_two (show (0:ℝ) < L by linarith)).mpr (hL.2.trans hlo)
    rw [two_nat] at h
    exact_mod_cast h
  have hv := hiL.trans hn
  let M := 2^K * 2^(1000*K)
  have hfit : Fintype.card I * 2^(1000*K) ≤ M := Nat.mul_le_mul_right _ hv
  have small : Fintype.card W ≤ 2^(K*d) := by
    have h : «λ₀»*L*d/8000 ≤ (↑(K*d:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      exact (show «λ₀»*L*d/8000 = «λ₀»*L/8000*d by ring).trans_le
        (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg d))
    have hh := hsize.trans (two_mono.monotone h)
    rw [two_nat] at hh
    exact_mod_cast hh
  have hs := shattered_bound S G hp hd hi hv hK hN (by unfold M; positivity) hfit small hP
  apply (Nat.cast_le (α:=ℝ)).mpr hs |>.trans
  rw [← pow_mul,Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  apply two_mono.monotone
  have hsum : L*M ≤ 2^(K+(K+1000*K)) := by
    apply (Nat.mul_le_mul_right _ hn).trans_eq
    unfold M
    rw [← pow_add,← pow_add]
  apply (Nat.cast_le (α:=ℝ)).mpr hsum |>.trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← two_nat]
  apply two_mono.monotone
  push_cast
  linarith only [hhi,hL.1]

end DirectedSteiner.Lower.Blocks

import DirectedSteiner.Lower.FreePrefix
import DirectedSteiner.Lower.RapidBoth

noncomputable section
open Filter
open scoped Classical
namespace DirectedSteiner.Lower

def LayerExclusion (g : ℝ → ℕ → ℝ) :=
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∃ B : ℕ,
  ∀ᶠ H : ℕ in atTop, ∀ n₀ : ℕ, ∃ (X T : Type) (fx : Fintype X) (ft : Fintype T)
    (G : Layered X T) (M : ℕ),
    letI : Fintype X := fx
    letI : Fintype T := ft
    let n := Fintype.card X
    n₀ ≤ n ∧ 2 ≤ n ∧ 0 < Fintype.card T ∧ G.height = H ∧ G.Spans G.arcs ∧
    1 ≤ M ∧ M ≤ n^B ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ (n:ℝ)^(c/((H:ℝ)*g A H)) →
      ∀ (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        (BoundedFormulation G M ρ r E ∨ BoundedLinearFormulation G M ρ r E) →
        (n:ℝ)^(c*H) ≤ (Fintype.card r:ℝ)

set_option maxHeartbeats 22000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem terminals_nonempty {X T : Type} [Fintype X] [Fintype T] {p g C M : ℕ}
    (G : Layered X T) (hp : 0 < p) (hx : 2 ≤ Fintype.card X)
    (hard : HardPrices G M p g C) : 0 < Fintype.card T := by
  by_contra! no
  have empty : IsEmpty T := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
  have cover : G.Spans ∅ := fun t => (empty.false t).elim
  have trivialLP : BoundedLinearFormulation G M 1 Unit ℝ := by
    refine ⟨0,0,fun _ => 0,?_⟩
    intro w _
    refine ⟨0,0,?_,?_⟩
    · intro A _ _ hmin
      rw [← hmin ∅ (Finset.empty_subset _) cover]
      simp
    · intro _ _ _ q hq
      simpa using hq ∅ (by intro u v h; simp at h) cover
  have hy : (1:ℝ)^(C*p*g) ≤ Fintype.card X := by rw [one_pow]; exact_mod_cast (show 1 ≤ Fintype.card X by omega)
  have h := hard 1 le_rfl hy Unit ℝ (.inr trivialLP)
  rw [Fintype.card_unit,one_pow] at h
  have := (Nat.le_self_pow hp.ne' _).trans h
  omega

private theorem prefix_power {x y k z : ℕ} {α : ℝ}
    (hx : 1 ≤ x) (hy : y ≤ x^2) (ha : 0 ≤ α) (he : 2*(α*k) ≤ z) :
    ((y:ℝ)^α)^k ≤ (x:ℝ)^z := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  have h : (y:ℝ) ≤ (x:ℝ)^2 := by exact_mod_cast hy
  apply (Real.rpow_le_rpow (by positivity) h (by positivity)).trans
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
  simpa only [Nat.cast_ofNat] using he

private theorem padded_prices {x y p C H k : ℕ} {g ρ : ℝ}
    (hx : 1 ≤ x) (hy : y ≤ x^2) (hC : 0 < C)
    (hp : p ≤ H) (hH : 0 < H) (hG : 0 < g) (hk : (k:ℝ) ≤ 2*g)
    (hr : 1 ≤ ρ) (hr' : ρ ≤ (y:ℝ)^((1/(8*(C:ℝ)))/((H:ℝ)*g))) :
    ρ^(C*p*k) ≤ (x:ℝ) := by
  apply (pow_le_pow_left₀ (zero_le_one.trans hr) hr' _).trans
  have he : 2*(1/(8*(C:ℝ))/((H:ℝ)*g)*(↑(C*p*k:ℕ):ℝ)) ≤ (1:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ 2*(1/(8*(C:ℝ))/((H:ℝ)*g)*((C:ℝ)*H*(2*g))) := by gcongr
      _ = 1/2 := by field_simp; ring
      _ ≤ _ := by norm_num
  simpa only [pow_one] using prefix_power (z:=1) hx hy (by positivity)
    (by simpa only [Nat.cast_one] using he)

private theorem padded_size {x y p C H r : ℕ}
    (hx : 1 ≤ x) (hy : y ≤ x^2) (hC : 0 < C) (hp : H ≤ 4*p) (hr : x^p ≤ r^C) :
    (y:ℝ)^(1/(8*(C:ℝ))*H) ≤ r := by
  apply le_of_pow_le_pow_left₀ hC.ne' (by positivity)
  apply le_trans _ (show (x:ℝ)^p ≤ (r:ℝ)^C by exact_mod_cast hr)
  apply prefix_power hx hy (by positivity)
  calc
    _ = (H:ℝ)/4 := by field_simp; ring
    _ ≤ _ := by linarith only [show (H:ℝ) ≤ 4*p by exact_mod_cast hp]

private theorem depth_transfer {g : ℝ → ℕ → ℝ} {A : ℝ} {C : ℕ}
    (ha : 0 < A) (hc : 0 < C)
    (hg : ∀ p H : ℕ, 4 ≤ p → p ≤ H → 1 ≤ g A p ∧ g A p ≤ g A H)
    (hmodels : ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, let p := 6*q
                 let k := ⌈g A p⌉₊
                 (C:ℝ)*p*k*lg p ≤ L → Heights p k L C) :
    LayerExclusion g := by
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp hmodels
  refine ⟨A,1/(8*C),ha,by positivity,C,?_⟩
  filter_upwards [eventually_ge_atTop (12*q₀+25)] with H hh n₀
  let q := (H-1)/12
  let p := 6*q
  let k := ⌈g A p⌉₊
  have hq : q₀ ≤ q := by unfold q; omega
  have hp : 4 ≤ p := by unfold p q; omega
  have hpH : 2*p+1 ≤ H := by unfold p q; omega
  have hHp : H ≤ 4*p := by unfold p q; omega
  have hH : 0 < H := by omega
  have hg' := hg p H hp (by omega)
  have hgH : 0 < g A H := zero_lt_one.trans_le (hg'.1.trans hg'.2)
  have hk : (k:ℝ) ≤ 2*g A H := (Tradeoff.round_up hg'.1).trans
    (mul_le_mul_of_nonneg_left hg'.2 (by norm_num))
  obtain ⟨L,hL⟩ := exists_nat_gt ((C:ℝ)*p*k*lg p)
  let l := L+H+n₀
  have hl : (C:ℝ)*p*k*lg p ≤ l := hL.le.trans (Nat.cast_le.mpr (by unfold l; omega))
  obtain ⟨X,T,fx,ft,G,M,hn,_,hs,hm,hM,hheight,hard⟩ := hq₀ q hq l hl false
  let _ := fx
  let _ := ft
  change G.height = 2*p+1 at hheight
  let h := H-(2*p+1)
  have hbase : L+H+n₀ ≤ Fintype.card X := Nat.lt_two_pow_self.le.trans hn
  have hx : 2 ≤ Fintype.card X := by omega
  have ht := terminals_nonempty G (by omega) hx hard
  obtain ⟨Y,fy,F,hy,hf,hspan,back⟩ := free_prefix G hs h
  let _ := fy
  have hxy : Fintype.card X ≤ Fintype.card Y := by omega
  have hy' : Fintype.card Y ≤ (Fintype.card X)^2 := by
    apply le_trans _ (show 2*Fintype.card X ≤ (Fintype.card X)^2 by nlinarith)
    unfold h at hy
    omega
  have hfh : F.height = H := by unfold h at hf; omega
  refine ⟨Y,T,fy,ft,F,M,by omega,by omega,ht,hfh,hspan,hm,
    hM.trans (Nat.pow_le_pow_left hxy _),?_⟩
  intro ρ hρ hρ' r E _ _ _ Z
  have price : ρ^(C*p*k) ≤ (Fintype.card X:ℝ) :=
    padded_prices (by omega) hy' hc (by omega) hH hgH hk hρ hρ'
  have lower := hard ρ hρ price r E (.inl (back M ρ r E (Z.elim id bounded_diagonal)))
  exact padded_size (by omega) hy' hc hHp lower

private theorem log_positive {p : ℕ} (hp : 4 ≤ p) : 2 ≤ lg p := by
  apply (two_le (by positivity)).mp
  rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
  exact_mod_cast hp

theorem layers_rapid :
    LayerExclusion (fun A H => two (A * (lg (lg (4*(H:ℝ))))^2)) := by
  obtain ⟨A,C,hA,hC,models⟩ := rapid_models (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  apply depth_transfer hA hC
  · intro p H hp h
    constructor
    · rw [← two_zero]
      exact two_mono.monotone (mul_nonneg hA.le (sq_nonneg _))
    · apply two_mono.monotone
      apply mul_le_mul_of_nonneg_left _ hA.le
      have hx : 2 ≤ lg (4*(p:ℝ)) := (log_positive hp).trans
        (log_mono (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) p]))
      apply pow_le_pow_left₀ (zero_le_one.trans (Encoding.log_one hx))
      exact log_mono (by linarith) (log_mono (by positivity) (by gcongr))
  · filter_upwards [models] with q h L p k hl
    exact (h L hl).2

theorem layers_basic :
    LayerExclusion (fun A H => two (A * Real.sqrt (lg H * lg (lg H)))) := by
  obtain ⟨A,C,hA,hC,models⟩ := simultaneous_models (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  apply depth_transfer hA hC
  · intro p H hp h
    constructor
    · rw [← two_zero]
      exact two_mono.monotone (mul_nonneg hA.le (Real.sqrt_nonneg _))
    · apply two_mono.monotone
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.sqrt_le_sqrt
      have hx := log_positive hp
      have hh : lg p ≤ lg H := log_mono (by positivity) (by exact_mod_cast h)
      exact mul_le_mul hh (log_mono (by linarith) hh)
        (zero_le_one.trans (Encoding.log_one hx)) (by linarith)
  · filter_upwards [models] with q h L p k hl
    exact (h L hl).2

end DirectedSteiner.Lower

import DirectedSteiner.Lower.RapidSupply

noncomputable section
open Finset Filter
open scoped Classical
namespace DirectedSteiner.Fixed
open Lower Decoding.Fast

set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 32768

private theorem enlarge_loss {p g : ℕ} {A : ℝ} (hp : 2 ≤ p)
    (hA : 0 < A) (hg : g ≤ rapidLoss A p) :
    201*(g:ℝ) ≤ two ((A+9)*(lg (lg (4*(p:ℝ))))^2) := by
  let y := (lg (lg (4*(p:ℝ))))^2
  have hy : 1 ≤ y := by
    apply one_le_pow₀
    apply Encoding.log_one
    apply (two_le (by positivity)).mp
    rw [show (2:ℝ) = 1+1 by norm_num,two_add,two_one]
    linarith only [show (2:ℝ) ≤ p by exact_mod_cast hp]
  have hlow : 1 ≤ two (A*y) := by
    rw [← two_zero]
    exact two_mono.monotone (by positivity)
  have hcast : (g:ℝ) ≤ ⌈two (A*y)⌉₊ := by exact_mod_cast hg
  calc
    201*(g:ℝ) ≤ two (A*y) * 512 := by
      linarith only [hlow,hcast,Nat.ceil_lt_add_one (two_nonneg (A*y))]
    _ = two (A*y+9) := by
      rw [two_add,show (9:ℝ) = ↑(9:ℕ) by norm_num,two_nat]
      norm_num
    _ ≤ _ := two_mono.monotone (show A*y+9 ≤ (A+9)*y by linarith)

private theorem graph_log_bounds {t u N H : ℕ} {B : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hN : 1 ≤ N) (hB : 201*(H:ℝ) ≤ B)
    (h₁ : t ≤ 2^H) (h₂ : u ≤ (N*2^H)^201) :
    lg t ≤ B ∧ lg u ≤ 201*lg (2*(N:ℝ)) + B := by
  constructor
  · apply le_trans _ (by linarith [Nat.cast_nonneg (α:=ℝ) H] : (H:ℝ) ≤ B)
    apply (le_two (by positivity)).mp
    rw [two_nat]
    exact_mod_cast h₁
  · have hc : (u:ℝ) ≤ ((N:ℝ)*2^H)^201 := by exact_mod_cast h₂
    apply (le_two (by positivity)).mp
    apply hc.trans
    rw [two_add,mul_comm 201,show (201:ℝ) = ↑(201:ℕ) by norm_num,← two_pow,
      two_log (by positivity),mul_pow]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) _ (by positivity)
      (by positivity)
    rw [← two_nat, two_pow]
    exact two_mono.monotone (by push_cast; linarith)

theorem realized_xorgraph :
    ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ᶠ p : ℕ in atTop, ∀ w : ℕ, 1 ≤ w →
      ∃ (P : Setup D (p^4) w) (fit : p^4 ≤ 2^P.d),
      ∀ s N : ℕ, ∀ hs : s ≤ p^4*w, 1 ≤ N →
      ∀ (V : Fin p → Type) [∀ i, Fintype (V i)] (Y : ∀ i, V i → Vec (ZMod 2) s),
      (∀ i, Fintype.card (V i) ≤ N) →
        let X := fun i v => pad P.f (Fixed.fits fit hs) (Y i v)
        let Q := P.code.game X P.enc P.reader
        let G := Q.unitGraph
        let K := P.code.budget X P.enc P.reader
        let loss := two (A*(lg (lg (4*(p:ℝ))))^2)
        (∀ x, G.degree x ≤ 3) ∧ (∀ U, G.cost U = U.card) ∧ G.Spans G.arcs ∧
        0 < K ∧ 0 < Fintype.card (Terminal p (Bundle P.m P.l P.W) (Query P.K P.d w)) ∧
        lg (Fintype.card (Terminal p (Bundle P.m P.l P.W) (Query P.K P.d w))) ≤ p*w*loss ∧
        lg (Fintype.card Q.UnitNode) ≤ 201*lg (2*(N:ℝ)) + p*w*loss ∧
        (∀ v : History V, (∑ i, Y i (v i)) = 0 →
          ∃ U, G.Tree U ∧ G.Spans U ∧ U.card ≤ K) ∧
        (∀ U, G.Valid U → G.Spans U → (U.card:ℝ) < K*(2:ℝ)^w / (3*((p:ℝ)+1)) →
          (Q.inspect (Q.denormalize U)).Nonempty) ∧
        (∀ U v, v ∈ Q.inspect (Q.denormalize U) → (∑ i, Y i (v i)) = 0) := by
  obtain ⟨D,A,hA,_,_,get⟩ := rapid_supply
  refine ⟨D,A+9,by positivity,?_⟩
  filter_upwards [get,eventually_ge_atTop (2:ℕ)] with p supply hp w hw
  obtain ⟨P,fit,hloss⟩ := supply.2.2.2 w hw
  refine ⟨P,fit,?_⟩
  intro s N hs hN V _ Y hv X Q G K loss
  have hp' : 0 < p := by omega
  obtain ⟨hdeg,hcost,hspan,hK,hcomplete,hdetect,hverify,_⟩ :=
    P.code.xorgraph X P.enc P.reader hp' P.hl P.hq
  have ht := (P.code.laws X P.enc P.reader hp' P.hl P.hq).terminals
  have hu : 0 < Fintype.card Q.UnitNode := Fintype.card_pos_iff.mpr ⟨G.root⟩
  obtain ⟨h₁,h₂⟩ := P.code.sizes X P.enc P.reader hp P.hl P.hq hN hv P.length P.alphabet
  have hB : 201*((p*w*Fixed.loss P.d P.l P.μ P.z:ℕ):ℝ) ≤ p*w*loss := by
    push_cast
    rw [← mul_assoc,mul_comm 201,mul_assoc]
    exact mul_le_mul_of_nonneg_left (enlarge_loss hp hA hloss) (by positivity)
  obtain ⟨hT,hU⟩ := graph_log_bounds ht hu hN hB h₁ ((le_max_left _ _).trans h₂)
  refine ⟨hdeg,hcost,hspan,hK,ht,hT,hU,?_,hdetect,?_⟩
  · intro v hz
    exact hcomplete v ((pad_sum P.f (Fixed.fits fit hs) (fun i => Y i (v i))).mpr hz)
  · intro U v h
    exact (pad_sum P.f (Fixed.fits fit hs) (fun i => Y i (v i))).mp (hverify U v h)

end DirectedSteiner.Fixed

import DirectedSteiner.Rounding.Rounds

/-! A choice between subtrees costs no joint depth. The weighted
identities remain true for zero capacities, without division by zero. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


namespace Gamble

variable {V : Type}

def rate (x u : ℝ) := max 0 (min 1 (x/u))

theorem rate_zero (x u : ℝ) : 0 ≤ rate x u := le_max_left ..
theorem rate_one (x u : ℝ) : rate x u ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem conserve {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) : u*rate x u = x := by
  rcases (hx.trans hu).eq_or_lt with he|he
  · rw [← he,zero_mul]; exact le_antisymm hx (hu.trans_eq he.symm)
  · rw [rate,min_eq_right ((div_le_iff₀ he).mpr (by linarith)),
      max_eq_right (by positivity),mul_div_cancel₀ _ he.ne']

def select (x u : ℝ) (a b : Gamble V) :=
  mix (rate x u) (rate_zero ..) (rate_one ..) a b

def cash (T : Finset V) (q : ℝ) (z : Moment V) :=
  z.price none + q*∑ t ∈ T, z.price (some t)

theorem cash_affine (T : Finset V) (q : ℝ) : Moment.Affine (cash T q) := by
  intro p a b
  simp only [cash,Moment.mix,sum_add_distrib,← mul_sum]
  ring

theorem average {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (a b : Gamble V)
    {f : Moment V → ℝ} (hf : Moment.Affine f) :
    u*f (select x u a b).mean = x*f a.mean + (u-x)*f b.mean := by
  rw [select,mean,hf,mul_add,← mul_assoc,conserve hx hu,← mul_assoc,
    mul_sub,mul_one,conserve hx hu]

theorem weighted {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (a b : Gamble V)
    (T : Finset V) (q : ℝ) :
    u*expected T q (select x u a b) = x*expected T q a + (u-x)*expected T q b :=
  average hx hu a b (cash_affine T q)

theorem sum_cost (a b : Gamble V) (T : Finset V) (q : ℝ) :
    expected T q (joint a b) = expected T q a + expected T q b := by
  simp only [expected,mean,Moment.joint,sum_add_distrib]; ring

def skip (V : Type) := pure (Packet.empty V)
def gate (x u : ℝ) (a : Gamble V) := select x u a (skip V)

@[simp] theorem zero_price (T : Finset V) (q : ℝ) : expected T q (skip V) = 0 := by
  simp [expected,skip,mean,Packet.stats,Packet.empty]

theorem gate_cost {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u)
    (a : Gamble V) (T : Finset V) (q : ℝ) :
    u*expected T q (gate x u a) = x*expected T q a := by
  rw [gate,weighted hx hu,zero_price,mul_zero,add_zero]

def Nonneg (g : Gamble V) := ∀ i, 0 ≤ g.mean.price i

theorem nonneg_skip : Nonneg (skip V) := fun _ => le_rfl

theorem Nonneg.joint {a b : Gamble V} (ha : a.Nonneg) (hb : b.Nonneg) :
    (a.joint b).Nonneg := fun i => add_nonneg (ha i) (hb i)

theorem Nonneg.select {a b : Gamble V} (ha : a.Nonneg) (hb : b.Nonneg) (x u : ℝ) :
    (Gamble.select x u a b).Nonneg := fun i =>
  add_nonneg (mul_nonneg (rate_zero ..) (ha i))
    (mul_nonneg (sub_nonneg.mpr (rate_one ..)) (hb i))

def Links (g : Gamble V) (G : Net V) (c : Cost V) (v : V) (Y : Finset V) :=
  ∀ z, g.Possible z → z.Good G c v Y

variable {a b : Gamble V} {G : Net V} {c : Cost V} {v w : V} {Y Z : Finset V}

theorem Links.select {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (hp : 0 < u)
    (ha : 0 < x → a.Links G c v Y) (hb : 0 < u-x → b.Links G c v Y) :
    (Gamble.select x u a b).Links G c v Y := by
  intro z hz
  cases hz with
  | left h h' => exact ha ((conserve hx hu) ▸ mul_pos hp h) _ h'
  | right h h' =>
    have he : u*(1-rate x u) = u-x := by rw [mul_sub,mul_one,conserve hx hu]
    exact hb (he ▸ mul_pos hp (sub_pos.mpr h)) _ h'

theorem links_skip : (skip V).Links G c v ∅ := by
  intro z h
  cases h
  exact Packet.empty_good

theorem Links.both (ha : a.Links G c v ∅) (hb : b.Links G c v ∅) :
    (a.joint b).Links G c v ∅ := by
  intro z hz
  cases hz with
  | joint hx hy => exact ((ha _ hx).both (hb _ hy)).weaken (empty_subset _)

theorem Links.append (ha : a.Links G c v (insert w Y)) (hb : b.Links G c w Z) :
    (a.joint b).Links G c v (Y ∪ Z) := by
  intro z hz
  cases hz with
  | joint hx hy => exact (ha _ hx).append (hb _ hy)

end Gamble
end DirectedSteiner.Rounding

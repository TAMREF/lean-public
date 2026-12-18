import DirectedSteiner.MasterCounting

/-! First and second moments and their two composition laws. A choice
mixes the alternatives. A joint node takes independent draws from both. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


variable {V : Type}

structure Moment (V : Type) where
  price : Option V → ℝ
  first : V → ℝ
  second : V → ℝ

namespace Moment

def mix (p : ℝ) (a b : Moment V) : Moment V where
  price i := p*a.price i + (1-p)*b.price i
  first i := p*a.first i + (1-p)*b.first i
  second i := p*a.second i + (1-p)*b.second i

def joint (a b : Moment V) : Moment V where
  price i := a.price i + b.price i
  first i := a.first i + b.first i
  second i := a.second i + b.second i + 2*a.first i*b.first i

def Affine (f : Moment V → ℝ) :=
  ∀ p a b, f (mix p a b) = p*f a + (1-p)*f b

@[ext] theorem ext {a b : Moment V} (e : ∀ i, a.price i = b.price i)
    (f : ∀ i, a.first i = b.first i) (g : ∀ i, a.second i = b.second i) : a = b := by
  obtain ⟨a,u,v⟩ := a
  obtain ⟨b,w,z⟩ := b
  have h₀ : a = b := funext e
  have h₁ : u = w := funext f
  have h₂ : v = z := funext g
  rw [h₀,h₁,h₂]

variable {f : Moment V → ℝ}

theorem joint_comm (x y : Moment V) : joint x y = joint y x := by
  ext i <;> simp only [joint] <;> ring

theorem Affine.right (h : Affine f) (c : Moment V) : Affine (fun x => f (joint x c)) := by
  intro p a b
  have he : joint (mix p a b) c = mix p (joint a c) (joint b c) := by
    ext i <;> simp only [joint,mix] <;> ring
  dsimp only
  rw [he,h]

theorem Affine.left (h : Affine f) (c : Moment V) : Affine (fun x => f (joint c x)) := by
  intro p a b
  simp only [joint_comm c]
  exact h.right c p a b

def miss (r : ℝ) (a : Moment V) (t : V) :=
  1 - 2*a.first t/r + a.second t/r^2

theorem miss_mixed (p r : ℝ) (a b : Moment V) (t : V) :
    miss r (mix p a b) t = p*miss r a t + (1-p)*miss r b t := by
  unfold miss
  simp only [mix,div_eq_mul_inv]
  ring

theorem miss_bound {a : Moment V} {t : V} {r : ℝ} (hr : 0 < r)
    (hf : a.first t = 1) (hs : a.second t ≤ r) :
    miss r a t ≤ 1 - 1/r := by
  rw [miss,hf]
  have he := div_le_div_of_nonneg_right hs (sq_nonneg r)
  rw [show r/r^2 = 1/r by field_simp] at he
  rw [mul_div_assoc]
  linarith

def charge (r : ℝ) (S : Finset V) (d : V → ℝ) (a : Moment V) :=
  a.price none + ∑ t ∈ S, (a.price (some t) + d t*miss r a t)

theorem charge_affine (r : ℝ) (S : Finset V) (d : V → ℝ) : Affine (charge r S d) := by
  intro p a b
  unfold charge
  rw [mul_add p,mul_add (1-p),add_add_add_comm (p*a.price none),mul_sum,mul_sum,← sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
  intro t _
  rw [miss_mixed]
  simp only [mix]
  ring

end Moment
end DirectedSteiner.Rounding

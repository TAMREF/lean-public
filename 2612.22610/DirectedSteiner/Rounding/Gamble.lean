import DirectedSteiner.Rounding.Moment

/-! A finite expression for independent products and local choices.
Only branches with positive weight can be selected. The fixing algorithm
needs the summaries of unprocessed subexpressions, not their supports. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding


abbrev Arcs (V : Type) := Finset (V × V)

structure Packet (V : Type) where
  price : Option V → ℝ
  score : V → ℝ
  take : Finset V → Arcs V

variable {V : Type}

namespace Packet

def join (a b : Packet V) : Packet V where
  price i := a.price i + b.price i
  score t := a.score t + b.score t
  take S := a.take S ∪ b.take S

def stats (a : Packet V) : Moment V := ⟨a.price,a.score,fun t => a.score t ^ 2⟩

def empty (V : Type) : Packet V := ⟨fun _ => 0,fun _ => 0,fun _ => ∅⟩

theorem joint (a b : Packet V) : (a.join b).stats = a.stats.joint b.stats := by
  ext i <;> simp only [stats,join,Moment.joint]
  ring

theorem square (a : Packet V) (r : ℝ) (t : V) :
    a.stats.miss r t = (1-a.score t/r)^2 := by
  simp only [Moment.miss,stats,div_eq_mul_inv,← inv_pow]; ring

end Packet

inductive Gamble (V : Type) where
  | pure (a : Packet V)
  | joint (a b : Gamble V)
  | mix (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (a b : Gamble V)

namespace Gamble

def mean : Gamble V → Moment V
  | .pure a => a.stats
  | .joint a b => a.mean.joint b.mean
  | .mix p _ _ a b => Moment.mix p a.mean b.mean

inductive Possible : Gamble V → Packet V → Prop where
  | pure (a) : Possible (.pure a) a
  | joint {a b x y} : Possible a x → Possible b y → Possible (.joint a b) (x.join y)
  | left {p : ℝ} {lo hi a b x} : 0 < p → Possible a x → Possible (.mix p lo hi a b) x
  | right {p : ℝ} {lo hi a b x} : p < 1 → Possible b x → Possible (.mix p lo hi a b) x

def first (p u v : ℝ) := p = 1 ∨ (0 < p ∧ u ≤ v)

theorem choose_left {p u v : ℝ} (hi : p ≤ 1) (h : first p u v) :
    0 < p ∧ u ≤ p*u + (1-p)*v := by
  rcases h with rfl | ⟨hp,h⟩
  · simp
  · exact ⟨hp,by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]⟩

theorem choose_right {p u v : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (h : ¬first p u v) :
    p < 1 ∧ v ≤ p*u + (1-p)*v := by
  refine ⟨lt_of_le_of_ne hi (fun e => h (Or.inl e)),?_⟩
  rcases lo.eq_or_lt with he|he
  · rw [← he]; simp
  · have hh : v ≤ u := le_of_not_ge fun e => h (Or.inr ⟨he,e⟩)
    nlinarith [mul_le_mul_of_nonneg_left hh lo]

def fix : Gamble V → (Moment V → ℝ) → Packet V
  | .pure a, _ => a
  | .joint a b, f =>
    let x := a.fix (fun y => f (y.joint b.mean))
    x.join (b.fix fun z => f (x.stats.joint z))
  | .mix p _ _ a b, f =>
    if first p (f a.mean) (f b.mean) then a.fix f else b.fix f

theorem fixed (g : Gamble V) (f : Moment V → ℝ) (hf : Moment.Affine f) :
    g.Possible (g.fix f) ∧ f (g.fix f).stats ≤ f g.mean := by
  induction g generalizing f with
  | pure a => exact ⟨.pure _,le_rfl⟩
  | joint a b ia ib =>
    let x := a.fix fun y => f (y.joint b.mean)
    obtain ⟨ha,hx⟩ := ia _ (hf.right b.mean)
    obtain ⟨hb,hy⟩ := ib _ (hf.left x.stats)
    refine ⟨.joint ha hb,?_⟩
    rw [fix,mean,Packet.joint]
    exact hy.trans hx
  | mix p lo hi a b ia ib =>
    rw [fix,mean,hf]
    split
    · rename_i h
      have hc := choose_left hi h
      exact ⟨.left hc.1 (ia _ hf).1,(ia _ hf).2.trans hc.2⟩
    · rename_i h
      have hc := choose_right lo hi h
      exact ⟨.right hc.1 (ib _ hf).1,(ib _ hf).2.trans hc.2⟩

end Gamble
end DirectedSteiner.Rounding

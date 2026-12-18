import DirectedSteiner.Endpoint.Split

/-! Descend into the unique heavy child. The first place with no heavy child supplies a branch between a third and two thirds of the original size. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

namespace Piece
variable {V : Type} {t : Piece V} {v : V}

theorem branch {m : ℕ} (hm : 2 ≤ m) (ht : t.fits v) (hh : 2*m < 3*t.size) :
    ∃ a b z, t.Split v a b z ∧ m ≤ 3*b.size ∧ 3*b.size ≤ 2*m := by
  induction t generalizing v with
  | edge e flag => rw [size] at hh; omega
  | stem e t ih =>
    rw [size] at hh
    by_cases h : 2*m < 3*t.size
    · obtain ⟨a,b,z,hs,hb⟩ := ih ht.2 h
      exact ⟨_,_,_,hs.stem ht.1,hb⟩
    · exact ⟨_,_,_,at_stem ht,by omega,by omega⟩
  | pair a b ih jh =>
    rw [size] at hh
    by_cases ha : 2*m < 3*a.size
    · obtain ⟨x,y,z,hs,hb⟩ := ih ht.1 ha
      exact ⟨_,_,_,hs.pair ht.2,hb⟩
    by_cases hb : 2*m < 3*b.size
    · obtain ⟨x,y,z,hs,hb'⟩ := jh ht.2 hb
      exact ⟨_,_,_,(hs.pair ht.1).flip,hb'⟩
    by_cases hx : m ≤ 3*b.size
    · exact ⟨_,_,_,at_pair ht.1 ht.2,hx,by omega⟩
    · exact ⟨_,_,_,(at_pair ht.2 ht.1).flip,by omega,by omega⟩

theorem balanced (ht : t.fits v) (hh : 2 ≤ t.size) :
    ∃ a b z, t.Split v a b z ∧ 3*a.size ≤ 2*t.size ∧ 3*b.size ≤ 2*t.size := by
  obtain ⟨a,b,z,hs,hb,hb'⟩ := branch hh ht (by omega)
  have he := hs.size
  exact ⟨_,_,_,hs,by omega,hb'⟩

def small (t : Piece V) (d : ℕ) := t.size * 2^d ≤ 3^d

theorem shrinks {d : ℕ} {a : Piece V} (h : t.small (d+1)) (ha : 3*a.size ≤ 2*t.size) :
    a.small d := by
  have he := Nat.mul_le_mul_right (2^d) ha
  rw [small,pow_succ,pow_succ,← mul_assoc] at h
  rw [small]
  rw [mul_assoc,mul_assoc 2] at he
  omega

theorem single (h : t.small 0) : ∃ e z, t = edge e z := by
  simp only [small,pow_zero,mul_one] at h
  cases t with
  | edge e z => exact ⟨e,z,rfl⟩
  | stem e a => have := a.size_pos; rw [size] at h; omega
  | pair a b =>
    have := a.size_pos
    have := b.size_pos
    rw [size] at h
    omega

end Piece
end DirectedSteiner.Rounding.Endpoint

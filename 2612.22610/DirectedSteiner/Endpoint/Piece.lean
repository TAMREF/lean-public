import DirectedSteiner.Rounding.Compression

/-! An ordered forest rooted at a specified attachment vertex. A leg can be followed by another forest or terminate with an optional label. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type}

inductive Piece (V : Type) where
  | edge (e : Leg V) (label : Bool)
  | stem (e : Leg V) (t : Piece V)
  | pair (a b : Piece V)

namespace Piece

def fits : Piece V → V → Prop
  | edge e _, v => e.src = v
  | stem e t, v => e.src = v ∧ t.fits e.dst
  | pair a b, v => a.fits v ∧ b.fits v

def points : Piece V → Finset V
  | edge e _ => {e.dst}
  | stem e t => insert e.dst t.points
  | pair a b => a.points ∪ b.points

def size : Piece V → ℕ
  | edge _ _ => 1
  | stem _ t => t.size+1
  | pair a b => a.size+b.size

def count : Piece V → V → ℕ
  | edge e z, t => if z = true ∧ t = e.dst then 1 else 0
  | stem _ a, t => a.count t
  | pair a b, t => a.count t+b.count t

def load : Piece V → V × V → ℕ
  | edge e _, x => if x ∈ e.path then 1 else 0
  | stem e t, x => (if x ∈ e.path then 1 else 0) + t.load x
  | pair a b, x => a.load x+b.load x

theorem size_pos (t : Piece V) : 0 < t.size := by
  induction t <;> rw [size] <;> omega

def packed : Canopy V → Piece V
  | .leaf e => edge e true
  | .fork e a b => stem e (pair (packed a) (packed b))

theorem packed_size (t : Canopy V) : (packed t).size = t.legs.length := by
  induction t <;> simp [packed,Canopy.legs,size, *]

theorem packed_fits {t : Canopy V} (ht : t.proper) : (packed t).fits t.root := by
  induction t with
  | leaf => exact rfl
  | fork e a b ih jh =>
    obtain ⟨ha,hb,hx,hy,_⟩ := ht
    exact ⟨rfl,hx ▸ ih ha,hy ▸ jh hb⟩

theorem packed_count {t : Canopy V} (ht : t.proper) (v : V) :
    (packed t).count v = if v ∈ t.sites then 1 else 0 := by
  induction t with
  | leaf => simp [packed,count,Canopy.sites]
  | fork e a b ih jh =>
    obtain ⟨ha,hb,_,_,hd⟩ := ht
    simp only [packed,count,ih ha,jh hb,Canopy.sites,mem_union]
    by_cases h : v ∈ a.sites
    · have he := disjoint_left.mp hd h
      simp [h,he]
    · simp [h]

theorem packed_load (t : Canopy V) (e : V × V) :
    (packed t).load e = t.load e := by
  induction t <;> simp [packed,load,Canopy.load_leaf,Canopy.load_fork, *]

end Piece
end DirectedSteiner.Rounding.Endpoint

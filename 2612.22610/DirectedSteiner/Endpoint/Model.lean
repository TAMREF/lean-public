import DirectedSteiner.Endpoint.Balance
import DirectedSteiner.Endpoint.System

/-! Embed an integral piece by selecting one alternative, filling unchosen occurrences with zeros, and adding disjoint flows at each joint. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type}

structure Piece.Clean (t : Piece V) (G : Net V) : Prop where
  count : ∀ v, t.count v ≤ 1
  legal : ∀ e, e ∉ G.arcs → t.load e = 0

theorem Piece.Split.clean {t a b : Piece V} {v z : V} {G : Net V}
    (hs : t.Split v a b z) (ht : t.Clean G) : a.Clean G ∧ b.Clean G := by
  constructor <;> constructor
  · intro x; have h := ht.count x; rw [hs.count] at h; omega
  · intro e he; have h := ht.legal e he; rw [hs.load] at h; omega
  · intro x; have h := ht.count x; rw [hs.count] at h; omega
  · intro e he; have h := ht.legal e he; rw [hs.load] at h; omega

namespace System
variable {G : Net V} {t u w : Piece V} {a b : System V} {v z : V}

def Models (E : System V) (G : Net V) (t : Piece V) :=
  ∃ p, E.Valid G p ∧ (p []).cap = 1 ∧
    (∀ x, (p []).mass x = t.count x) ∧ ∀ e, (p []).flow e ≤ (t.load e : ℝ)

theorem Models.left (h : a.Models G t) (b : System V) : (a.choice b).Models G t := by
  obtain ⟨p,hp,hc,hm,he⟩ := h
  have hz : combine 1 p (emptyPoint V) [] = p [] := by
    simp [combine,Row.both,emptyPoint,Row.blank,← hc]
  refine ⟨combine 1 p (emptyPoint V),?_,by rw [hz,hc],by rw [hz]; exact hm,by rw [hz]; exact he⟩
  rw [Valid]
  refine ⟨hp,b.zero _,by rw [hz]; exact bounds hp,?_⟩
  change Row.both 1 (p []) (Row.blank V) = Row.both ((p []).cap + 0) (p []) (Row.blank V)
  rw [hc,add_zero]

theorem Models.right (a : System V) (h : b.Models G t) : (a.choice b).Models G t := by
  obtain ⟨p,hp,hc,hm,he⟩ := h
  have hz : combine 1 (emptyPoint V) p [] = p [] := by
    simp [combine,Row.both,emptyPoint,Row.blank,← hc]
  refine ⟨combine 1 (emptyPoint V) p,?_,by rw [hz,hc],by rw [hz]; exact hm,by rw [hz]; exact he⟩
  rw [Valid]
  refine ⟨a.zero _,hp,by rw [hz]; exact bounds hp,?_⟩
  change Row.both 1 (Row.blank V) (p []) = Row.both (0 + (p []).cap) (Row.blank V) (p [])
  rw [hc,zero_add]

theorem Models.join (ha : a.Models G u) (hb : b.Models G w) (hs : t.Split v u w z)
    (ht : t.Clean G) : (a.joint b).Models G t := by
  obtain ⟨p,hp,hc,hm,he⟩ := ha
  obtain ⟨q,hq,hd,hn,hf⟩ := hb
  have eq (x : V) : (combine 1 p q []).mass x = t.count x := by
    simp only [combine,Row.both,Pi.add_apply,hm,hn,hs.count,Nat.cast_add]
  have hbounds : (combine 1 p q []).Bounds := by
    refine ⟨zero_le_one,le_rfl,fun x => ?_⟩
    rw [eq]
    exact ⟨Nat.cast_nonneg _,by change (t.count x:ℝ) ≤ 1; exact_mod_cast ht.count x⟩
  refine ⟨combine 1 p q,⟨hp,hq,hbounds,hc,hd,rfl⟩,rfl,eq,fun e => ?_⟩
  rw [hs.load,Nat.cast_add]
  exact add_le_add (he e) (hf e)

theorem models_edge [Fintype V] {e : Leg V} {tag : Bool} (ht : (Piece.edge e tag).Clean G) :
    (edge e.src e.dst).Models G (Piece.edge e tag) := by
  have hsub : e.path ⊆ G.arcs := by
    intro x hx
    by_contra hn
    have h := ht.legal x hn
    simp [Piece.load,hx] at h
  obtain ⟨y,hy,he⟩ := Net.unit_flow hsub e.connects
  let t := Piece.edge e tag
  let r : Row V := ⟨1,fun x => (t.count x:ℝ),y⟩
  have hr : r.Bounds := by
    refine ⟨zero_le_one,le_rfl,fun x => ⟨Nat.cast_nonneg _,?_⟩⟩
    change (t.count x:ℝ) ≤ 1
    exact_mod_cast ht.count x
  refine ⟨fun _ => r,⟨hr,?_,hy⟩,rfl,fun _ => rfl,fun x => ?_⟩
  · intro x hx; simp [r,t,Piece.count,hx]
  · simpa [r,Piece.load,incidence,apply_ite] using he x

end System
end DirectedSteiner.Rounding.Endpoint

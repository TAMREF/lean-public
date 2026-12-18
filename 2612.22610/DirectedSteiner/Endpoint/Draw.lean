import DirectedSteiner.Endpoint.System

/-! An edge always pays its path cost. Choice nodes mix alternatives and joint nodes independently execute both children. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type} {G : Net V} {c : Cost V} {v w : V} {p : Point V}

def ticket (G : Net V) (c : Cost V) (v w : V) (a : Row V) : Packet V :=
  { Packet.step G c v w with
    score := fun t => if t = w then Gamble.rate (a.mass t) a.cap else 0 }

theorem ticket_good (h : Reach v G.arcs w) (r : Row V) {Y : Finset V} (hy : Y ⊆ {v,w}) :
    (ticket G c v w r).Good G c v Y := by
  have ha := Packet.step_good (c:=c) h
  refine ⟨ha.legal,?_,?_,ha.cost⟩
  · intro S t ht
    rcases mem_insert.mp (hy ht) with rfl|he
    · exact .root
    · exact ha.required S _ he
  · intro S t _ he
    by_cases ht : t = w
    · subst t; exact ha.required S w (mem_singleton_self _)
    · exact (he (ite_eq_right ht)).elim

namespace System
open Gamble

def draw (G : Net V) (c : Cost V) : System V → Point V → Gamble V
  | dead, _ => skip V
  | edge v w, p => .pure (ticket G c v w (p []))
  | choice a b, p => select (left p []).cap (p []).cap
      (a.draw G c (left p)) (b.draw G c (right p))
  | joint a b, p => .joint (a.draw G c (left p)) (b.draw G c (right p))

theorem positive (E : System V) (G : Net V) (c : Cost V) (p : Point V) :
    (E.draw G c p).Nonneg := by
  induction E generalizing p with
  | dead => exact nonneg_skip
  | edge v w =>
    intro i
    simp only [draw,mean,Packet.stats,ticket,Packet.step]
    split
    · exact G.distance_pos ..
    · exact le_rfl
  | choice a b ih jh => exact (ih _).select (jh _) _ _
  | joint a b ih jh => exact (ih _).joint (jh _)

theorem capacity {a b : System V} (hp : (choice a b).Valid G p) :
    0 ≤ (left p []).cap ∧ (left p []).cap ≤ (p []).cap ∧
      (p []).cap - (left p []).cap = (right p []).cap := by
  obtain ⟨ha,hb,_,he⟩ := hp
  have h : (p []).cap = (left p []).cap + (right p []).cap := congrArg Row.cap he
  exact ⟨(bounds ha).lo,by linarith only [h,(bounds hb).lo],by linarith⟩

theorem flow_add (G : Net V) (c : Cost V) (a b : Row V) (u : ℝ) :
    c.value (Row.both u a b).flow G.arcs = c.value a.flow G.arcs + c.value b.flow G.arcs := by
  simp only [Cost.value,Row.both,Pi.add_apply,mul_add,sum_add_distrib]

theorem pays {E : System V} (hp : E.Valid G p) (c : Cost V) (q : ℝ) :
    (p []).cap * expected G.terminals q (E.draw G c p) ≤ c.value (p []).flow G.arcs := by
  induction E generalizing p with
  | dead =>
    rw [Valid] at hp
    simp [hp,Row.blank,Cost.value]
  | edge v w =>
    have h := hp.2.2.cost c
    simpa [draw,expected,mean,Packet.stats,ticket,Packet.step] using h
  | choice a b ih jh =>
    obtain ⟨hl,hu,he⟩ := capacity hp
    obtain ⟨ha,hb,_,hr⟩ := hp
    rw [draw,weighted hl hu,he]
    apply (add_le_add (ih ha) (jh hb)).trans_eq
    rw [hr,flow_add]
  | joint a b ih jh =>
    obtain ⟨ha,hb,_,hl,hr,he⟩ := hp
    have h := add_le_add (ih ha) (jh hb)
    rw [hl,hr] at h
    rw [draw,sum_cost,mul_add]
    exact h.trans_eq (by rw [he,flow_add])

end System
end DirectedSteiner.Rounding.Endpoint

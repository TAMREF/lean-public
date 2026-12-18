import GroupSteiner.CompressedTour.Graph

/-! Explicit concatenation trees of links. The position potential prices
outside links at one and each internal step at the entire child allowance. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Tour
open Search

inductive Route (V : Type) : V → V → Type
  | link (u v : V) : Route V u v
  | join {u v w : V} (a : Route V u v) (b : Route V v w) : Route V u w

variable {V G : Type} {u v w : V} {X : Space V} {C : Layout} {d : ℕ}

namespace Route

def cost (X : Space V) : {u v : V} → Route V u v → ℝ
  | _, _, .link a b => X.dist a b
  | _, _, .join a b => cost X a + cost X b

def count : {u v : V} → Route V u v → ℕ
  | _, _, .link _ _ => 1
  | _, _, .join a b => count a + count b

def report [DecidableEq G] (atVertex : V → Finset G) : {u v : V} → Route V u v → Finset G
  | _, _, .link a _ => atVertex a
  | _, _, .join a b => report atVertex a ∪ report atVertex b

theorem cost_ge (a : Route V u v) : X.dist u v ≤ a.cost X := by
  induction a with
  | link => exact le_rfl
  | @join u v w a b ha hb => exact (X.tri u v w).trans (add_le_add ha hb)

end Route

variable [DecidableEq G] {atVertex : V → Finset G} {a b : Finset G} {l r : ℝ} {m n : ℕ}

def Realizes (X : Space V) (atVertex : V → Finset G) (u v : V)
    (budget : ℝ) (limit : ℕ) (a : Finset G) :=
  ∃ z : Route V u v, z.cost X ≤ budget ∧ z.count ≤ limit ∧ a ⊆ z.report atVertex

theorem Realizes.link (h : X.dist u v ≤ l) (hm : 1 ≤ m) (ha : a ⊆ atVertex u) :
    Realizes X atVertex u v l m a := ⟨.link u v,h,hm,ha⟩

theorem Realizes.mono (h : Realizes X atVertex u v l m a)
    (hr : l ≤ r) (hn : m ≤ n) (hb : b ⊆ a) : Realizes X atVertex u v r n b := by
  obtain ⟨z,hz,hm,ha⟩ := h
  exact ⟨z,hz.trans hr,hm.trans hn,hb.trans ha⟩

theorem Realizes.join (h : Realizes X atVertex u v l m a)
    (k : Realizes X atVertex v w r n b) : Realizes X atVertex u w (l+r) (m+n) (a ∪ b) := by
  obtain ⟨p,hp,hm,ha⟩ := h
  obtain ⟨q,hq,hn,hb⟩ := k
  exact ⟨.join p q,add_le_add hp hq,Nat.add_le_add hm hn,union_subset_union ha hb⟩

namespace Layout
variable (C : Layout)

def links (d : ℕ) := 1 + 2*(C.span d-1)
def price (d i : ℕ) := i + min (i-1) C.P.q * (2*(C.span d-1))

theorem links_pos (d : ℕ) : 1 ≤ C.links d := Nat.le_add_right ..
theorem links_lt (d : ℕ) : C.links d < 2*C.span d := by
  have := C.span_pos d
  unfold links
  omega

theorem price_lt {i j : ℕ} (d : ℕ) (h : i < j) : C.price d i < C.price d j :=
  Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right _ (min_le_min_right _ (by omega)))

theorem price_step {i j : ℕ} (d : ℕ) (hi : 1 ≤ i) (hq : i ≤ C.P.q) (hj : j = i+1) :
    C.price d i + C.links d = C.price d j := by
  subst j
  unfold price links
  rw [min_eq_left (by omega : i-1 ≤ C.P.q),Nat.add_sub_cancel,min_eq_left hq,
    Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left (2*(C.span d-1)) hi
  omega

theorem price_end (d : ℕ) : C.price d (C.P.q+2) ≤ C.links (d+1) := by
  have hq := C.P.q_ge
  have ht := C.span_pos d
  have h₁ := C.span_pos (d+1)
  rw [span_succ] at h₁
  have h₂ := Nat.le_mul_of_pos_right C.P.q ht
  unfold price links
  rw [span_succ,min_eq_right (by omega),← mul_assoc,Nat.mul_sub,Nat.mul_one,
    show C.P.q*2*C.span d = 2*(C.P.q*C.span d) by ring]
  omega

end Layout
end GroupSteiner.Tour

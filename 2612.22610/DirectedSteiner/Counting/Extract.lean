import DirectedSteiner.Counting.Path

/-! Reachability inversion. The history is fixed before a test is chosen.
The only information needed from a private path is its first paid arc. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}

variable [Fintype W] {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)}
    {z : Fin h → Z} {d : Decision V Z} {t : Terminal h W C}

theorem paid_mem (ok : P.graph.Valid A) (hr : Reach origin A (decideAt d)) :
    Reach origin A (parent d) ∧ paid d ∈ A := by
  obtain ⟨x,hx,he⟩ := hr.last (by simp [origin,state,decideAt])
  have hl : P.Link x (decideAt d) := ok he
  rcases hl with ⟨d',h'⟩|⟨_,_,_,_,h'⟩|⟨_,_,_,_,_,h'⟩|⟨u,j,_,_,h'⟩
  · change (x,decideAt d) = (parent d',decideAt d') at h'
    obtain ⟨rfl,hd⟩ := Prod.mk.inj h'
    obtain rfl := Sum.inl.inj (Sum.inr.inj hd)
    exact ⟨hx,he⟩
  · cases h'
  · cases h'
  · rw [pipe] at h'; split at h' <;> cases h'

theorem row_predecessor (ok : P.graph.Valid A) (i : Fin h)
    (hr : Reach origin A (row z (i.val+1) i.isLt)) :
    Reach origin A (row z i.val i.isLt.le) ∧ ∃ v : V i, P.Step A z i v := by
  obtain ⟨x,hx,he⟩ := hr.last (by
    intro he
    have ht := congrArg layer he
    change 2*(i.val+1) = 0 at ht
    omega)
  have hl : P.Link x (row z (i.val+1) i.isLt) := ok he
  rcases hl with ⟨_,h'⟩|⟨d,a,ha,rfl,h'⟩|⟨_,_,_,_,_,h'⟩|⟨u,j,_,_,h'⟩
  · cases (Prod.mk.inj h').2
  · obtain ⟨v,rfl,rfl⟩ := next_row (i:=i) h'.symm
    obtain ⟨hp,hq⟩ := paid_mem ok hx
    exact ⟨hp,v,ha,hq,he⟩
  · cases h'
  · rw [pipe] at h'; split at h' <;> cases h'

theorem extract (ok : P.graph.Valid A) (hr : Reach origin A (finalAt z)) :
    ∃ v, P.Path A z v := by
  have stages (n : ℕ) (hn : n ≤ h) (hr : Reach origin A (row z n hn)) :
      ∀ i : Fin h, i.val < n → ∃ v : V i, P.Step A z i v := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      obtain ⟨he,hx⟩ := row_predecessor ok ⟨n,hn⟩ hr
      intro i hi
      by_cases hv : i.val = n
      · have hi' : i = ⟨n,hn⟩ := Fin.ext hv
        subst i
        exact hx
      exact ih (by omega) he i (by omega)
  choose v hv using fun i : Fin h => stages _ le_rfl hr i i.isLt
  exact ⟨v,hv⟩

theorem private_charge (ok : P.graph.Valid A) {n : ℕ} (hn : n < 2*h)
    (hr : Reach origin A (pipe t (n+1))) : first t ∈ A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hp : pipe t (n+1) = privateAt (V:=V) (Z:=Z) t ⟨n,hn⟩ := by rw [pipe,dite_eq_left hn]
    obtain ⟨x,hx,he⟩ := hr.last (by rw [hp]; intro he; cases he)
    have hl : P.Link x (pipe t (n+1)) := ok he
    rcases hl with ⟨_,h'⟩|⟨_,_,_,_,h'⟩|⟨_,_,_,_,_,h'⟩|⟨u,j,hj,rfl,h'⟩
    · rw [hp] at h'; cases (Prod.mk.inj h').2
    · rw [hp] at h'; cases h'
    · rw [hp] at h'; cases h'
    · have ht := congrArg layer h'
      rw [pipe_layer _ (by omega),pipe_layer _ (by omega)] at ht
      have hjn : j = n := by omega
      subst j
      obtain rfl := pipe_inj h'
      cases n with
      | zero => exact he
      | succ n => exact ih n (by omega) (by omega) hx

theorem terminal_source (ok : P.graph.Valid A) (hr : Reach origin A (target t)) :
    first t ∈ A ∨ ∃ z b, Reach origin A (finalAt z) ∧ b ∈ P.answers t.1 ∧
      t.2 = P.output t.1 b z := by
  obtain ⟨x,hx,he⟩ := hr.last (by intro he; cases he)
  have hl : P.Link x (target t) := ok he
  rcases hl with ⟨_,h'⟩|⟨_,_,_,_,h'⟩|⟨z,c,b,hb,rfl,h'⟩|⟨u,j,hj,rfl,h'⟩
  · cases (Prod.mk.inj h').2
  · cases h'
  · have ht : t = (c,P.output c b z) := by simpa [target] using h'
    subst t
    exact Or.inr ⟨z,b,hx,hb,rfl⟩
  · have ht := congrArg layer h'
    rw [pipe_layer _ (by omega)] at ht
    change 2*h+1 = j+1 at ht
    obtain rfl : j = 2*h := by omega
    rw [pipe_end] at h'
    have htu : t = u := by simpa [target] using h'
    subst u
    left
    generalize hn : 2*h = n at hx he
    cases n with
    | zero =>
      have he' : pipe (V:=V) (Z:=Z) t 1 = target t := by
        simpa only [hn] using (pipe_end (V:=V) (Z:=Z) t)
      rw [first,he']
      exact he
    | succ n => exact private_charge ok (by omega) hx

end DirectedSteiner.Protocol

import DirectedSteiner.Reopt.CoverLift
import DirectedSteiner.Reopt.Invoice

/-! A missing slot forces a complete cover of that copy. A nonzero saving requires at least one missing slot. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Cover
open Frame
variable {I S U : Type} {hit : S → U → Prop}

variable {D : Finset (Arc I hit)}

def old (i : I) : Arc I hit := stock (.paid i ())
def buy (p : I × S) : Arc I hit := takeArc (.paid p.1 p.2)

theorem old_inj : Function.Injective (old (I:=I) (hit:=hit)) := by
  intro i j he
  simpa [old,stock] using he

theorem buy_inj : Function.Injective (buy (I:=I) (hit:=hit)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  simpa [buy,takeArc] using he

theorem paid_in {i : I} {s : S} {j : I × U}
    (ha : (layout I hit).plan.Arrive D (after (some (.leaf i s j)))) : buy (i,s) ∈ D := by
  obtain ⟨a,_,hr,he⟩ := new_in ha
  change a = _ at he
  subst a
  obtain ⟨b,hb,_,hb'⟩ := new_in (R:=layout I hit) (y:=.paid i s) hr
  change b = _ at hb'
  subst b
  exact hb

variable [Fintype I] [Fintype U] [Fintype S]
def missed (D : Finset (Arc I hit)) := univ.filter (fun i : I => old i ∉ D)
def bought (D : Finset (Arc I hit)) := univ.filter (fun p : I × S => buy p ∈ D)

omit [Fintype U] in
theorem lower (D : Finset (Arc I hit)) :
    (bought D).card ≤ (layout I hit).plan.bill ((layout I hit).plan.fresh D) := by
  let P := (layout I hit).plan
  have hc : ∀ p : I × S, P.cost (buy p) = 1 := fun _ => rfl
  have h := P.lower_list (D:=P.fresh D) (bought D) buy buy_inj
    (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).2,Bool.false_ne_true⟩)
  simpa [hc] using h

theorem upper (D : Finset (Arc I hit)) :
    (layout I hit).plan.bill ((layout I hit).plan.omitted D) ≤ (missed D).card := by
  let P := (layout I hit).plan
  have hc : ∀ i : I, P.cost (old i) = 1 := fun _ => rfl
  suffices P.bill (P.omitted D) ≤ ∑ i ∈ missed D, P.cost (old i) by simpa [hc] using this
  apply P.upper_list _ _ old_inj
  intro e he hp
  obtain ⟨hs,hn⟩ := P.omitted_spec.mp he
  rcases e with (x|t)|e
  · cases x with
    | paid i s => exact ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
    | _ => exact (hp rfl).elim
  · cases t <;> exact (hp rfl).elim
  · exact nomatch (P.in_supplied.mp hs).2

omit [Fintype U] in
theorem force {i : I} (hi : i ∈ missed D) (hs : (layout I hit).plan.Spans D) :
    Covers hit ((bought D).image Prod.snd) := by
  intro u
  rcases terminal_in (hs (.inl (i,u))) with ⟨_,hr⟩|⟨b,_,hr,he⟩
  · have ha := (old_in hr).2
    exact ((mem_filter.mp hi).2 (old_in (R:=layout I hit) (x:=.paid i ()) ha).1).elim
  rcases b with ⟨⟨j,s,k,v⟩,ht⟩|b <;> simp [layout,label] at he
  obtain ⟨rfl,rfl⟩ := he
  have hm : (j,s) ∈ bought D := mem_filter.mpr ⟨mem_univ _,paid_in hr⟩
  exact ⟨s,mem_image.mpr ⟨_,hm,rfl⟩,ht⟩

theorem sound [Nonempty I] [Nonempty U] {Γ : ℕ} (hu : (layout I hit).plan.Useful Γ D) :
    Covers hit ((bought D).image Prod.snd) ∧
      ((bought D).image Prod.snd).card ≤ Γ * Fintype.card I := by
  have hc := (lower D).trans (hu.cap.trans (Nat.mul_le_mul_left _ (upper D)))
  have hb : (bought D).Nonempty := by
    obtain ⟨b,_,hr⟩ := (laws I hit).fresh_terminal hu
    rcases b with ⟨⟨j,s,k,v⟩,_⟩|⟨j,s,k,v⟩ <;>
      exact ⟨(j,s),mem_filter.mpr ⟨mem_univ _,paid_in hr⟩⟩
  have hm := Nat.pos_of_mul_pos_left ((card_pos.mpr hb).trans_le hc)
  obtain ⟨i,hi⟩ := card_pos.mp hm
  exact ⟨force hi hu.spans,card_image_le.trans (hc.trans (Nat.mul_le_mul_left _ (card_le_univ _)))⟩

end Cover
end DirectedSteiner.Reopt

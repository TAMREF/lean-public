import DirectedSteiner.Reopt.ReadPath

/-! Every prefix of a terminal that the ordinary graph misses has its old decision intact. Thus all completions of an omitted prefix are covered by the ordinary graph. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Reopt

namespace Exact
open Protocol Frame
variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type} {P : Protocol V Z W C B}
variable [Fintype W] [Fintype C]

variable {D : Finset (EdgeID P)} {U : Reader P}

def enabled (U : Reader P) (D : Finset (EdgeID P)) (t : Fin h → W) (n : ℕ) (hn : n ≤ h) :=
  (layout U).plan.Arrive D (before (some (.state ⟨⟨n,by omega⟩,restrictTo t n hn⟩)))

theorem previous {t : Fin h → W} {i : Fin h} (ha : enabled U D t (i.val+1) i.isLt) :
    enabled U D t i.val i.isLt.le ∧ chain P ⟨i,restrictTo t _ i.isLt.le⟩ ∈ D := by
  have hp := (old_in ha).2
  change (layout U).plan.Arrive D (before (back P i.succ (restrictTo t _ i.isLt))) at hp
  rw [back_succ] at hp
  exact ⟨(old_in hp).2,(old_in hp).1⟩

theorem along {t : Fin h → W} {n : ℕ} {hn : n ≤ h} (ha : enabled U D t n hn) :
    ∀ i : Fin h, i.val < n → chain P ⟨i,restrictTo t _ i.isLt.le⟩ ∈ D := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨hp,hc⟩ := previous (i:=⟨n,hn⟩) ha
    intro i hi
    by_cases he : i.val = n
    · obtain rfl := (Fin.ext he : i = ⟨n,hn⟩)
      exact hc
    · exact ih hp i (by omega)

def missing (D : Finset (EdgeID P)) (i : Fin h) :=
  univ.filter fun x : Fin i.val → W => chain P ⟨i,x⟩ ∉ D

def append (i : Fin h) (p : (Fin i.val → W) × (Fin (h-i.val) → W)) (j : Fin h) :=
  if hj : j.val < i.val then p.1 ⟨j.val,hj⟩ else p.2 ⟨j.val-i.val,by omega⟩

omit [Fintype W] [Fintype C] in
theorem prefix_eq (i : Fin h) (p : (Fin i.val → W) × (Fin (h-i.val) → W)) :
    restrictTo (append i p) _ i.isLt.le = p.1 := by
  funext j
  simp [restrictTo,append,j.isLt]

omit [Fintype W] [Fintype C] in
theorem append_inj (i : Fin h) : Function.Injective (append (W:=W) i) := by
  intro p q he
  apply Prod.ext
  · rw [← prefix_eq i p,← prefix_eq i q,he]
  · funext j
    have hh := congrFun he ⟨i.val+j.val,by omega⟩
    simpa [append] using hh

variable [Fintype Z] [∀ i, Fintype (V i)]

theorem reserve (hs : (layout U).plan.Spans D) (i : Fin h) :
    Fintype.card C * (Fintype.card W * ((missing D i).card * fee W i)) ≤
      (P.graph.reached (ordinaryArcs D)).card := by
  let f (p : C × ((Fin i.val → W) × (Fin (h-i.val) → W))) := (p.1,append i p.2)
  let s := (univ : Finset C) ×ˢ (missing D i ×ˢ (univ : Finset (Fin (h-i.val) → W)))
  have hin : Function.Injective f := fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (append_inj i (Prod.mk.inj h).2)
  have hsub : s.image f ⊆ P.graph.reached (ordinaryArcs D) := by
    intro t ht
    obtain ⟨⟨c,p⟩,hp,rfl⟩ := mem_image.mp ht
    by_contra hn
    have ha : enabled U D (append i p) h le_rfl := old_port hs hn
    have hc := along ha i i.isLt
    rw [prefix_eq] at hc
    exact (mem_filter.mp (mem_product.mp (mem_product.mp hp).2).1).2 hc
  have hc := card_le_card hsub
  rw [card_image_of_injective s hin] at hc
  simp only [s,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at hc
  rw [fee,mul_left_comm (Fintype.card W) (missing D i).card,← pow_succ',
    show h-1-i.val+1 = h-i.val by omega]
  exact hc

end Exact
end DirectedSteiner.Reopt

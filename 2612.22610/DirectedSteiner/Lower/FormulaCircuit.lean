import DirectedSteiner.Lower.ArcModel
import DirectedSteiner.Models.TwoCosts

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower
open Models.Simplex
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

theorem formula_circuit {X : Type} {s : ℕ} {f : (X × X → Bool) → ℝ}
    (h : Formula (X × X) s f) :
    ∃ (W : Type) (fw : Fintype W) (D : ArcCircuit X W),
      @Fintype.card W fw ≤ s ∧ D.cut = 0 ∧ ∀ x, D.val D.root x = f x := by
  induction h with
  | const c =>
    refine ⟨Unit,inferInstance,⟨(),fun _ => 0,fun _ _ => c,0,?_⟩,by simp,rfl,fun _ => rfl⟩
    exact fun _ => Or.inl ⟨c, fun _ => rfl⟩
  | input e =>
    refine ⟨Unit,inferInstance,⟨(),fun _ => 0,fun _ x => bit x e,0,?_⟩,by simp,rfl,fun _ => rfl⟩
    exact fun _ => Or.inr (Or.inl ⟨e, fun _ => rfl⟩)
  | unary g hg _ ih =>
    obtain ⟨W,fw,D,hsize,_,hval⟩ := ih
    let _ := fw
    let level := fun w : Option W => w.elim (D.level D.root + 1) D.level
    let val := fun w : Option W => w.elim (fun x => g (D.val D.root x)) D.val
    refine ⟨Option W,inferInstance,⟨none,level,val,0,?_⟩,?_,rfl,fun x => congrArg g (hval x)⟩
    · rintro (_ | w)
      · exact Or.inr (Or.inr ⟨some D.root,some D.root,Nat.lt_succ_self _,Nat.lt_succ_self _,
          fun a _ => g a,fun h _ => hg h,fun _ => rfl⟩)
      · rcases D.gate w with h | h | ⟨a,b,ha,hb,f,hf,h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨some a,some b,ha,hb,f,hf,h⟩)
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ hsize
  | plus _ _ ih ih' =>
    obtain ⟨U,fu,D,hu,_,hf⟩ := ih
    obtain ⟨V,fv,E,hv,_,hg⟩ := ih'
    let _ := fu
    let _ := fv
    let level := fun w : Option (U ⊕ V) =>
      w.elim (D.level D.root + E.level E.root + 1) (Sum.elim D.level E.level)
    let val := fun w : Option (U ⊕ V) =>
      w.elim (fun x => D.val D.root x + E.val E.root x) (Sum.elim D.val E.val)
    refine ⟨Option (U ⊕ V),inferInstance,⟨none,level,val,0,?_⟩,?_,rfl,
      fun x => congrArg₂ (· + ·) (hf x) (hg x)⟩
    · rintro (_ | (u | v))
      · exact Or.inr (Or.inr ⟨some (.inl D.root),some (.inr E.root),
          Nat.lt_succ_of_le (Nat.le_add_right _ _),Nat.lt_succ_of_le (Nat.le_add_left _ _),
          (· + ·),fun h k => add_le_add h k,fun _ => rfl⟩)
      · rcases D.gate u with h | h | ⟨a,b,ha,hb,f,hf',h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨some (.inl a),some (.inl b),ha,hb,f,hf',h⟩)
      · rcases E.gate v with h | h | ⟨a,b,ha,hb,f,hf',h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨some (.inr a),some (.inr b),ha,hb,f,hf',h⟩)
    · rw [Fintype.card_option,Fintype.card_sum]
      exact Nat.succ_le_succ (Nat.add_le_add hu hv)
  | weaken _ hle ih =>
    obtain ⟨W,fw,D,hw,hc,hv⟩ := ih
    exact ⟨W,fw,D,hw.trans hle,hc,hv⟩

theorem discount_upper {X T : Type} [Fintype X] (G : Layered X T) {m d : ℕ} {Γ : ℝ}
    (hmin : (∃ A, G.Tree A ∧ G.Spans A ∧ A.card = m) ∧
      ∀ A, G.Tree A → G.Spans A → m ≤ A.card)
    (hd : 1 ≤ d) (hm : d ≤ m) (hΓ : 1 ≤ Γ) (K : ℕ) :
    ∃ (W : Type) (fw : Fintype W) (D : ArcCircuit X W),
      @Fintype.card W fw ≤ 1+(Fintype.card X)^(2*d+1)*(1+d*2+1+1)+1 ∧
      DiscountGap G D K Γ (ratio Γ m d) := by
  obtain ⟨_,_,_,_,h⟩ := two_costs G hmin hd hm hΓ
  obtain ⟨hf,hgap⟩ := h K
  obtain ⟨W,fw,D,hw,hc,hv⟩ := formula_circuit hf
  refine ⟨W,fw,D,hw,?_⟩
  intro x
  have he (e : X × X) : discount Γ x e = (if x e then 1 else Γ) := by
    unfold discount bit
    split <;> ring
  have cost (A : Finset (X × X)) :
      value (discount Γ x) A = ∑ e ∈ A, if x e then 1 else Γ :=
    sum_congr rfl fun e _ => he e
  constructor
  · rintro ⟨A,ha,hs,hk⟩
    have h1 := (hgap x).1 ⟨A,ha,hs,(cost A).trans_le hk⟩
    rw [ArcCircuit.accepts,hc,hv,h1]
    exact zero_lt_one
  · intro hno
    have h0 := (hgap x).2 (fun A ha hs => (hno A ha hs).trans_eq (cost A).symm)
    rw [ArcCircuit.accepts,hc,hv,h0]
    exact lt_irrefl _

end DirectedSteiner.Lower

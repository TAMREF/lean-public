import DirectedSteiner.Models.Tree

/-! In the absence of flags, one prefix fixes the earlier outputs. Counting
all incidences with expensive decisions in a pruned tree therefore costs at
most one full output cylinder per decision and test. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Models
open Protocol

variable {h : ℕ} {V : Fin h → Type} {Z W C B : Type}
  {P : Protocol V Z W C B} {A : Finset (Edge V Z W C)}

/-- Clear responses act by the same map wherever their local tuple agrees. -/
def Truthful (P : Protocol V Z W C B) :=
  ∀ c v w b a, b ∈ P.clear v c → a ∈ P.clear w c →
    ∀ i, v i = w i → P.read c b i = P.read c a i

def Hit (P : Protocol V Z W C B) (A : Finset (Edge V Z W C))
    (d : Decision V Z) (t : Terminal h W C) :=
  ∃ z v b, P.Path A z v ∧ b ∈ P.clear v t.1 ∧ t.2 = P.output t.1 b z ∧
    action z d.1 (v d.1) = d

theorem hit_prefix (hp : Truthful P) (hu : UniqueParents A)
    {d : Decision V Z} {c : C} {x y : Fin h → W}
    (hx : Hit P A d (c,x)) (hy : Hit P A d (c,y))
    {i : Fin h} (hi : i < d.1) : x i = y i := by
  obtain ⟨z,v,b,hv,hb,hx,hd⟩ := hx
  obtain ⟨z',w,a,hw,ha,hy,he⟩ := hy
  have hd' := hd.trans he.symm
  have hs := hv.agree hw hu hd'
  have heq : restrictTo z _ d.1.isLt.le = restrictTo z' _ d.1.isLt.le := by
    simp only [action,Sigma.mk.injEq,heq_eq_eq,true_and,Prod.mk.injEq] at hd'
    exact hd'.1
  have hz : z i = z' i := congrFun heq ⟨i.val,hi⟩
  change x = P.output c b z at hx
  change y = P.output c a z' at hy
  rw [hx,hy,output,output,hp c v w b a hb ha i (hs i hi.le),hz]

variable [Fintype W] [Fintype C]

theorem hit_bound (hp : Truthful P) (hu : UniqueParents A) (d : Decision V Z) :
    (univ.filter (Hit P A d)).card ≤ Fintype.card C * Fintype.card W * fee W d.1 := by
  let keep (t : Terminal h W C) : C × (Fin (h-d.1.val) → W) :=
    (t.1,fun j => t.2 ⟨d.1.val+j.val,by omega⟩)
  have hn : (univ : Finset (C × (Fin (h-d.1.val) → W))).card =
      Fintype.card C * Fintype.card W * fee W d.1 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,fee,mul_assoc,
      ← pow_succ',show h-1-d.1.val+1 = h-d.1.val by omega]
  rw [← hn]
  apply card_le_card_of_injOn keep (fun _ _ => mem_univ _)
  rintro ⟨c,x⟩ hx ⟨a,y⟩ hy he
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i < d.1
  · exact hit_prefix hp hu (mem_filter.mp hx).2 (mem_filter.mp hy).2 hi
  · have eq : (⟨d.1.val+(i.val-d.1.val),by omega⟩ : Fin h) = i := Fin.ext (by simp; omega)
    simpa only [eq] using congrFun he (⟨i.val-d.1.val,by omega⟩ : Fin (h-d.1.val))

variable [Fintype Z] [∀ i, Fintype (V i)] {bad : Invalid V}

omit [Fintype W] [Fintype C] in
theorem incidences_on_path (bad : Invalid V) {z : Fin h → Z} {v : History V}
    (hv : P.Path A z v) {c : C} {b : B} (hb : b ∈ P.clear v c) :
    (violations bad v).card ≤
      ((penalized bad A).filter (fun d => Hit P A d (c,P.output c b z))).card := by
  apply card_le_card_of_injOn (fun i => action z i (v i))
  · intro i hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_decisions.mpr (hv i).2.1,(mem_filter.mp hi).2⟩,
      z,v,b,hv,hb,rfl,rfl⟩
  · exact fun _ _ _ _ he => congrArg Sigma.fst he

/-- Double count incidences, allowing multiple charged decisions at one terminal. -/
theorem incidences (hp : Truthful P) (hu : UniqueParents A)
    {good : Finset (Terminal h W C)} {m : ℝ}
    (hg : ∀ t ∈ good, ∃ z v b, P.Path A z v ∧ b ∈ P.clear v t.1 ∧
      t.2 = P.output t.1 b z ∧ m ≤ (violations bad v).card) :
    (good.card:ℝ) * m ≤ (Fintype.card C:ℝ) * Fintype.card W * penalty bad A := by
  calc
    _ = ∑ _ ∈ good, m := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ good, ∑ d ∈ penalized bad A, if Hit P A d t then (1:ℝ) else 0 := by
      apply sum_le_sum
      rintro ⟨c,x⟩ ht
      obtain ⟨z,v,b,hv,hb,he,hv'⟩ := hg _ ht
      change x = P.output c b z at he
      subst x
      rw [sum_boole]
      exact hv'.trans (Nat.cast_le.mpr (incidences_on_path bad hv hb))
    _ ≤ _ := by
      rw [sum_comm,penalty,Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro d _
      rw [sum_boole]
      exact_mod_cast (card_le_card (filter_subset_filter (Hit P A d) (subset_univ good))).trans
        (hit_bound hp hu d)

end DirectedSteiner.Models

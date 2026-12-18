import GroupSteiner.RecursiveSearch.Rounding
import GroupSteiner.RecursiveSearch.DP

/-! The records enumerate counts, not group assignments. The witness is used
only to analyze elimination. Charging against one fixed set of excluded
groups lets us count the loss on a disjoint assignment exactly once. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Search

abbrev Plan (E : Type*) := List (E × ℕ)
variable {G V E : Type*} {P : Params} {h x U : ℕ} {D : DAG V E}

def waits (l : Plan E) := (l.map Prod.snd).sum

structure Valid (P : Params) (D : DAG V E) (l : Plan E) : Prop where
  path : D.Path D.source (l.map Prod.fst) D.sink
  positive : ∀ a ∈ l, 0 < a.2
  total : waits l ≤ P.Q + P.r

structure Bill (E G : Type*) where
  slot : E × ℕ
  excluded : Finset G
  len : ℕ
  gain : ℕ

abbrev Log (E G : Type*) := List (Bill E G)

def slots (l : Log E G) : Plan E := l.map Bill.slot

def fee (l : Log E G) := (l.map fun b => b.slot.2 * b.len).sum
def gains (l : Log E G) := (l.map Bill.gain).sum
def counter (P : Params) (U : ℕ) (l : Log E G) :=
  (l.map fun b => answerTicks P U b.gain).sum

variable [DecidableEq G] {F : E → Family G} {active : Finset G}

def blocked (l : Log E G) : Finset G := l.toFinset.biUnion Bill.excluded

@[simp] theorem blocked_nil : blocked ([] : Log E G) = ∅ := by simp [blocked]

@[simp] theorem blocked_add (l : Log E G) (b : Bill E G) :
    blocked (l ++ [b]) = blocked l ∪ b.excluded := by
  ext g
  simp [blocked]
  grind

theorem excluded_le {b : Bill E G} {l : Log E G} (hb : b ∈ l) :
    b.excluded ⊆ blocked l := subset_biUnion_of_mem Bill.excluded (List.mem_toFinset.mpr hb)

def Bill.request (active : Finset G) (b : Bill E G) : Request E G :=
  ⟨b.slot.1, b.len, active \ b.excluded⟩

def Logged (O : Oracle P x h F) (active : Finset G) (l : Log E G) :=
  ∀ b ∈ l, b.gain = (O.reply (b.request active)).card

/-- The value compared by the algorithm is an integer. Divide by UQ
only in the analysis. -/
def score (P : Params) (U : ℕ) (l : Log E G) : ℕ :=
  P.Q * P.L * (blocked l).card + U * fee l

inductive Assigned (P : Params) (U : ℕ) (F : E → Family G) : Plan E → Finset G → Prop
  | nil : Assigned P U F [] ∅
  | cons {a c : Finset G} {e : E} {l : Plan E} (ha : (F e).can a)
      (rest : Assigned P U F l c) (hd : Disjoint a c) :
      Assigned P U F ((e, duration (P.Q * a.card) U)::l) (a ∪ c)

theorem make_assigned (P : Params) (hu : 0 < U) {l : List E} {a : Finset G}
    (hc : Covers F l a) :
    ∃ w : Plan E, w.map Prod.fst = l ∧ Assigned P U F w a ∧
      (∀ z ∈ w, 0 < z.2) ∧ waits w * U ≤ P.Q * a.card + l.length * U := by
  induction l generalizing a with
  | nil =>
    cases hc
    exact ⟨[],rfl,.nil,by simp,by simp [waits]⟩
  | cons e l ih =>
    obtain ⟨u,v,hu',hv,rfl,hd⟩ := hc.split
    obtain ⟨w,hw,hw',hp,hb⟩ := ih hv
    refine ⟨(e,duration (P.Q*u.card) U)::w,by simp [hw],.cons hu' hw' hd,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact duration_pos _ _
      · exact hp z hz
    · rw [card_union_of_disjoint hd, List.length_cons]
      change (duration (P.Q*u.card) U + waits w) * U ≤ _
      linarith only [hb,(duration_bounds (P.Q*u.card) hu).2]

theorem witness [Fintype E] (bd : D.Bounds P h) {a : Finset G}
    (hc : Solution D F a) (ha : a.card = U) (hu : 0 < U) :
    ∃ w, Valid P D w ∧ Assigned P U F w a := by
  obtain ⟨l,hp,hc⟩ := hc
  obtain ⟨w,hw,hw',pos,b⟩ := make_assigned P hu hc
  refine ⟨w,⟨hw.symm ▸ hp,pos,?_⟩,hw'⟩
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [ha] at b
  rw [add_mul]
  exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bd.short hp)) _)

theorem one_payment (O : Oracle P x h F) (hx : x+A*h ≤ P.L)
    {a B : Finset G} (b : Bill E G) (hb : b.excluded ⊆ B)
    (ha : (F b.slot.1).can a) (hs : a ⊆ active)
    (hr : b.gain = (O.reply (b.request active)).card)
    (hw : P.Q * a.card ≤ b.slot.2 * U) :
    P.Q * (x + A*h) * a.card ≤
      P.Q * P.Q * b.gain + U * (b.slot.2 * b.len) + P.Q * P.L * (a ∩ B).card := by
  have hs' : a \ B ⊆ (b.request active).active := by
    intro i hi
    exact mem_sdiff.mpr ⟨hs (mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hb h)⟩
  have h1 : childParam x h b.len * (a \ B).card ≤ P.Q * b.gain := by
    rw [hr]
    exact O.reward _ _ ((F _).down ha sdiff_subset) hs'
  have h2 : x+A*h ≤ childParam x h b.len + b.len := by unfold childParam; omega
  have h3 := childParam_le x h b.len |>.trans hx
  have h4 : (x+A*h) * a.card ≤ P.Q*b.gain + P.L*(a ∩ B).card + b.len*a.card := by
    calc
      _ ≤ (childParam x h b.len + b.len) * a.card := Nat.mul_le_mul_right _ h2
      _ = childParam x h b.len * (a \ B).card +
            childParam x h b.len * (a ∩ B).card + b.len*a.card := by
          rw [add_mul,← mul_add,card_sdiff_add_card_inter]
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add h1 (Nat.mul_le_mul_right _ h3)) _
  linarith only [Nat.mul_le_mul_left P.Q h4, Nat.mul_le_mul_left b.len hw]

theorem total_payment (O : Oracle P x h F) (hx : x+A*h ≤ P.L) (hu : 0 < U)
    {a B : Finset G} {l : Log E G} (hw : Assigned P U F (slots l) a)
    (hs : a ⊆ active) (hl : Logged O active l) (hb : ∀ b ∈ l, b.excluded ⊆ B) :
    P.Q * (x + A*h) * a.card ≤
      P.Q * P.Q * gains l + U * fee l + P.Q * P.L * (a ∩ B).card := by
  induction l generalizing a with
  | nil =>
    cases hw
    simp
  | cons b l ih =>
    obtain ⟨⟨e,w⟩,I,d,g⟩ := b
    simp only [slots,List.map_cons] at hw
    cases hw with
    | @cons u v _ _ h1 h2 hd =>
      have hp := one_payment (U:=U) O hx
        ⟨(e, duration (P.Q * u.card) U),I,d,g⟩
        (hb _ List.mem_cons_self) h1 (subset_union_left.trans hs)
        (hl _ List.mem_cons_self) (duration_bounds _ hu).1
      have hr := ih h2 (subset_union_right.trans hs)
        (fun _ h => hl _ (List.mem_cons_of_mem _ h))
        (fun _ h => hb _ (List.mem_cons_of_mem _ h))
      rw [card_union_of_disjoint hd, union_inter_distrib_right,
        card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
      simp only [gains,fee,List.map_cons,List.sum_cons] at hp hr ⊢
      linarith only [hp,hr]

theorem witness_survives (O : Oracle P x h F) (hx : x+A*h ≤ P.L)
    (hh : P.p ≤ h) (hu : 0 < U) {a : Finset G} {l : Log E G}
    (hw : Assigned P U F (slots l) a) (ha : a.card = U) (hs : a ⊆ active)
    (hl : Logged O active l) (loss : P.Q * gains l ≤ (x+2)*U) :
    A*h * (P.Q*U) < 2 * score P U l := by
  have hb := total_payment O hx hu hw hs hl (B:=blocked l) (fun _ => excluded_le)
  have hc := Nat.mul_le_mul_left (P.Q * P.L)
    (card_le_card (inter_subset_right (s₁:=a) (s₂:=blocked l)))
  have hm := Nat.mul_lt_mul_of_pos_right (P.four_le_Ah hh) (Nat.mul_pos P.Q_pos hu)
  rw [ha] at hb
  unfold score
  linarith only [hb,hc,hm,Nat.mul_le_mul_left P.Q loss]

end GroupSteiner.Search

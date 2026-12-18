import DirectedSteiner.Clique.Matrix

/-! One stage for each unordered pair of positions, with an ordered
input edge as its choice. Agreement is equivalent to a clique. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


structure Graph (N : ℕ) where
  adj : Fin N → Fin N → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬adj u u

abbrev Positions (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}

def height (q : ℕ) := Fintype.card (Positions q)

abbrev Stage (q : ℕ) := Fin (height q)

variable {q N : ℕ}

theorem twice (q : ℕ) : 2*height q = q*(q-1) := by
  let f (p : Fin q × Fin q) := if p.1 < p.2 then 1 else 0
  let eq (p : Fin q × Fin q) := if p.1 = p.2 then 1 else 0
  have hf : ∑ p, f p = height q := by rw [height,Fintype.card_subtype,card_filter]
  have hr : ∑ p : Fin q × Fin q, f p.swap = height q := by
    rw [← hf]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have he : ∑ p, eq p = q := by
    rw [Fintype.sum_prod_type]
    simp [eq]
  have h : 2*height q + q = q*q := by
    rw [two_mul]
    calc
      _ = ∑ p, (f p + f p.swap + eq p) := by rw [sum_add_distrib,sum_add_distrib,hf,hr,he]
      _ = ∑ _ : Fin q × Fin q, (1:ℕ) := by
        apply sum_congr rfl
        rintro ⟨x,y⟩ _
        rcases lt_trichotomy x y with h|rfl|h
        · simp [f,eq,h,h.ne,h.not_gt]
        · simp [f,eq]
        · simp [f,eq,h,h.ne',h.not_gt]
      _ = _ := by simp
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem height_eq (q : ℕ) : height q = q.choose 2 := by
  rw [Nat.choose_two_right,← twice]; omega

theorem height_pos (hq : 3 ≤ q) : 0 < height q := by
  have ht := twice q
  have h : 0 < q*(q-1) := Nat.mul_pos (by omega) (by omega)
  omega

theorem height_upper (q : ℕ) : height q ≤ q^2 :=
  (show height q ≤ 2*height q by omega).trans
    ((twice q).trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)))

def positions := (Fintype.equivFin (Positions q)).symm

def pos (i : Stage q) (a : Bool) : Fin q :=
  if a then (positions i).val.2 else (positions i).val.1

theorem ordered (i : Stage q) : pos i false < pos i true := (positions i).property

theorem stage_for {a b : Fin q} (h : a < b) : ∃ i, pos i false = a ∧ pos i true = b := by
  obtain ⟨i,hi⟩ := (positions (q:=q)).surjective ⟨(a,b),h⟩
  exact ⟨i,by simp [pos,hi]⟩

theorem uses (hq : 3 ≤ q) (a : Fin q) : ∃ i s, pos i s = a := by
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card (α:=Fin q)
    (by rw [Fintype.card_fin]; omega) a
  rcases lt_or_gt_of_ne hb with hl|hl
  · obtain ⟨i,_,hi⟩ := stage_for hl; exact ⟨i,true,hi⟩
  · obtain ⟨i,hi,_⟩ := stage_for hl; exact ⟨i,false,hi⟩

namespace Graph
variable (G : Graph N)

abbrev Edge := {e : Fin N × Fin N // G.adj e.1 e.2}
abbrev Choices (_ : Stage q) := G.Edge
abbrev Assignment (q : ℕ) := Stage q → G.Edge

def Has (q : ℕ) := ∃ a : Fin q → Fin N, Function.Injective a ∧
  ∀ i j, i ≠ j → G.adj (a i) (a j)

variable {G}

def endpoint (e : G.Edge) (s : Bool) := if s then e.val.2 else e.val.1

def Agree (v : G.Assignment q) :=
  ∀ i j s t, pos i s = pos j t → endpoint (v i) s = endpoint (v j) t

theorem yes (hh : G.Has q) : ∃ v : G.Assignment q, Agree v := by
  obtain ⟨a,_,ha⟩ := hh
  let v (i : Stage q) : G.Edge :=
    ⟨(a (pos i false),a (pos i true)),ha _ _ (ordered i).ne⟩
  have h (i : Stage q) (s : Bool) : endpoint (v i) s = a (pos i s) := by cases s <;> rfl
  exact ⟨v,fun i j s t he => by rw [h,h,he]⟩

theorem consistent (hq : 3 ≤ q) {v : G.Assignment q} (hv : Agree v) :
    ∃ a : Fin q → Fin N, ∀ i s, a (pos i s) = endpoint (v i) s := by
  choose stage side hs using uses hq
  exact ⟨fun x => endpoint (v (stage x)) (side x),fun i s => hv _ i _ s (hs _)⟩

theorem decode (hq : 3 ≤ q) {v : G.Assignment q} (hv : Agree v) : G.Has q := by
  obtain ⟨a,ha⟩ := consistent hq hv
  have h {i j : Fin q} (hij : i < j) : G.adj (a i) (a j) := by
    obtain ⟨k,rfl,rfl⟩ := stage_for hij
    rw [ha,ha]
    exact (v k).property
  have hs (i j : Fin q) (hne : i ≠ j) : G.adj (a i) (a j) :=
    (lt_or_gt_of_ne hne).elim h (fun he => G.symm (h he))
  refine ⟨a,?_,hs⟩
  intro i j he
  by_contra hne
  exact G.loopless _ (he ▸ hs i j hne)

theorem edge_count (G : Graph N) : Fintype.card G.Edge ≤ N^2 :=
  (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod,Fintype.card_fin,sq])

end Graph
end DirectedSteiner.Clique

import DirectedSteiner.Clique.Graph
import DirectedSteiner.SAT.Formula

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.SAT.Decide

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {s q : ℕ} [NeZero q] (F : Formula s)

abbrev ChoiceAt (q : ℕ) [NeZero q] := Σ i : Fin q, F.Choice i

def agrees (u v : ChoiceAt F q) :=
  ∀ x y : F.Occ, group q x.1 = u.1 → group q y.1 = v.1 →
    F.name x = F.name y → u.2.val (F.slot q x) = v.2.val (F.slot q y)

def edges (u v : ChoiceAt F q) :=
  u.1 ≠ v.1 ∧ agrees F u u ∧ agrees F v v ∧ agrees F u v ∧ agrees F v u

private theorem grouped_sat (v : Fin q → ChoiceAt F q)
    (hd : Function.Injective (fun i => (v i).1))
    (ha : ∀ i j, agrees F (v i) (v j)) : F.Sat := by
  have hs := Finite.surjective_of_injective hd
  have hv (i : Fin q) : ∃ u : F.Choice i, ∃ j, v j = ⟨i,u⟩ := by
    obtain ⟨j,rfl⟩ := hs i
    exact ⟨(v j).2,j,rfl⟩
  choose u idx hidx using hv
  apply (F.sat_iff q).mpr
  refine ⟨u,?_⟩
  intro x
  have hag (i j : Fin q) : agrees F (q:=q) ⟨i,u i⟩ ⟨j,u j⟩ := by
    rw [← hidx i,← hidx j]
    exact ha _ _
  exact hag (group q x.1) (group q (F.peer x).1) x (F.peer x) rfl rfl (F.peer_name x).symm

private theorem decoded (hq : 2 ≤ q) {n : ℕ} (e : ChoiceAt F q ↪ Fin n)
    (a : Fin q → Fin n)
    (ha : ∀ i j, i ≠ j → ∃ x y, e x = a i ∧ e y = a j ∧ edges F x y) : F.Sat := by
  have hn (i : Fin q) : ∃ j, i ≠ j := by
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [Fintype.card_fin]; omega : 1 < Fintype.card (Fin q)) i
    exact ⟨j,Ne.symm hj⟩
  have he (i : Fin q) : ∃ x, e x = a i := by
    obtain ⟨j,hj⟩ := hn i
    obtain ⟨x,_,hx,_⟩ := ha i j hj
    exact ⟨x,hx⟩
  choose v hv using he
  have hedge (i j : Fin q) (hne : i ≠ j) : edges F (v i) (v j) := by
    obtain ⟨x,y,hx,hy,hedge⟩ := ha i j hne
    rw [e.injective ((hv i).trans hx.symm),e.injective ((hv j).trans hy.symm)]
    exact hedge
  apply grouped_sat F v
  · intro i j heq
    exact by_contra (fun hne => (hedge i j hne).1 heq)
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨k,hk⟩ := hn i
    exact (hedge i k hk).2.1
  · exact (hedge i j hij).2.2.2.1

theorem block_clique (hq : 2 ≤ q) {L : ℕ} (fit : q * 2^(3*blocks s q) ≤ 2^L) :
    ∃ (e : ChoiceAt F q ↪ Fin (2^L)) (G : Clique.Graph (2^L)),
      (∀ u v, G.adj u v ↔ ∃ x y, e x = u ∧ e y = v ∧ edges F x y) ∧
      (G.Has q ↔ F.Sat) := by
  have hv : Fintype.card (ChoiceAt F q) ≤ Fintype.card (Fin (2^L)) := by
    rw [Fintype.card_sigma,Fintype.card_fin]
    apply le_trans _ fit
    calc
      _ ≤ ∑ _i : Fin q, 2^(3*blocks s q) := sum_le_sum fun i _ => F.choices i
      _ = _ := by simp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hv
  let G : Clique.Graph (2^L) := {
    adj u v := ∃ x y, e x = u ∧ e y = v ∧ edges F x y
    symm := by
      rintro _ _ ⟨x,y,hx,hy,hne,hxx,hyy,hxy,hyx⟩
      exact ⟨y,x,hy,hx,Ne.symm hne,hyy,hxx,hyx,hxy⟩
    loopless := by
      rintro _ ⟨x,y,hx,hy,h⟩
      exact h.1 (congrArg Sigma.fst (e.injective (hx.trans hy.symm))) }
  refine ⟨e,G,fun _ _ => Iff.rfl,?_,?_⟩
  · rintro ⟨a,_,ha⟩
    exact decoded F hq e a ha
  · rintro ⟨a,ha⟩
    let v : Fin q → ChoiceAt F q := fun i => ⟨i,F.encode q a ha i⟩
    have hag (i j : Fin q) : agrees F (v i) (v j) := by
      intro x y hx hy he
      change group q x.1 = i at hx
      change group q y.1 = j at hy
      subst i j
      change F.bit (F.encode q a ha) x = F.bit (F.encode q a ha) y
      rw [F.encode_bit,F.encode_bit,he]
    exact ⟨fun i => e (v i),fun _ _ he => congrArg Sigma.fst (e.injective he),
      fun i j hne => ⟨v i,v j,rfl,rfl,hne,hag i i,hag j j,hag i j,hag j i⟩⟩

end DirectedSteiner.SAT.Decide

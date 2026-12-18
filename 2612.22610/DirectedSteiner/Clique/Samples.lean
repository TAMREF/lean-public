import DirectedSteiner.Clique.Graph
import DirectedSteiner.Clique.Few

/-! A test samples a matrix entry independently in each block.
The same position and block use one bit at every incident stage. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


open Graph

abbrev Label (N w d : ℕ) := Fin N → Fin w × Entry d → Bit
abbrev Question (w d : ℕ) := Fin w → Entry d
abbrev Setting (q : ℕ) := Fin q → Bit
abbrev Response (w q : ℕ) := Fin w → Setting q
abbrev Coord (w : ℕ) := Fin w × Bool

variable {N q w d : ℕ} {G : Graph N}
    (L : Label N w d) (v : G.Assignment q)

def Separated :=
  ∀ x y, x ≠ y → w*(d*d) ≤ 4 * Names.distance (L x) (L y)

def truth (e : G.Edge) (s : Bool) (l : Fin w) (p : Entry d) :=
  L (endpoint e s) (l,p)

def perfect (l : Fin w) (p : Entry d) (a : Setting q) :=
  ∀ i s, truth L (v i) s l p = a (pos i s)

def differs (x y : Fin N) (l : Fin w) (p : Entry d) := L x (l,p) ≠ L y (l,p)

def error (i : Stage q) (e : G.Edge) (c : Question w d) (b : Response w q) (u : Coord w) :=
  Matrix.loss (truth L e u.2 u.1) (c u.1) (b u.1 (pos i u.2))

def errors (i : Stage q) (e : G.Edge) (c : Question w d) (b : Response w q) :=
  ∑ u, error L i e c b u

theorem distance_sum (x y : Fin N) :
    Names.distance (L x) (L y) = ∑ l, (univ.filter (differs L x y l)).card := by
  rw [Names.distance,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [card_filter]
  apply sum_congr rfl
  intro p _
  by_cases he : L x (i,p) = L y (i,p) <;> simp [differs,he]

theorem honest_bits (hq : 3 ≤ q) (hv : Agree v) (c : Question w d) :
    ∃ b : Response w q, ∀ l, perfect L v l (c l) (b l) := by
  obtain ⟨a,ha⟩ := consistent hq hv
  refine ⟨fun l j => L (a j) (l,c l),?_⟩
  intro l i s
  simp only [truth,ha]

theorem conflict (hq : 3 ≤ q) (hl : Separated L) (hn : ¬Agree v) :
    ∃ x y, Blocks.Conditions (perfect L v) (differs L x y) := by
  unfold Agree at hn
  push Not at hn
  obtain ⟨i,j,s,t,hp,he⟩ := hn
  refine ⟨endpoint (v i) s,endpoint (v j) t,?_,?_,?_⟩
  · intro l p a b ha hb
    funext k
    obtain ⟨r,u,rfl⟩ := uses hq k
    exact (ha r u).symm.trans (hb r u)
  · intro l p hc a ha
    apply hc
    exact (ha i s).trans ((congrArg a hp).trans (ha j t).symm)
  · rw [Fintype.card_prod,Fintype.card_fin,← distance_sum]
    exact hl _ _ he

theorem mistakes_le (c : Question w d) (b : Response w q) :
    Blocks.mistakes (perfect L v) c b ≤ ∑ i, errors L i (v i) c b := by
  unfold errors
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,Blocks.mistakes]
  apply sum_le_sum
  intro l _
  rw [Blocks.bad]
  split
  · exact Nat.zero_le _
  · rename_i hn
    unfold perfect at hn
    push Not at hn
    obtain ⟨i,s,he⟩ := hn
    have e : error L i (v i) c b (l,s) = 1 := ite_eq_right he
    rw [← e]
    exact (single_le_sum (f:=fun u => error L i (v i) c b (l,u))
      (fun _ _ => Nat.zero_le _) (mem_univ s)).trans
      (single_le_sum (f:=fun j => ∑ u, error L j (v j) c b (l,u))
        (fun _ _ => Nat.zero_le _) (mem_univ i))

def fewSet (c : Question w d) :=
  univ.filter (fun b : Response w q => 16*(q+5)*(∑ i, errors L i (v i) c b) < w)

theorem fewcl [NeZero d] (hq : 3 ≤ q) (hl : Separated L) (hn : ¬Agree v) :
    (∑ c, ((fewSet L v c).card:ℝ)) ≤ Fintype.card (Question w d) * two (-(w:ℝ)/8) := by
  obtain ⟨_,_,hc⟩ := conflict L v hq hl hn
  have hb : Fintype.card (Setting q) = 2^q := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  apply Blocks.few hc hb
  intro c b h
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (mistakes_le L v c b)) (mem_filter.mp h).2

end DirectedSteiner.Clique

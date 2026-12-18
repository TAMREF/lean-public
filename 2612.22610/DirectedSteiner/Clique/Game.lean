import DirectedSteiner.Clique.Samples
import DirectedSteiner.FirstFlag

/-! The public protocol for Clique. The integer threshold in mark is
equivalent to eᵢ ≥ λ w/h. Each repeated query gets its own pair of vectors. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


open Graph
variable {N q w d : ℕ} {G : Graph N}

def repeats (q : ℕ) := 32*height q*q*(q+5)
def side (q : ℕ) := height q*repeats q

abbrev Input (q w d : ℕ) := Coord w × Fin (repeats q) → Pair d
abbrev Output (q w d : ℕ) := Coord w × Fin (repeats q) → Vector d

def mark (q w e : ℕ) := w ≤ 16*(q+5)*height q*e

def delta (w : ℕ) := two (-(w:ℝ)/8)

theorem delta_pos (w : ℕ) : 0 < delta w := two_pos _

theorem entries (d : ℕ) : Fintype.card (Entry d) = d*d := by
  rw [Fintype.card_prod,Fintype.card_fin]

theorem responses (w q : ℕ) : Fintype.card (Response w q) = 2^(q*w) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card,pow_mul]

theorem questions (w d : ℕ) : Fintype.card (Question w d) = (d*d)^w := by
  rw [Fintype.card_fun,Fintype.card_fin,entries]

theorem outputs (q w d : ℕ) : Fintype.card (Output q w d) = 2^(2*d*w*repeats q) := by
  simp only [Output,Coord,Vector,Dim,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,ZMod.card,← pow_mul]
  congr 1
  ring

theorem inputs (q w d : ℕ) : Fintype.card (Input q w d) = (Fintype.card (Output q w d))^2 := by
  rw [Fintype.card_fun,Fintype.card_fun,show Fintype.card (Pair d) =
    Fintype.card (Vector d)*Fintype.card (Vector d) from Fintype.card_prod _ _,mul_pow,sq]

variable (L : Label N w d)

def encodings (q : ℕ) (e : G.Edge) : Finset (Input q w d) :=
  Copies.repeatCode (repeats q) (fun u : Coord w => Matrix.codes (truth L e u.2 u.1))

def publicMap (c : Question w d) (b : Response w q) (i : Stage q) : Input q w d → Output q w d :=
  Copies.repeatMap (repeats q) (fun u : Coord w => Matrix.read (c u.1) (b u.1 (pos i u.2)))

theorem encoding_card (e : G.Edge) :
    (encodings L q e).card = Fintype.card (Output q w d) :=
  Copies.size _ _ (fun _ => Matrix.size _)

theorem copy_image (i : Stage q) (e : G.Edge) (c : Question w d) (b : Response w q) :
    ((encodings L q e).image (publicMap c b i)).card * 2^(repeats q * errors L i e c b) =
      Fintype.card (Output q w d) :=
  Copies.repeat_image _ _ _ (error L i e c b) (fun _ => Matrix.image _ _ _)

theorem perfect_map (v : G.Assignment q) (c : Question w d) (b : Response w q)
    (hb : ∀ l, perfect L v l (c l) (b l)) (i : Stage q) :
    Set.BijOn (publicMap c b i) (encodings L q (v i)) Set.univ := by
  have hz : errors L i (v i) c b = 0 := by
    apply sum_eq_zero
    intro u _
    exact ite_eq_left (hb u.1 i u.2)
  apply Copies.bijection (encoding_card L _)
  simpa only [hz,mul_zero,pow_zero,mul_one] using copy_image L i (v i) c b

def game (G : Graph N) (q : ℕ) : Protocol (G.Choices (q:=q)) (Input q w d)
    (Output q w d) (Question w d) (Response w q) where
  codes _ := encodings L q
  answers _ := univ
  read := publicMap
  witness := Agree
  flag c b v := earliest fun i => mark q w (errors L i (v i) c b)

theorem local_mark (c : Question w d) (b : Response w q) (v u : G.Assignment q) (i : Stage q)
    (ha : Protocol.Agrees (V:=G.Choices) v u i)
    (hf : (game L G q).flag c b v = some i) : (game L G q).flag c b u = some i := by
  obtain ⟨hi,hh⟩ := first_flag.mp hf
  apply first_flag.mpr
  constructor
  · rw [← ha i le_rfl]; exact hi
  · intro j hj; rw [← ha j hj.le]; exact hh j hj

theorem unmarked (hq : 3 ≤ q) (v : G.Assignment q) (c : Question w d) :
    (game L G q).clear v c ⊆ fewSet L v c := by
  intro b hb
  have hn := no_flag.mp (mem_filter.mp hb).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=height q)
  rw [← mul_assoc,mul_sum]
  have : Nonempty (Stage q) := Fin.pos_iff_nonempty.mp (height_pos hq)
  calc
    _ < ∑ _ : Stage q, w := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro i _
      rw [mul_comm (height q)]
      exact Nat.lt_of_not_ge (hn i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end DirectedSteiner.Clique

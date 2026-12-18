import DirectedSteiner.Clique.Game

/-! The first large error cancels the cost of counting all responses.
In particular both local errors are bounded by 2^(−w/8). -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


open Graph
variable {N q w d : ℕ} {G : Graph N} (L : Label N w d)

theorem marked_loss {e : ℕ} (h : mark q w e) : 2*(q*w) ≤ repeats q*e := by
  calc
    _ = 2*q*w := by ring
    _ ≤ 2*q*(16*(q+5)*height q*e) := Nat.mul_le_mul_left _ h
    _ = _ := by unfold repeats; ring

theorem marked_image {i : Stage q} {e : G.Edge} {c : Question w d} {b : Response w q}
    (h : mark q w (errors L i e c b)) :
    (((encodings L q e).image (publicMap c b i)).card : ℝ) ≤
      two (-(2*((q:ℝ)*w))) * Fintype.card (Output q w d) := by
  rw [two_neg,inv_mul_eq_div,le_div_iff₀ (two_pos _)]
  have hu := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (marked_loss h))).trans_eq
    (copy_image L i e c b)
  rw [show (2:ℝ)*(q*w:ℝ) = ((2*(q*w):ℕ):ℝ) by push_cast; ring,two_nat]
  exact_mod_cast hu

theorem response_loss (hq : 3 ≤ q) (w d : ℕ) :
    (Fintype.card (Response w q):ℝ) * (two (-(2*((q:ℝ)*w))) * Fintype.card (Output q w d)) ≤
    delta w * Fintype.card (Output q w d) := by
  rw [responses,Nat.cast_pow,Nat.cast_ofNat,← two_nat,← mul_assoc,← two_add,delta]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply two_mono.monotone
  rw [Nat.cast_mul]
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith [Nat.cast_nonneg (α:=ℝ) w]

set_option maxHeartbeats 2000000 in
theorem bad_mass (hq : 3 ≤ q) (v : G.Assignment q) (c : Question w d) (i : Stage q) :
    (game L G q).mass v c i ≤ delta w * Fintype.card (Output q w d) := by
  have ht := two_pos (-(2*((q:ℝ)*w)))
  apply le_trans _ (response_loss hq w d)
  have hi (b : Response w q) (hb : b ∈ (game L G q).bad v c i) :
      mark q w (errors L i (v i) c b) := (first_flag.mp (mem_filter.mp hb).2).1
  rw [← card_univ (α:=Response w q)]
  apply Protocol.by_responses (game L G q) v c i (by positivity)
  intro b hb
  convert! marked_image L (hi b hb) using 1
  congr 3
  exact Subsingleton.elim _ _

theorem repeats_pos (hq : 3 ≤ q) : 0 < repeats q := by
  have := height_pos hq
  unfold repeats
  positivity

theorem side_pos (hq : 3 ≤ q) : 0 < side q := Nat.mul_pos (height_pos hq) (repeats_pos hq)

theorem branching (hq : 3 ≤ q) (hw : 0 < w) (hd : 0 < d) :
    2 ≤ Fintype.card (Output q w d) := by
  have := repeats_pos hq
  rw [outputs]
  exact Nat.le_self_pow (by positivity) _

theorem laws (G : Graph N) [NeZero d] (hq : 3 ≤ q) (hw : 0 < w) (hl : Separated L) :
    (game L G q).Laws (delta w) (delta w) := by
  refine ⟨height_pos hq,branching hq hw (NeZero.pos d),(delta_pos _).le,(delta_pos _).le,
    fun _ e => encoding_card L e,?_,fun c b _ => local_mark L c b,?_,bad_mass L hq⟩
  · intro v hv c
    obtain ⟨b,hb⟩ := honest_bits L v hq hv c
    exact ⟨b,mem_univ _,perfect_map L v c b hb⟩
  · intro v hn
    apply le_trans _ (fewcl L v hq hl hn)
    exact sum_le_sum fun c _ => Nat.cast_le.mpr (card_le_card (unmarked L hq v c))

end DirectedSteiner.Clique

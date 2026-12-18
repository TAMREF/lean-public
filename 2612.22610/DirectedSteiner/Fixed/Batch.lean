import DirectedSteiner.Fixed.Transfer

/-! Trial families for polynomial-time approximation on actual unit graphs.
Every call is charged. All tape combinations are sound, and one good
vector-sum trial gives acceptance on at least two thirds of the tapes. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Transfer
open Tradeoff

variable {K Z W : Type} [Field K] [Fintype K] [Fintype W] [DecidableEq W] [Fintype Z]
    {p d b w m L a C N μ z : ℕ} {ν : ℝ} {B : Bounds}
    (A : Code K (d*b) w m) (E : K ↪ Vec Bit L) (R : Reader (Index K d L) Z W)
    (S : Algorithm B)

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def solves (P : Prop) (D : Decision) :=
  (∀ t, D.accept t → P) ∧ (P → Often D.accept)

def attempt {V : Fin p → Type} [∀ i, Fintype (V i)]
    (X : ∀ i, V i → Symbol K d b w) (N : ℕ) (hp : 2 ≤ p)
    (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K) : Decision :=
  let P := A.game X E R
  let run := S.operate P.unitGraph ⟨Ports.degree _,Ports.unit_cost _,P.unit_feasible,
    (A.laws X E R (lt_of_lt_of_le (by decide : 0 < 2) hp) hl hq).terminals⟩
  run.inspect (fun D => (P.inspect (P.denormalize D)).Nonempty) (A.work X E R N) none

def trials {J : Type} [Fintype J] {V : J → Fin p → Type} [∀ j i, Fintype (V j i)]
    (X : ∀ j i, V j i → Symbol K d b w) (N : ℕ) (hp : 2 ≤ p) (hl : 0 < L)
    (hq : 2*(d*b) ≤ Fintype.card K) : Decision :=
  Decision.combine fun j => attempt A E R S (X j) N hp hl hq

variable (hp : 2 ≤ p) (hl : 0 < L) (hq : 2*(d*b) ≤ Fintype.card K)
include hp hl hq

omit hp hl hq in
private theorem combine_often {J : Type} [Fintype J] [DecidableEq J]
    {D : J → Decision} (j : J) (hj : Often (D j).accept) :
    Often (Decision.combine D).accept := by
  let T (i : J) := univ.filter fun t => i = j → (D i).accept t
  have sub : Fintype.piFinset T ⊆ univ.filter (fun t => (Decision.combine D).accept t) := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,j,(mem_filter.mp (Fintype.mem_piFinset.mp ht j)).2 rfl⟩
  have rest : ∏ i ∈ univ.erase j, (T i).card =
      ∏ i ∈ univ.erase j, Fintype.card (D i).Tape := by
    refine prod_congr rfl fun i hi => ?_
    simp [T,(mem_erase.mp hi).1]
  unfold Often
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card sub))
  change 2 * Fintype.card (∀ i, (D i).Tape) ≤ 3 * (Fintype.piFinset T).card
  rw [Fintype.card_piFinset,Fintype.card_pi,
    ← mul_prod_erase _ (fun i => (T i).card) (mem_univ j),rest,
    ← mul_prod_erase _ (fun i => Fintype.card (D i).Tape) (mem_univ j),
    ← mul_assoc,← mul_assoc,show T j = univ.filter (D j).accept by simp [T]]
  exact Nat.mul_le_mul_right _ hj

private theorem attempt_spec {V : Fin p → Type} [∀ i, Fintype (V i)]
    (X : ∀ i, V i → Symbol K d b w)
    (hv : ∀ i, Fintype.card (V i) ≤ N) (hN : 0 < N)
    (hm : m ≤ μ*w) (hz : Fintype.card Z ≤ 2^z)
    (hsize : 2^(p*w*loss d L μ z) ≤ N)
    (hg : ∀ n : ℕ, n ≤ N^402 → 3*((p:ℝ)+1)*ratio a ν n < 2^w)
    (ht : ∀ n k : ℕ, 0 < n → two (B.tau n k) ≤ ((C*n^a:ℕ):ℝ))
    (hr : ∀ n k : ℕ, 0 < n → B.ratio n k ≤ ratio a ν n) :
    let D := attempt A E R S X N hp hl hq
    solves (∃ v : History V, (∑ i, X i (v i)) = 0) D ∧
    (S.Deterministic → D.Deterministic) ∧
    ∀ t, D.steps t ≤ charge a C N := by
  let P := A.game X E R
  let n := Fintype.card P.UnitNode
  let k := Fintype.card (Terminal p (Bundle m L W) (Query K d w))
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨P.unitGraph.root⟩
  have hu : UnitInstance P.unitGraph :=
    ⟨Ports.degree _,Ports.unit_cost _,P.unit_feasible,(A.laws X E R (by omega) hl hq).terminals⟩
  let run := S.operate P.unitGraph hu
  have hb : max n (A.work X E R N) ≤ N^402 := by
    apply (A.sizes X E R hp hl hq hN hv hm hz).2.trans
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left N hsize) 201).trans_eq
    rw [← sq,← pow_mul]
  obtain ⟨hvertices,hwork⟩ := max_le_iff.mp hb
  have hgap : 3*((p:ℝ)+1)*B.ratio n k < 2^w :=
    (mul_le_mul_of_nonneg_left (hr n k hn) (by positivity)).trans_lt (hg n hvertices)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t htape
    obtain ⟨v,hv⟩ := htape.2.2.2
    exact ⟨v,(Protocol.verified (P:=P) (A:=P.denormalize (run.output t)) (v:=v) hv).1⟩
  · intro hex
    apply run.good.mono
    intro t htape
    exact ⟨rfl,htape.1,htape.2.1,
      (A.gap X E R (by omega) hl hq (B.ratio_pos n k).le hgap htape).mpr hex⟩
  · exact fun hs => hs P.unitGraph hu
  · intro t
    have hrun : run.steps t ≤ C*n^a := Nat.cast_le.mp ((run.worst t).trans (ht n k hn))
    exact Nat.add_le_add (Nat.add_le_add hwork (Nat.pow_le_pow_left hvertices 6))
      (hrun.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hvertices a)))

theorem batch {J : Type} [Fintype J] {V : J → Fin p → Type} [∀ j i, Fintype (V j i)]
    (X : ∀ j i, V j i → Symbol K d b w)
    (hv : ∀ j i, Fintype.card (V j i) ≤ N) (hN : 0 < N)
    (hm : m ≤ μ*w) (hz : Fintype.card Z ≤ 2^z)
    (hsize : 2^(p*w*loss d L μ z) ≤ N)
    (hg : ∀ n : ℕ, n ≤ N^402 → 3*((p:ℝ)+1)*ratio a ν n < 2^w)
    (ht : ∀ n k : ℕ, 0 < n → two (B.tau n k) ≤ ((C*n^a:ℕ):ℝ))
    (hr : ∀ n k : ℕ, 0 < n → B.ratio n k ≤ ratio a ν n) :
    let D := trials A E R S X N hp hl hq
    solves (∃ j, ∃ v : History (V j), (∑ i, X j i (v i)) = 0) D ∧
    (S.Deterministic → D.Deterministic) ∧
    ∀ t, D.steps t ≤ Fintype.card J * charge a C N := by
  have each (j : J) := attempt_spec A E R S hp hl hq (X j) (hv j) hN hm hz hsize hg ht hr
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro t ⟨j,hj⟩
    exact ⟨j,(each j).1.1 (t j) hj⟩
  · rintro ⟨j,hj⟩
    exact combine_often j ((each j).1.2 hj)
  · exact fun hs => Decision.deterministic (fun j => (each j).2.1 hs)
  · exact Decision.combine_cost (fun j => (each j).2.2)

end DirectedSteiner.Fixed.Transfer

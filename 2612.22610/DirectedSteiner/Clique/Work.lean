import DirectedSteiner.Clique.Effective

/-! Finite scan model. Charge a name comparison per earlier vertex
and candidate word, one public test per possible arc and response,
and a full pair scan at each step of the port construction and pruning.
An oracle taking K n^a steps is charged at the larger of the two sizes. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 4096
variable {N q : ℕ} (G : Graph N)

def largest (q : ℕ) :=
  max (Fintype.card (Vertices G q)) (Fintype.card (reduction G q).UnitNode)

def scans (q : ℕ) :=
  N^2 * words N q + (Fintype.card (Vertices G q))^2 * Fintype.card (Answers N q) +
  2*(largest G q)^3

def sites (t : ℕ → ℕ) (q g K a : ℕ) :=
  if cutoff t q g ≤ N then scans G q + K*(largest G q)^a
  else Fintype.card (Fin q → Fin N) * q^2

theorem large_sizes (p : Large N q) :
    N ≤ largest G q ∧ Fintype.card (Vertices G q) ≤ N^degree ∧
    largest G q ≤ N^degree ∧ words N q ≤ N^degree := by
  obtain ⟨hn,hu,_,hw⟩ := graph_size G p
  have hp : 0 < N := lt_of_lt_of_le (by decide) p.input
  have h := hu.trans (Nat.pow_le_pow_right hp (show 306 ≤ degree by decide))
  exact ⟨hn.trans (le_max_left ..),h,max_le h hw,p.scan_bound.trans
    (Nat.pow_le_pow_right hp (show 34 ≤ degree by decide))⟩

theorem scan_count (p : Large N q) : scans G q ≤ 4*(N^degree)^3 := by
  obtain ⟨hn,hu,hm,hw⟩ := large_sizes G p
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left (hn.trans hm) 2) hw
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) ((response_size p).trans hw)
  have h₃ := Nat.pow_le_pow_left hm 3
  rw [← pow_succ,show 2+1 = 3 by rfl] at h₁ h₂
  unfold scans
  omega

theorem fpt_work {t : ℕ → ℕ} {g K a : ℕ} (hq : 3 ≤ q) (hN : q ≤ N) :
    sites G t q g K a ≤ (cutoff t q g ^ q * q^2 + 4 + K) * N^(degree*(3+a)) := by
  have hn : 0 < N := by omega
  have h1 : 1 ≤ N^(degree*(3+a)) := Nat.one_le_pow _ _ hn
  rw [sites]
  split
  · rename_i hc
    have p := (sufficient hq hN hc).1
    have hw := (large_sizes G p).2.2.1
    have h₁ : scans G q ≤ 4*N^(degree*(3+a)) := by
      apply (scan_count G p).trans
      rw [pow_mul N degree (3+a)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos hn _) (by omega))
    have h₂ := (overhead K a _ hw).trans (Nat.mul_le_mul_left K
      (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left degree (show a ≤ 3+a by omega))))
    exact (Nat.add_le_add h₁ h₂).trans (by rw [add_mul,add_mul]; omega)
  · rename_i hc
    apply (Nat.mul_le_mul_right (q^2) (fallback (lt_of_not_ge hc))).trans
    exact le_trans (by omega : _ ≤ cutoff t q g ^ q * q^2 + 4 + K) (Nat.le_mul_of_pos_right _ h1)

theorem nontrivial (t : ℕ → ℕ) (q g : ℕ) (hq : 3 ≤ q) :
    ∃ N, q ≤ N ∧ cutoff t q g ≤ N ∧ Large N q ∧ 128*(height q+1) ≤ blocks N q :=
  let N := max q (cutoff t q g)
  have hc : cutoff t q g ≤ N := le_max_right ..
  have hn : q ≤ N := le_max_left ..
  ⟨N,hn,hc,(sufficient hq hn hc).1,(sufficient hq hn hc).2.2.1⟩

end DirectedSteiner.Clique

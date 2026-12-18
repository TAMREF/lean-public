import Mathlib.Data.Nat.Log
import DirectedSteiner.Lower.HeavyPrize
import DirectedSteiner.Lower.PrizeBall

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768


theorem slack_group {A : Arcs V} {p : V → ℝ} {B : ℕ}
    (ha : A ⊆ G.arcs) (hc : c.bill A ≤ B)
    (hi : ∀ e ∈ G.arcs, ∃ n : ℕ, c.val e = n)
    (hp : ∀ t ∈ G.terminals, 0 ≤ p t) (hx : 0 < value G p A) :
    ∃ S ⊆ hits G A, S.Nonempty ∧
      value G p A ≤ ((Nat.log 2 B : ℝ)+2) * gain p S ∧
      ∃ d : ℕ, (d = 0 ∨ ∃ i ≤ Nat.log 2 B, d = 2^i) ∧
        (∀ t ∈ S, (B:ℝ) - 2*d ≤ (subgraph G A).dist c G.root t) ∧
        (∀ t ∈ S, (subgraph G A).dist c G.root t ≤ (B:ℝ) - d) := by
  let H := subgraph G A
  let n (t : V) := ∑ e ∈ H.route c G.root t, ⌊c.val e⌋₊
  let s (t : V) := B - n t
  have hn (t : V) : (n t : ℝ) = H.dist c G.root t := by
    unfold n Net.dist Cost.bill
    rw [Nat.cast_sum]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨m,hm⟩ := hi e (ha (H.valid_route c G.root t he))
    rw [hm,Nat.floor_natCast]
  have hs (t : V) (ht : t ∈ hits G A) : (s t : ℝ) = B - H.dist c G.root t := by
    have hd : H.dist c G.root t ≤ B :=
      (H.distance_bound c G.root t (Subset.refl A) (mem_filter.mp ht).2).trans hc
    have hle : n t ≤ B := Nat.cast_le.mp ((hn t).trans_le hd)
    rw [← hn,Nat.cast_sub hle]
  let f (t : V) := if s t = 0 then 0 else Nat.log 2 (s t) + 1
  let d (i : ℕ) := if i = 0 then 0 else 2 ^ (i-1)
  have hf (t : V) (_ : t ∈ hits G A) : f t < Nat.log 2 B + 2 := by
    have h : Nat.log 2 (s t) ≤ Nat.log 2 B := Nat.log_mono_right (Nat.sub_le ..)
    unfold f
    split <;> omega
  have hscale (t : V) : d (f t) ≤ s t ∧ s t ≤ 2 * d (f t) := by
    by_cases h : s t = 0
    · simp [f,d,h]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s t)
    rw [pow_succ,mul_comm] at hlt
    simpa [f,d,h] using And.intro (Nat.pow_log_le_self 2 h) hlt.le
  have hne : (hits G A).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro he
    simp [value,gain,he] at hx
  obtain ⟨i,hi',hU,hgain⟩ := heavy_prize hne
    (fun t ht => hp t (mem_filter.mp ht).1) f hf
  let S := (hits G A).filter fun t => f t = i
  have hb (t : V) (ht : t ∈ S) : (d i : ℝ) ≤ B - H.dist c G.root t ∧
      (B : ℝ) - H.dist c G.root t ≤ 2 * d i := by
    obtain ⟨ht',he⟩ := mem_filter.mp ht
    rw [← hs t ht',← he]
    exact_mod_cast hscale t
  refine ⟨S,filter_subset _ _,hU,?_,d i,?_,?_,?_⟩
  · simpa only [value,S,Nat.cast_add,Nat.cast_ofNat] using hgain
  · by_cases h : i = 0
    · left; simp [d,h]
    · exact Or.inr ⟨i-1,by omega,ite_eq_right h⟩
  · intro t ht
    change _ ≤ H.dist c G.root t
    linarith only [(hb t ht).2]
  · intro t ht
    change H.dist c G.root t ≤ _
    linarith only [(hb t ht).1]

end DirectedSteiner.Rounding.Prize

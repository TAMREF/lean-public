import DirectedSteiner.Lower.HeavyPrize
import DirectedSteiner.Lower.CanopyWeight
import DirectedSteiner.Lower.TraceInterval

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Prize

variable {V : Type} [Fintype V] {G : Net V} {c : Cost V} {j : ℕ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

theorem cut_tree {p : V → ℝ} {A : Arcs V} {D : ℝ} (hd : 0 < D)
    (hp : ∀ t ∈ G.terminals, 0 ≤ p t) (hpos : 0 < value G p A) :
    ∃ S ⊆ hits G A, S.Nonempty ∧ piece c G.root A S D ∧
      value G p A ≤ (1 + (⌊2*c.bill A / D⌋₊ : ℝ)) * gain p S := by
  have hn : (hits G A).Nonempty := by
    apply nonempty_of_ne_empty
    intro he
    simp [value,gain,he] at hpos
  let H : Net V := ⟨G.root,hits G A,A⟩
  have ha : H.Feasible A := ⟨Subset.refl _,fun _ ht => (mem_filter.mp ht).2⟩
  obtain ⟨t,ht,hr,hs,hthin,_⟩ := Canopy.compress ha hn
  change t.root = G.root at hr
  change t.sites = hits G A at hs
  have hw := trace_cost c hthin
  obtain ⟨f,hf,cover⟩ := trace_interval c ht hthin
  rw [hs] at hf
  rw [hs,hr] at cover
  let g (x : V) := ⌊f x / D⌋₊
  let N := ⌊2*c.bill A / D⌋₊ + 1
  have hb : ∀ x ∈ hits G A, g x < N := by
    intro x hx
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      ((hf x hx).2.trans (mul_le_mul_of_nonneg_left hw (by norm_num))) hd.le)
  obtain ⟨i,_,hS,hgain⟩ := heavy_prize hn (fun x hx => hp x (mem_filter.mp hx).1) g hb
  let S := (hits G A).filter fun x => g x = i
  have sub : S ⊆ hits G A := filter_subset _ _
  refine ⟨S,sub,hS,?_,?_⟩
  · have hlen : ((i:ℝ)+1)*D - i*D = D := by ring
    have hc := cover (i*D) (((i:ℝ)+1)*D) (by linarith) S sub
    rw [hlen] at hc
    apply hc
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    change ⌊f x / D⌋₊ = i at he
    rw [← he]
    exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hf x hx).1 hd.le)),
      ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)).le⟩
  · simpa only [value,S,N,Nat.cast_add,Nat.cast_one,add_comm] using hgain

end DirectedSteiner.Rounding.Prize

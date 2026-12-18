import DirectedSteiner.Lower.OddSeeds
import DirectedSteiner.Lower.StageMain
import DirectedSteiner.Lower.SeedCount
import DirectedSteiner.Lower.InitialRest
import DirectedSteiner.Lower.FinalRest

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable [Fact p.Prime]

theorem iterate_seeds (hn : 8 ≤ n) (hp : GoodPrime n p) (r : ℕ) :
    ∃ (A L : Type) (fa : Fintype A) (_ha : Nonempty A) (fl : Fintype L)
      (α u : A → Cube n) (τ : Cube n → Equiv.Perm A) (g : L → A → Bool),
      @Fintype.card A fa ≤ 2^(bitBudget n r) ∧ @Fintype.card L fl ≤ bitBudget n r ∧
        Realizes α u τ g p ((smaller n)^[r] n) := by
  induction r with
  | zero =>
    have h2 : (2:ZMod p) ≠ 0 := by
      have hl : 2 < p := lt_of_le_of_lt
        ((by decide : 2 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide) hn)) hp.2.1
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hl)
    refine ⟨Cube n,Fin n,inferInstance,inferInstance,inferInstance,id,id,flipPerm,basisBit,
      by simp [Cube,bitBudget],by simp [bitBudget],?_,?_⟩
    · intro i s
      exact funext fun j => Bool.xor_comm (s j) (i j)
    · intro f
      refine ⟨0,_,initial_rest h2 f,?_⟩
      intro i s
      change f i = 0 + f (flips (flips i s) s)
      have h : flips (flips i s) s = i := by funext j; simp [flips]
      rw [h,zero_add]
  | succ r ih =>
    obtain ⟨A,L,fa,ha,fl,α,u,τ,g,hA,hL,hreal⟩ := ih
    let _ : Fintype A := fa
    let _ : Nonempty A := ha
    let _ : Fintype L := fl
    choose σ hσ using extend_perm (p:=p) α τ g
    obtain ⟨hl',ha'⟩ := grow_seed hp.2.2.1 hL hA
    refine ⟨A × Fresh n p L,Next n L,inferInstance,inferInstance,inferInstance,
      fun s => α s.1,fun s => u s.1,σ,nextGen n p g,ha',hl',?_⟩
    rw [Function.iterate_succ_apply']
    constructor
    · intro i s
      rw [hσ]
      exact hreal.1 i s.1
    · intro f
      obtain ⟨a,v,hv,he⟩ := hreal.2 f
      let c (l : L) (s : A × Fresh n p L) := g l s.1
      let pad (j : Fin n) (l : L) (s : A × Fresh n p L) := s.2 j l
      have hc (l : L) : gens (ZMod p) c l ∈ degSpace (gens (ZMod p) (nextGen n p g)) 1 :=
        deg_var (g:=gens (ZMod p) (nextGen n p g)) (.inl l)
      have hv' := pull_rest (fun s : A × Fresh n p L => s.1) hv
      obtain ⟨F,w,hw,hF⟩ := reduce_stage hn hp (pad:=pad) hc (pad_degree hp.2.2.1 g) hv'
      refine ⟨fun s => a s.1 + F (u s.1) s.2,w,hw,?_⟩
      intro i s
      rw [hσ]
      change f i = a (τ i s.1) + F (u (τ i s.1))
        (expose (flips i (α s.1)) s.2 (fun l => g l s.1)) + w (flips i (α s.1),s)
      rw [hreal.1,he i s.1,add_assoc]
      exact congrArg (a (τ i s.1) + ·) (hF (flips i (α s.1)) s)

theorem cube_reader (hn : 8 ≤ n) (hp : GoodPrime n p) :
    ∃ (A : Type) (fa : Fintype A) (_ha : Nonempty A)
      (α : A → Cube n) (τ : Cube n → Equiv.Perm A),
      @Fintype.card A fa ≤ 2^(bitBudget n (rounds n)) ∧
      ∀ f : Cube n → ZMod p, ∃ (a : A → ZMod p) (c : A → Low n (cutoff n) → ZMod p),
        ∀ i s, f i = a (τ i s) + ∑ S, chi S.val (flips i (α s)) * c s S := by
  obtain ⟨A,L,fa,ha,fl,α,u,τ,g,hA,_,hreal⟩ := iterate_seeds hn hp (rounds n)
  refine ⟨A,fa,ha,α,τ,hA,fun f => ?_⟩
  obtain ⟨a,r,hr,he⟩ := hreal.2 f
  obtain ⟨c,hc⟩ := final_rest (final_degree n) hr
  refine ⟨a,c,fun i s => ?_⟩
  rw [he,hc]

end DirectedSteiner.Fixed.Odd.Construction

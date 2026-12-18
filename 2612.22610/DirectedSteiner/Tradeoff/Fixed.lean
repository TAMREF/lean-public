import DirectedSteiner.Tradeoff.Time
import DirectedSteiner.Tradeoff.Attempt

/-! Theorem 11.2. With a specified target the procedure makes one
untimed solver call. The exponent η is never used by the procedure. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Tradeoff

open SAT Filter
namespace Target
variable {P : Target} {s : ℕ}

variable {B : Bounds} (A : Algorithm B)

def solve (P : Target) : Program :=
  fun s F => if v : P.Valid s then v.pair.perform F A none else Decision.enumerate F

theorem fixed_tapes (P : Target) (hd : A.Deterministic) :
    Program.Deterministic (P.solve A) := by
  intro s F
  rw [solve]
  split
  · rename_i v; exact v.pair.deterministic F A hd _
  · exact inferInstanceAs (Subsingleton Unit)

theorem valid_trials {C : ℝ} (hc : 0 < C)
    (he : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ n →
      B.tau n k ≤ C*(lg n)^(1+P.η) ∧ B.lam n k ≤ C*((lg n)^P.γ+lg (lg n))) :
    ∀ᶠ s : ℕ in atTop, ∀ F : Formula s,
      (P.solve A s F).Correct F ∧ ∀ w, ((P.solve A s F).steps w:ℝ) ≤
        two ((C+8)*(1210*P.space s)^(1+P.η)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [P.admissible,P.small_power C,small_log C hc,eventually_ge_atTop N]
    with s v hx hy hs
  intro F
  rw [solve,dite_eq_left v]
  obtain ⟨hn,hk,hkn,_,hl,ht⟩ := v.pair.sizes F
  obtain ⟨hspeed,hratio⟩ := hN _ (hs.trans ((show s ≤ 4*s by omega).trans hn)) _ hk hkn
  constructor
  · apply v.pair.correct F A _ (by intro r h; cases h)
    exact (add_le_add le_rfl hratio).trans_lt (gap v hc hx hy hn hl)
  · intro w
    apply (v.pair.full F A w).trans
    apply process_cost _ hc (by linarith [P.time]) (ht.trans v.sizes)
      (hl.trans v.sizes) (zero_le_one.trans (v.low hn)) hspeed
    linarith [P.space_ge v.positive]

theorem fixedtarget (P : Target) (hp : B.Fixed P.γ P.η) :
    ∃ n, Program.Correct (Program.initial (P.solve A) n) ∧
      Program.Within (Program.initial (P.solve A) n) ((1+P.η)/(2-P.γ)) ∧
      (A.Deterministic → Program.Deterministic (Program.initial (P.solve A) n)) := by
  obtain ⟨C,hC,hb⟩ := hp
  have h := valid_trials (P:=P) A hC hb
  apply Program.pad _ (h.mono fun s hx F => (hx F).1) _ (fixed_tapes A P)
  intro δ hδ
  filter_upwards [h,P.time_bound C hδ] with s hs hl
  exact fun F w => ((hs F).2 w).trans (two_mono.monotone hl)

end Target
end DirectedSteiner.Tradeoff

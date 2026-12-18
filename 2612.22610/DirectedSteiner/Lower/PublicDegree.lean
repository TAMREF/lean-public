import DirectedSteiner.Lower.PublicPolynomial
import DirectedSteiner.Lower.WalshSigns

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction
open Polynomial
variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {I L L' A K : Type} [Fintype I] [Field K]

theorem pub_degree (θ : I → K) (μ : (I → Bool) → K)
    {q : ℕ → K[X]} (hq : Corrections q) (d : ℕ) (t : Fin m → L)
    {c : L → A → Bool} {pad : I → L → A → K} {g : L' → A → Bool}
    (hc : ∀ l, gens K c l ∈ degSpace (gens K g) 1)
    (hp : ∀ i l, pad i l ∈ degSpace (gens K g) 1) (S : Finset I) :
    (fun a => walsh (fun u => pub q θ μ d t u
      (expose u (fun i l => pad i l a) (fun l => c l a))) S) ∈
        degSpace (gens K g) (m+2*d) := by
  have scale_mem {V : Submodule K (A → K)} (z : K) {F : A → K} (hF : F ∈ V) :
      (fun a => z * F a) ∈ V := V.smul_mem z hF
  have sum_mem' {U : Type} [Fintype U] {V : Submodule K (A → K)}
      {F : U → A → K} (hF : ∀ u, F u ∈ V) : (fun a => ∑ u, F u a) ∈ V := by
    rw [← Finset.sum_fn univ F]
    exact V.sum_mem (fun u _ => hF u)
  have hex (u : I → Bool) (i : I) (l : L) :
      (fun a => expose u (fun j l => pad j l a) (fun l => c l a) i l) ∈
        degSpace (gens K g) 1 := by
    exact (degSpace (gens K g) 1).add_mem (hp i l) (scale_mem (sg (u i)) (hc l))
  unfold walsh
  apply scale_mem
  apply sum_mem'
  intro u
  apply scale_mem
  unfold pub
  apply scale_mem
  apply sum_mem'
  intro σ
  apply scale_mem
  let y (k : Fin m) (a : A) := ∑ i, θ i * sg (σ i) *
    expose u (fun j l => pad j l a) (fun l => c l a) i (t k)
  apply scaled_degree (y:=y) hq _ d
  intro k
  exact sum_mem' (fun i => scale_mem (θ i * sg (σ i)) (hex u i (t k)))

end DirectedSteiner.Fixed.Odd.Construction

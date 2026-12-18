import DirectedSteiner.Clique.Work

/-! Theorem 1.3, reduction core. Small inputs use enumeration. The large
branch calls the approximation once and accepts only an inspected clique.
The bounds are on the generated instances, finite scans and oracle calls.
The complexity-class identification is external to this reduction. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Clique


set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 4096

variable {N q : ℕ} (G : Graph N)

def enumerate (q : ℕ) :=
  univ.filter fun a : Fin q → Fin N => Function.Injective a ∧
    ∀ i j, i ≠ j → G.adj (a i) (a j)

theorem brute (q : ℕ) : (enumerate G q).Nonempty ↔ G.Has q := by
  simp only [enumerate,filter_nonempty_iff,mem_univ,true_and,Graph.Has]

def verify (t : ℕ → ℕ) (q g : ℕ) (answer : Unit → Finset (Arcs G q)) : Prop :=
  if cutoff t q g ≤ N then accepts G q (answer ()) else (enumerate G q).Nonempty

def verifyUnit (t : ℕ → ℕ) (q : ℕ)
    (answer : Unit → Finset (reduction G q).UnitEdge) :=
  verify G t q 1 (fun _ => (reduction G q).denormalize (answer ()))

variable {G} {ρ : ℕ → ℝ} {t : ℕ → ℕ}

theorem one_sided (hq : 3 ≤ q) {g : ℕ} {answer}
    (h : verify G t q g answer) : G.Has q := by
  unfold verify at h
  split at h
  · exact accept_sound hq h
  · exact (brute G q).mp h

theorem integral_specs (p : Large N q) :
    (reduction G q).graph.height = q*(q-1)+1 ∧
    (reduction G q).graph.Spans (reduction G q).graph.arcs ∧
    (∀ j, (reduction G q).graph.price j ≤ Fintype.card (Vertices G q)) ∧
    N ≤ Fintype.card (Vertices G q) ∧ Fintype.card (Vertices G q) ≤ N^degree := by
  have : Nonempty (Tests N q) := Fintype.card_pos_iff.mp (tests_pos p)
  have h := reduction_laws G p
  obtain ⟨hn,hu,_⟩ := graph_size G p
  exact ⟨transition_count q,(reduction G q).feasible,fun j => (Protocol.price_bound h j).trans
    (Protocol.scale_bound h),hn,hu.trans (Nat.pow_le_pow_right (by have := p.input; omega)
      (show 306 ≤ degree by decide))⟩

theorem unit_specs (p : Large N q) :
    (∀ x, (reduction G q).unitGraph.degree x ≤ 3) ∧
    (∀ D, (reduction G q).unitGraph.cost D = D.card) ∧
    (reduction G q).unitGraph.Spans (reduction G q).unitGraph.arcs ∧
    N ≤ Fintype.card (reduction G q).UnitNode ∧
      Fintype.card (reduction G q).UnitNode ≤ N^degree :=
  ⟨Ports.degree _,Ports.unit_cost _,(reduction G q).unit_feasible,(graph_size G p).2.2⟩

theorem fptmain_unit (eff : Effective ρ t) (hq : 3 ≤ q) (hN : q ≤ N)
    (answer : Unit → Finset (reduction G q).UnitEdge)
    (success : cutoff t q 1 ≤ N →
      (reduction G q).unitGraph.Approx (ρ (Fintype.card (reduction G q).UnitNode)) (answer ())) :
    verifyUnit G t q answer ↔ G.Has q := by
  unfold verifyUnit verify
  split
  · rename_i hc
    obtain ⟨p,ht,hw,hg⟩ := sufficient hq hN hc
    obtain ⟨_,_,_,hn,hu⟩ := unit_specs (G:=G) p
    have hr := with_multiplier p eff ht hn hu hg
    rw [Nat.cast_one,one_mul] at hr
    exact unit_approx p hw (zero_le_one.trans (eff.one _)) hr (success hc)
  · exact brute G q

theorem fptmain_height (eff : Effective ρ t) (hq : 3 ≤ q) (hN : q ≤ N)
    (g : ℕ → ℕ) (answer : Unit → Finset (Arcs G q))
    (success : cutoff t q (g (transitions q)) ≤ N →
      (reduction G q).graph.Approx
        (g (transitions q) * ρ (Fintype.card (Vertices G q))) (answer ())) :
    verify G t q (g (transitions q)) answer ↔ G.Has q := by
  unfold verify
  split
  · rename_i hc
    obtain ⟨p,ht,hw,hg⟩ := sufficient hq hN hc
    obtain ⟨_,_,_,hn,hu⟩ := integral_specs (G:=G) p
    exact integral_approx p hw (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (eff.one _)))
      (with_multiplier p eff ht hn hu hg) (success hc)
  · exact brute G q

/-- A finite random tape can be shared by the oracle and the verifier.
The promise on success is needed only in the positive case. -/
theorem randomized {Ω : Type} [Fintype Ω] [Nonempty Ω] (hq : 3 ≤ q) (g : ℕ)
    (answers : Ω → Unit → Finset (Arcs G q)) (success : Finset Ω)
    (hs : 2 * Fintype.card Ω ≤ 3 * success.card)
    (correct : ∀ x ∈ success, G.Has q → verify G t q g (answers x)) :
    let acceptsTape := univ.filter fun x => verify G t q g (answers x)
    (¬G.Has q → acceptsTape = ∅) ∧
    (G.Has q → 2 * Fintype.card Ω ≤ 3 * acceptsTape.card) := by
  constructor
  · intro hn
    exact filter_eq_empty_iff.mpr fun x _ ha => hn (one_sided hq ha)
  · intro hh
    exact hs.trans (Nat.mul_le_mul_left _
      (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,correct x hx hh⟩))

theorem randomized_unit {Ω : Type} [Fintype Ω] [Nonempty Ω] (eff : Effective ρ t)
    (hq : 3 ≤ q) (hN : q ≤ N) (ans : Ω → Unit → Finset (reduction G q).UnitEdge)
    (good : Finset Ω) (hs : 2*Fintype.card Ω ≤ 3*good.card)
    (hit : ∀ x ∈ good, cutoff t q 1 ≤ N → (reduction G q).unitGraph.Approx
      (ρ (Fintype.card (reduction G q).UnitNode)) (ans x ())) :
    let tapes := univ.filter (fun x => verifyUnit G t q (ans x))
    (¬G.Has q → tapes = ∅) ∧ (G.Has q → 2*Fintype.card Ω ≤ 3*tapes.card) :=
  randomized (G:=G) (t:=t) hq 1 (fun x _ => (reduction G q).denormalize (ans x ()))
    good hs (fun x hx => (fptmain_unit eff hq hN _ (hit x hx)).mpr)

theorem randomized_height {Ω : Type} [Fintype Ω] [Nonempty Ω] (eff : Effective ρ t)
    (hq : 3 ≤ q) (hN : q ≤ N) (g : ℕ → ℕ) (ans : Ω → Unit → Finset (Arcs G q))
    (good : Finset Ω) (hs : 2*Fintype.card Ω ≤ 3*good.card)
    (hit : ∀ x ∈ good, cutoff t q (g (transitions q)) ≤ N → (reduction G q).graph.Approx
      (g (transitions q) * ρ (Fintype.card (Vertices G q))) (ans x ())) :
    let tapes := univ.filter (fun x => verify G t q (g (transitions q)) (ans x))
    (¬G.Has q → tapes = ∅) ∧ (G.Has q → 2*Fintype.card Ω ≤ 3*tapes.card) :=
  randomized hq _ ans good hs (fun x hx => (fptmain_height eff hq hN g _ (hit x hx)).mpr)

end DirectedSteiner.Clique

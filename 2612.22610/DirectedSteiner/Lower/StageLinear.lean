import DirectedSteiner.Lower.StageSpaces

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Fixed.Odd.Construction

variable {b d m n p : ℕ}
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 65536

variable {A L L' : Type} [Fact p.Prime] {k : ℕ}
    {c : L → A → Bool} {g : L' → A → Bool} {pad : Fin n → L → A → ZMod p}

private theorem rest_induction {P : (Cube n × A → ZMod p) → Prop}
    (h0 : P 0) (hadd : ∀ f u, P f → P u → P (f + u))
    (hsmul : ∀ (r : ZMod p) f, P f → P (r • f))
    (hbase : ∀ S : Finset (Fin n), S.card ≤ k → ∀ m ≤ 3*n-2*S.card, ∀ t : Fin m → L,
      P (atom S (fun a => ∏ i, gens (ZMod p) c (t i) a)))
    {f : Cube n × A → ZMod p} (hf : f ∈ rest n p c k) : P f := by
  unfold rest at hf
  refine Submodule.span_induction (p:=fun x _ => P x) ?_ h0
    (fun x y _ _ => hadd x y) (fun r x _ => hsmul r x) hf
  rintro x ⟨S,hs,v,hv,rfl⟩
  unfold degSpace at hv
  refine Submodule.span_induction (p:=fun u _ => P (atom S u)) ?_ ?_ ?_ ?_ hv
  · rintro u ⟨m,hm,t,rfl⟩
    exact hbase S hs m hm t
  · have he : atom S (0 : A → ZMod p) = 0 := by funext x; simp [atom]
    rw [he]
    exact h0
  · intro u v _ _ hu hv
    have he : atom S (u+v) = atom S u + atom S v := by funext x; simp [atom,mul_add]
    rw [he]
    exact hadd _ _ hu hv
  · intro r u _ hu
    have he : atom S (r • u) = r • atom S u := by funext x; simp [atom,mul_left_comm]
    rw [he]
    exact hsmul _ _ hu

private theorem gens_product (hc : ∀ l, gens (ZMod p) c l ∈ degSpace (gens (ZMod p) g) 1)
    (t : Fin m → L) :
    (fun a => ∏ i, gens (ZMod p) c (t i) a) ∈ degSpace (gens (ZMod p) g) m := by
  induction m with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact deg_const _
  | succ m ih =>
    simp only [Fin.prod_univ_castSucc]
    exact deg_mul (ih (fun i => t i.castSucc)) (hc (t (Fin.last m)))

theorem reduce_all (hc : ∀ l, gens (ZMod p) c l ∈ degSpace (gens (ZMod p) g) 1)
    (hlarge : ∀ S : Finset (Fin n), cutoff n < S.card → S.card ≤ k →
      ∀ m ≤ 3*n-2*S.card, ∀ t : Fin m → L, reduces c g pad (smaller n k)
        (atom S (fun a => ∏ i, gens (ZMod p) c (t i) a)))
    {f : Cube n × A → ZMod p} (hf : f ∈ rest n p c k) :
    reduces c g pad (smaller n k) f := by
  refine rest_induction (P:=reduces c g pad (smaller n k)) ?_ ?_ ?_ ?_ hf
  · exact ⟨0,0,Submodule.zero_mem _,by simp⟩
  · rintro f u ⟨F,v,hv,hF⟩ ⟨U,w,hw,hU⟩
    refine ⟨F+U,v+w,Submodule.add_mem _ hv hw,fun x a => ?_⟩
    simp only [Pi.add_apply,hF,hU]
    ring
  · rintro r f ⟨F,v,hv,hF⟩
    refine ⟨r • F,r • v,Submodule.smul_mem _ _ hv,fun x a => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,hF,mul_add]
  · intro S hs m hm t
    rcases le_or_gt S.card (cutoff n) with hsmall|hbig
    · refine ⟨0,atom S (fun a => ∏ i, gens (ZMod p) c (t i) a),?_,by simp⟩
      apply Submodule.subset_span
      exact ⟨S,hsmall.trans (le_max_left ..),_,deg_mono hm (gens_product hc t),rfl⟩
    exact hlarge S hbig hs m hm t

theorem pull_rest {B : Type} (r : B → A)
    {f : Cube n × A → ZMod p} (hf : f ∈ rest n p c k) :
    (fun x : Cube n × B => f (x.1,r x.2)) ∈ rest n p (fun i b => c i (r b)) k := by
  let g := fun i b => c i (r b)
  refine rest_induction (P:=fun u => (fun x : Cube n × B => u (x.1,r x.2)) ∈ rest n p g k)
    (Submodule.zero_mem _) (fun _ _ hu hv => Submodule.add_mem _ hu hv)
    (fun z _ hu => Submodule.smul_mem _ z hu) ?_ hf
  intro S hs m hm t
  apply Submodule.subset_span
  refine ⟨S,hs,fun b => ∏ i, gens (ZMod p) g (t i) b,?_,rfl⟩
  exact Submodule.subset_span ⟨m,hm,t,rfl⟩

end DirectedSteiner.Fixed.Odd.Construction

import DirectedSteiner.Lower.IntegralPoint
import DirectedSteiner.Lower.Evaluation
import DirectedSteiner.Lower.LinearMoments

noncomputable section
open Finset Matrix
open scoped Classical
namespace DirectedSteiner.Lower.Flow

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}
    {d M : ℕ} {ρ : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

omit [Fintype X] [Fintype T] in
private theorem slice {V : Type} [AddCommGroup V] [Module ℝ V]
    (L : Moments X T →ₗ[ℝ] V) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      ∃ (F : V →ₗ[ℝ] E) (b : E), ∀ z, F z = b ↔ ∃ y, L y = z ∧ y ∅ = 1 := by
  let A : Moments X T →ₗ[ℝ] V × ℝ := L.prod (LinearMap.proj ∅)
  let U := LinearMap.range A
  let F := U.mkQ.comp (LinearMap.inl ℝ V ℝ)
  refine ⟨(V × ℝ) ⧸ U, inferInstance, inferInstance, F, -U.mkQ (0,1), fun z => ?_⟩
  have join : (z,(1:ℝ)) = (z,0) + (0,1) := by simp
  change U.mkQ (z,0) = -U.mkQ (0,1) ↔ _
  rw [← add_eq_zero_iff_eq_neg,← map_add,← join,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Prod.fst hy,congrArg Prod.snd hy⟩,
    fun ⟨y,h₁,h₂⟩ => ⟨y,Prod.ext h₁ h₂⟩⟩

omit [Fintype T] in
private theorem encode {V : Type} [AddCommGroup V] [Module ℝ V]
    (L : Moments X T →ₗ[ℝ] V) (cone : V → Prop)
    (cost : X × X → V →ₗ[ℝ] ℝ)
    (cost_eq : ∀ e y, cost e (L y) = y {(none,e)})
    (P : Moments X T → Prop) (hp : ∀ y, P y ↔ y ∅ = 1 ∧ cone (L y))
    (he : ∀ a, feasible G a → P (Eval a)) (h : gap G P M ρ) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      ∃ (F : V →ₗ[ℝ] E) (b : E) (Y : Arcs X → V),
        ∀ w : X × X → ℝ, (∀ e, ∃ j : ℕ, j ≤ M ∧ w e = j) →
        ∃ (f : V →ₗ[ℝ] ℝ) (u : ℝ),
        (∀ A, G.Tree A → G.Spans A → (∀ D ⊆ A, G.Spans D → D = A) →
          cone (Y A) ∧ F (Y A) = b ∧ f (Y A) + u = ∑ e ∈ A, w e) ∧
        (∀ Z, cone Z → F Z = b → ∀ q : ℝ,
          (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) → q ≤ ρ * (f Z + u)) := by
  obtain ⟨E,ae,me,F,b,hF⟩ := slice L
  let _ := ae
  let _ := me
  have ex (A : Arcs X) : ∃ a : Var X T → Bool, G.Tree A → G.Spans A →
      feasible G a ∧ ∀ e, a (none,e) = true ↔ e ∈ A := by
    by_cases ha : G.Tree A ∧ G.Spans A
    · obtain ⟨a,ha'⟩ := integral_point G A ha.1 ha.2
      exact ⟨a,fun _ _ => ha'⟩
    exact ⟨fun _ => false,fun ht hs => (ha ⟨ht,hs⟩).elim⟩
  choose a ha using ex
  refine ⟨E,ae,me,F,b,fun A => L (Eval (a A)),fun w hw => ?_⟩
  let f : V →ₗ[ℝ] ℝ := ∑ e ∈ G.arcs, w e • cost e
  have hf (y) : f (L y) + 0 = bill G y w := by
    simp [f,LinearMap.sum_apply,cost_eq,bill]
  refine ⟨f,0,?_,?_⟩
  · intro A ht hs _
    obtain ⟨hok,hbit⟩ := ha A ht hs
    obtain ⟨hone,hcone⟩ := (hp _).mp (he _ hok)
    refine ⟨hcone,(hF _).mpr ⟨_,rfl,hone⟩,?_⟩
    rw [hf,bill]
    have sub : A ⊆ G.arcs := G.valid_iff.mp ht.1
    calc
      _ = ∑ e ∈ G.arcs, if e ∈ A then w e else 0 := by
        apply sum_congr rfl
        intro e _
        simp [Eval,point,hbit e]
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  · intro Z hZ hb q hq
    obtain ⟨y,rfl,h1⟩ := (hF Z).mp hb
    rw [hf]
    exact h w hw y ((hp y).mpr ⟨h1,hZ⟩) q hq

theorem sa_formulation (h : gap G (SA G d) M ρ) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      BoundedLinearFormulation G M ρ (SAIndex X T d) E := by
  obtain ⟨L,hL⟩ := sa_linear G d
  let z : Mono (Var X T) d := ⟨∅,by simp⟩
  let pos (e : X × X) : Row X T := .inr (.inl (true,(none,e)))
  let cost (e : X × X) : (SAIndex X T d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (pos e,z,z)
  apply encode L (fun v => 0 ≤ v) cost _ (SA G d) _ (fun _ ha => (evaluation ha d).1) h
  · intro e y
    rw [hL]
    change sherali G d y (pos e,z,z) = _
    simp [sherali,z,pos,affine,literal,positive]
  · intro y
    rw [hL]
    rfl

theorem sos_formulation (h : gap G (SOS G d) M ρ) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      BoundedFormulation G M ρ (SOSIndex X T d) E := by
  obtain ⟨L,hL⟩ := sos_linear G d
  let z : Mono (Var X T) d := ⟨∅,by simp⟩
  let pos (e : X × X) : Row X T := .inr (.inl (true,(none,e)))
  let cost (e : X × X) : Mat (SOSIndex X T d) →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ (z,pos e) (z,pos e)
  apply encode L (fun v => v.PosSemidef) cost _ (SOS G d) _ (fun _ ha => (evaluation ha d).2) h
  · intro e y
    rw [hL]
    change lasserre G d y (z,pos e) (z,pos e) = _
    simp [lasserre,localizer,z,pos,affine,positive,blockDiagonal_apply]
  · intro y
    rw [hL]
    rfl

end DirectedSteiner.Lower.Flow

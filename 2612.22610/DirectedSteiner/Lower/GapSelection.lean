import DirectedSteiner.Rounding.Network
import DirectedSteiner.Lower.FlowLift
import DirectedSteiner.Lower.Menus

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding
open Matrix Models
variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

def pointGap (G : Layered X T) (P : Moments X T → Prop) (ρ : ℝ) (w : X × X → ℝ) :=
  ∀ y, P y → ∀ q : ℝ, (∀ A, G.Valid A → G.Spans A → q ≤ ∑ e ∈ A, w e) →
    q ≤ ρ * bill G y w

omit [Fintype X] [Fintype T] in
private theorem selection_slice {V : Type} [AddCommGroup V] [Module ℝ V]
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
private theorem select_encode {r V : Type} [Fintype r] [AddCommGroup V] [Module ℝ V]
    (ρ : ℝ) (L : Moments X T →ₗ[ℝ] V) (cone : V → Prop)
    (cost : X × X → V →ₗ[ℝ] ℝ)
    (D : Mat r →ₗ[ℝ] V) (embed : V → Mat r)
    (hd : ∀ v, D (embed v) = v)
    (hin : ∀ v, cone v → (embed v).PosSemidef)
    (hout : ∀ Z, Z.PosSemidef → cone (D Z))
    (cost_eq : ∀ e y, cost e (L y) = y {(none,e)})
    (P : Moments X T → Prop) (hp : ∀ y, P y ↔ y ∅ = 1 ∧ cone (L y))
    (he : ∀ a, feasible G a → P (Eval a)) :
    LocalCommon G (pointGap G P ρ) ρ (Fintype.card r) := by
  obtain ⟨E,ae,me,F,b,hF⟩ := selection_slice L
  let _ := ae
  let _ := me
  have ex (A : Arcs X) : ∃ a : Var X T → Bool, G.Tree A → G.Spans A →
      feasible G a ∧ ∀ e, a (none,e) = true ↔ e ∈ A := by
    by_cases ha : G.Tree A ∧ G.Spans A
    · obtain ⟨a,ha'⟩ := integral_point G A ha.1 ha.2
      exact ⟨a,fun _ _ => ha'⟩
    exact ⟨fun _ => false,fun ht hs => (ha ⟨ht,hs⟩).elim⟩
  choose a ha using ex
  let f (w : X × X → ℝ) : V →ₗ[ℝ] ℝ := ∑ e ∈ G.arcs, w e • cost e
  have hf (w y) : f w (L y) + 0 = bill G y w := by
    simp [f,LinearMap.sum_apply,cost_eq,bill]
  refine ⟨r,E,inferInstance,ae,me,le_rfl,fun i => i.elim0,fun _ => F.comp D,fun _ => b,
    fun _ A => embed (L (Eval (a A))),fun _ w => (f w).comp D,fun _ _ => 0,?_⟩
  intro w hw A hA _ _
  obtain ⟨hok,hbit⟩ := ha A hA.1 hA.2.1
  obtain ⟨hone,hcone⟩ := (hp _).mp (he _ hok)
  refine ⟨hin _ hcone,?_,?_,?_⟩
  · rw [LinearMap.comp_apply,hd]
    exact (hF _).mpr ⟨_,rfl,hone⟩
  · rw [LinearMap.comp_apply,hd,hf,bill]
    have sub : A ⊆ G.arcs := G.valid_iff.mp hA.1.1
    calc
      _ = ∑ e ∈ G.arcs, if e ∈ A then w e else 0 := by
        apply sum_congr rfl
        intro e _
        simp [Eval,point,hbit e]
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  · intro Z hZ hb q hq
    obtain ⟨y,hy,h1⟩ := (hF (D Z)).mp hb
    rw [LinearMap.comp_apply,← hy,hf]
    exact hw y ((hp y).mpr ⟨h1,by rw [hy]; exact hout _ hZ⟩) q hq

theorem hierarchy_selection (G : Layered X T) (d : ℕ) (ρ : ℝ) :
    LocalCommon G (pointGap G (SA G d) ρ) ρ (Fintype.card (SAIndex X T d)) ∧
    LocalCommon G (pointGap G (SOS G d) ρ) ρ (Fintype.card (SOSIndex X T d)) := by
  let z : Mono (Var X T) d := ⟨∅,by simp⟩
  let pos (e : X × X) : Row X T := .inr (.inl (true,(none,e)))
  constructor
  · obtain ⟨L,hL⟩ := sa_linear G d
    let cost (e : X × X) : (SAIndex X T d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (pos e,z,z)
    apply select_encode ρ L (fun v => 0 ≤ v) cost (diagLinearMap (SAIndex X T d) ℝ ℝ)
      Matrix.diagonal (fun _ => diag_diagonal _) (fun _ hv => PosSemidef.diagonal hv)
      (fun _ hZ _ => hZ.diag_nonneg) _ (SA G d) _ (fun _ ha => (evaluation ha d).1)
    · intro e y
      rw [hL]
      change sherali G d y (pos e,z,z) = _
      simp [sherali,z,pos,affine,literal,positive]
    · intro y
      rw [hL]
      rfl
  · obtain ⟨L,hL⟩ := sos_linear G d
    let cost (e : X × X) : Mat (SOSIndex X T d) →ₗ[ℝ] ℝ :=
      Matrix.entryLinearMap ℝ ℝ (z,pos e) (z,pos e)
    apply select_encode ρ L (fun v => v.PosSemidef) cost LinearMap.id id
      (fun _ => rfl) (fun _ hv => hv) (fun _ hZ => hZ) _ (SOS G d) _
      (fun _ ha => (evaluation ha d).2)
    · intro e y
      rw [hL]
      change lasserre G d y (z,pos e) (z,pos e) = _
      simp [lasserre,localizer,z,pos,affine,positive,blockDiagonal_apply]
    · intro y
      rw [hL]
      rfl

end DirectedSteiner.Lower.Flow

import DirectedSteiner.Lower.PathSpace

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower.Flow
open Rounding

variable {X T : Type} [Fintype X] [Fintype T] {G : Layered X T}

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 32768

private theorem equations_zero (G : Layered X T) :
    equations G 0 0 := by
  constructor
  · funext i
    rcases i with e|e|⟨p,_|v|v|v⟩ <;> simp [pack,pathCharge,unpack]
  · simp [unpack,supported,funext_iff]

private theorem equations_combine {z w : PathVec X G.height} {r s : ℝ}
    (hz : equations G z r) (hw : equations G w s) (c : ℝ) :
    equations G (c • z + w) (c * r + s) := by
  have cap (p : List X) : (unpack G (c • z + w)).cap p =
      c * (unpack G z).cap p + (unpack G w).cap p := by
    unfold unpack
    dsimp
    split <;> simp
  have mass (p : List X) (t : X) : (unpack G (c • z + w)).mass p t =
      c * (unpack G z).mass p t + (unpack G w).mass p t := by
    unfold unpack
    dsimp
    split <;> simp
  have charge (e : X × X) : pathCharge G (unpack G (c • z + w)) e =
      c * pathCharge G (unpack G z) e + pathCharge G (unpack G w) e := by
    simp only [pathCharge,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    split <;> simp [cap]
  obtain ⟨zp,zc,zt,zf,zl,zn,za⟩ := hz
  obtain ⟨wp,wc,wt,wf,wl,wn,wa⟩ := hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · funext i
    calc
      _ = c * (pack G (fun e => z (.inl e)) (unpack G z)) i +
          (pack G (fun e => w (.inl e)) (unpack G w)) i :=
        congrArg₂ (fun x y : ℝ => c * x + y) (congrFun zp i) (congrFun wp i)
      _ = _ := by
        rcases i with e|e|⟨p,_|v|v|v⟩ <;>
          simp only [pack,Pi.add_apply,Pi.smul_apply,smul_eq_mul,charge,cap,mass] <;>
          try split
        all_goals ring
  · rw [cap,zc,wc]
  · intro t ht
    rw [mass,zt t ht,wt t ht]
  · intro p hp
    funext t
    rw [mass,zf p hp,wf p hp]
    simp only [Finset.sum_apply,mass,mul_sum,sum_add_distrib]
  · intro p hp t
    rw [mass,zl p hp t,wl p hp t,cap]
    split <;> simp
  · intro p hp t ht
    rw [mass,zn p hp t ht,wn p hp t ht,mul_zero,add_zero]
  · intro i hi p hp he
    rw [cap,za i hi p hp he,wa i hi p hp he,mul_zero,add_zero]

theorem path_slice (G : Layered X T) :
    ∃ (E : Type) (a : AddCommGroup E) (m : Module ℝ E),
      letI : AddCommGroup E := a
      letI : Module ℝ E := m
      ∃ (L : PathVec X G.height →ₗ[ℝ] E) (b : E), ∀ z, L z = b ↔ equations G z 1 := by
  let U : Submodule ℝ (PathVec X G.height × ℝ) :=
    { carrier := {p | equations G p.1 p.2}
      zero_mem' := equations_zero G
      add_mem' := by
        intro p q hp hq
        change equations G (p.1 + q.1) (p.2 + q.2)
        simpa only [one_smul,one_mul] using equations_combine (G:=G) hp hq 1
      smul_mem' := by
        intro c p hp
        change equations G (c • p.1) (c * p.2)
        simpa only [add_zero] using equations_combine (G:=G) hp (equations_zero G) c }
  let L := U.mkQ.comp (LinearMap.inl ℝ (PathVec X G.height) ℝ)
  refine ⟨(PathVec X G.height × ℝ) ⧸ U, inferInstance, inferInstance,
    L, -U.mkQ (0,1), fun z => ?_⟩
  have join : (z,(1:ℝ)) = (z,0) + (0,1) := by simp
  change U.mkQ (z,0) = -U.mkQ (0,1) ↔ _
  rw [← add_eq_zero_iff_eq_neg,← map_add,← join,← LinearMap.mem_ker,Submodule.ker_mkQ]
  rfl

end DirectedSteiner.Lower.Flow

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

private theorem prefix_iff {w : List X} {d : ℕ} :
    w ∈ (range (d+1)).biUnion (words X) ↔ w.length ≤ d := by
  constructor
  · intro hw
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hw
    rw [in_words.mp h]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  · intro hw
    exact mem_biUnion.mpr ⟨w.length,mem_range.mpr (Nat.lt_succ_of_le hw),in_words.mpr rfl⟩

omit [Fintype T] in
private theorem cap_on_prefix {x : X × X → ℝ} {a : Allocation X}
    {w : List X} (hw : w.length ≤ G.height) :
    (unpack G (pack G x a)).cap w = a.cap w := by
  simp only [unpack,dite_eq_left (prefix_iff.mpr hw),pack]

omit [Fintype T] in
private theorem mass_on_prefix {x : X × X → ℝ} {a : Allocation X}
    {w : List X} (hw : w.length ≤ G.height) :
    (unpack G (pack G x a)).mass w = a.mass w := by
  funext v
  simp only [unpack,dite_eq_left (prefix_iff.mpr hw),pack]

omit [Fintype T] in
private theorem charge_on_prefix (G : Layered X T) (x : X × X → ℝ) (a : Allocation X)
    (e : X × X) : pathCharge G (unpack G (pack G x a)) e = pathCharge G a e := by
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro w hw
  rw [cap_on_prefix ((in_words.mp hw).trans_le (mem_range.mp hi))]

omit [Fintype T] in
private theorem repack (G : Layered X T) (x : X × X → ℝ) (a : Allocation X) :
    pack G x a = pack G x (unpack G (pack G x a)) := by
  funext i
  rcases i with e|e|⟨p,_|v|v|v⟩
  · rfl
  · simp only [pack,charge_on_prefix]
  · simp only [pack,cap_on_prefix (prefix_iff.mp p.property)]
  · simp only [pack,mass_on_prefix (prefix_iff.mp p.property)]
  · simp only [pack,cap_on_prefix (prefix_iff.mp p.property),mass_on_prefix (prefix_iff.mp p.property)]
  · simp only [pack,cap_on_prefix (prefix_iff.mp p.property)]
    split
    · rename_i hp
      rw [cap_on_prefix (by rw [List.length_cons]; exact hp)]
    · rfl

theorem path_encode {a : Allocation X} (ha : a.Rules (net G) G.height)
    (hw : supported G a) (x : X × X → ℝ) (hx : 0 ≤ x)
    (he : ∀ e ∈ G.arcs, pathCharge G a e ≤ x e) :
    0 ≤ pack G x a ∧ equations G (pack G x a) 1 := by
  have hnil : ([] : List X).length ≤ G.height := Nat.zero_le _
  refine ⟨?_,repack G x a,?_,?_,?_,?_,?_,?_⟩
  · intro i
    change 0 ≤ pack G x a i
    rcases i with e|e|⟨p,_|v|v|v⟩
    · exact hx e
    · rw [pack]
      split
      · rename_i h
        exact sub_nonneg.mpr (he e h)
      · exact le_rfl
    · exact (ha.bounds p.val (prefix_iff.mp p.property)).1
    · exact ((ha.bounds p.val (prefix_iff.mp p.property)).2 v).1
    · exact sub_nonneg.mpr ((ha.bounds p.val (prefix_iff.mp p.property)).2 v).2
    · rw [pack]
      split
      · rename_i hp
        exact sub_nonneg.mpr (ha.child _ hp v)
      · exact le_rfl
  · rw [cap_on_prefix hnil]
    exact ha.top
  · intro t ht
    rw [mass_on_prefix hnil]
    exact ha.unit t ht
  · intro p hp
    rw [mass_on_prefix hp.le,ha.add p hp]
    apply sum_congr rfl
    intro v _
    exact (mass_on_prefix (by rw [List.length_cons]; exact hp)).symm
  · intro p hp t
    rw [mass_on_prefix hp.le,cap_on_prefix hp.le]
    exact ha.leaf p hp t
  · intro p hp t ht
    rw [mass_on_prefix hp]
    exact ha.labels p hp t ht
  · intro i hi w hw' hn
    rw [cap_on_prefix ((in_words.mp hw').trans_le hi)]
    exact hw i hi w hw' hn

theorem path_decode {z : PathVec X G.height} (hz : 0 ≤ z) (he : equations G z 1) :
    (unpack G z).Rules (net G) G.height ∧ supported G (unpack G z) ∧
      ∀ e ∈ G.arcs, pathCharge G (unpack G z) e ≤ z (.inl e) := by
  obtain ⟨hpack,ht,hu,hadd,hend,hzero,hw⟩ := he
  have hp (i : PathIndex X G.height) :
      0 ≤ pack G (fun e => z (.inl e)) (unpack G z) i := by
    rw [← hpack]
    exact hz i
  refine ⟨⟨ht,hu,?_,?_,hadd,hend,hzero⟩,hw,?_⟩
  · intro w hw'
    let p : Prefixes X G.height := ⟨w,prefix_iff.mpr hw'⟩
    refine ⟨hp (.inr (.inr (p,.inl ()))),fun v => ⟨hp (.inr (.inr (p,.inr (.inl v)))),?_⟩⟩
    exact sub_nonneg.mp (hp (.inr (.inr (p,.inr (.inr (.inl v))))))
  · intro w hw' v
    let p : Prefixes X G.height := ⟨w,prefix_iff.mpr hw'.le⟩
    have h := hp (.inr (.inr (p,.inr (.inr (.inr v)))))
    rw [pack,ite_eq_left hw'] at h
    exact sub_nonneg.mp h
  · intro e h
    have hslack := hp (.inr (.inl e))
    rw [pack,ite_eq_left h] at hslack
    exact sub_nonneg.mp hslack

end DirectedSteiner.Lower.Flow

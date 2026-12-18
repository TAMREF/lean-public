import DirectedSteiner.Lower.Targets

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Lower

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 32768

private theorem prefix_prune {X T : Type} (G : Layered X T) {A : Finset (X × X)}
    (ho : G.Valid A) (hs : G.Spans A) :
    ∃ B ⊆ A, G.Tree B ∧ G.Spans B ∧ (∀ D ⊆ B, G.Spans D → D = B) := by
  have hne : (A.powerset.filter G.Spans).Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image _ Finset.card hne
  obtain ⟨hsub,hspan⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hsub
  have ht : ∀ D ⊆ B, G.Spans D → D = B := by
    intro D hD hDs
    exact eq_of_subset_of_card_le hD
      (hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hD.trans hb),hDs⟩))
  obtain ⟨D,hD,htr,hreach⟩ := G.prune (ho.subset hb)
  exact ⟨B,hb,ht D hD (fun t => (hreach _).mpr (hspan t)) ▸ htr,hspan,ht⟩

private theorem prefix_step {X T : Type} [Fintype X] (G : Layered X T) (hg : G.Spans G.arcs) :
    ∃ H : Layered (Option X) T, H.height = G.height + 1 ∧ H.Spans H.arcs ∧
      ∀ (M : ℕ) (ρ : ℝ) (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        BoundedFormulation H M ρ r E → BoundedFormulation G M ρ r E := by
  let H : Layered (Option X) T :=
    { root := none
      term := ⟨fun t => some (G.term t),fun _ _ h => G.term.injective (Option.some.inj h)⟩
      height := G.height + 1
      rank := fun v => v.elim 0 (fun x => G.rank x + 1)
      link := fun u v => match u,v with
        | none,some y => y = G.root
        | some x,some y => G.link x y
        | _,_ => False
      price := fun i => if i = 0 then 0 else G.price (i-1)
      start := rfl
      finish := fun t => congrArg (· + 1) (G.finish t)
      last := by
        rintro (_|x)
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ (G.last x)
      up := by
        rintro (_|x) (_|y) h
        · contradiction
        · change y = G.root at h
          exact congrArg (· + 1) ((congrArg G.rank h).trans G.start)
        · contradiction
        · exact congrArg (· + 1) (G.up h) }
  let e : X × X ↪ Option X × Option X :=
    ⟨fun z => (some z.1,some z.2),
      fun _ _ h => Prod.ext (Option.some.inj (congrArg Prod.fst h))
        (Option.some.inj (congrArg Prod.snd h))⟩
  let embed (A : Finset (X × X)) : Finset (Option X × Option X) :=
    insert (none,some G.root) (A.map e)
  let project (B : Finset (Option X × Option X)) :=
    univ.filter (fun z => e z ∈ B)
  have embed_valid {A} (ho : G.Valid A) : H.Valid (embed A) := by
    intro u v h
    rcases mem_insert.mp h with ht|ht
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
      rfl
    · obtain ⟨⟨x,y⟩,hx,hxy⟩ := mem_map.mp ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy.symm
      exact ho hx
  have embed_spans {A} (hs : G.Spans A) : H.Spans (embed A) := by
    have reaches {x} (h : Reach G.root A x) : Reach H.root (embed A) (some x) := by
      induction h with
      | root => exact .step .root (mem_insert_self ..)
      | step _ hy ih => exact .step ih (mem_insert_of_mem (mem_map.mpr ⟨_,hy,rfl⟩))
    exact fun t => reaches (hs t)
  have project_valid {B} (ho : H.Valid B) : G.Valid (project B) :=
    fun _ _ h => ho (mem_filter.mp h).2
  have project_spans {B} (ho : H.Valid B) (hs : H.Spans B) : G.Spans (project B) := by
    have reaches {v} (h : Reach H.root B v) :
        ∀ x, v = some x → Reach G.root (project B) x := by
      induction h with
      | root => intro x he; contradiction
      | @step u v _ hv ih =>
        rintro x rfl
        cases u with
        | none =>
          have he : x = G.root := ho hv
          rw [he]
          exact .root
        | some y => exact .step (ih y rfl) (mem_filter.mpr ⟨mem_univ _,hv⟩)
    exact fun t => reaches (hs t) _ rfl
  have minimal (A : Finset (X × X)) :
      ∃ B, G.Tree A → G.Spans A → (∀ D ⊆ A, G.Spans D → D = A) →
        H.Tree B ∧ H.Spans B ∧ (∀ D ⊆ B, H.Spans D → D = B) ∧ project B = A := by
    by_cases hh : G.Tree A ∧ G.Spans A
    · obtain ⟨B,hsub,ht,hs,hmin⟩ :=
        prefix_prune H (embed_valid hh.1.1) (embed_spans hh.2)
      refine ⟨B,fun _ _ hm => ⟨ht,hs,hmin,hm _ ?_ (project_spans ht.1 hs)⟩⟩
      intro z hz
      rcases mem_insert.mp (hsub (mem_filter.mp hz).2) with he|he
      · have hbad : some z.1 = none := congrArg Prod.fst he
        contradiction
      · exact (mem_map' e).mp he
    · exact ⟨∅,fun ht hs => (hh ⟨ht,hs⟩).elim⟩
  refine ⟨H,rfl,?_,?_⟩
  · have h := embed_valid (G.valid_iff.mpr (Subset.refl _))
    exact fun t => (embed_spans hg t).mono (H.valid_iff.mp h)
  intro M ρ r E _ _ _ h
  obtain ⟨L,b,Y,hY⟩ := h
  choose F hf using minimal
  refine ⟨L,b,fun A => Y (F A),?_⟩
  intro w hw
  let w' (z : Option X × Option X) : ℝ := match z with
    | (some x,some y) => w (x,y)
    | _ => 0
  have hw' : ∀ z, ∃ i : ℕ, i ≤ M ∧ w' z = i := by
    rintro ⟨(_|x),(_|y)⟩
    · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
    · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
    · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
    · exact hw (x,y)
  have bill (B : Finset (Option X × Option X)) :
      ∑ z ∈ B, w' z = ∑ z ∈ project B, w z := by
    have hsub : (project B).map e ⊆ B := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact (mem_filter.mp hx).2
    rw [← sum_subset hsub (f:=w') (by
      rintro ⟨(_|x),(_|y)⟩ hz hne
      · rfl
      · rfl
      · rfl
      · exact False.elim (hne (mem_map.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩))),
      sum_map]
    rfl
  obtain ⟨f,u,hA,hZ⟩ := hY w' hw'
  refine ⟨f,u,?_,?_⟩
  · intro A ht hs hm
    obtain ⟨ht',hs',hm',he⟩ := hf A ht hs hm
    simpa only [bill,he] using hA (F A) ht' hs' hm'
  · intro Z hp hb q hq
    apply hZ Z hp hb q
    intro B ho hs
    rw [bill]
    exact hq _ (project_valid ho) (project_spans ho hs)

theorem free_prefix {X T : Type} [Fintype X] [Fintype T] (G : Layered X T)
    (hg : G.Spans G.arcs) (h : ℕ) :
    ∃ (Y : Type) (fy : Fintype Y) (H : Layered Y T),
      letI : Fintype Y := fy
      Fintype.card Y = Fintype.card X + h ∧ H.height = G.height + h ∧ H.Spans H.arcs ∧
      ∀ (M : ℕ) (ρ : ℝ) (r E : Type) [Fintype r] [AddCommGroup E] [Module ℝ E],
        BoundedFormulation H M ρ r E → BoundedFormulation G M ρ r E := by
  induction h with
  | zero => exact ⟨X,inferInstance,G,rfl,rfl,hg,fun _ _ _ _ _ _ _ h => h⟩
  | succ h ih =>
    obtain ⟨Y,fy,H,hc,hh,hs,hpull⟩ := ih
    let _ := fy
    obtain ⟨K,hk,hsp,hback⟩ := prefix_step H hs
    refine ⟨Option Y,inferInstance,K,?_,?_,hsp,?_⟩
    · rw [Fintype.card_option,hc,Nat.add_assoc]
    · rw [hk,hh,Nat.add_assoc]
    · intro M ρ r E _ _ _ H
      exact hpull M ρ r E (hback M ρ r E H)

end DirectedSteiner.Lower

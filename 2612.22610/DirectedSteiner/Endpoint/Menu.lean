import DirectedSteiner.Endpoint.Joint

/-! All alternative splits in a group are specified before the independent subproblems are joined. Repeated subproblems occupy distinct addresses. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type}

namespace System

def listChoice : List (System V) → System V
  | [] => dead
  | a::l => choice a (listChoice l)

def menu (F : Finset (System V)) := listChoice F.toList

theorem menu_serves {F : Finset (System V)} {G : Net V} {v : V} {Y : Finset V} {r : ℝ}
    (h : ∀ a ∈ F, a.Serves G v Y r) : (menu F).Serves G v Y r := by
  have hi : ∀ L : List (System V), (∀ a ∈ L, a.Serves G v Y r) →
      (listChoice L).Serves G v Y r := by
    intro L hl
    induction L with
    | nil => exact serves_dead
    | cons a l ih =>
      exact (hl a List.mem_cons_self).choice (ih (fun b hb => hl b (List.mem_cons_of_mem a hb)))
  exact hi F.toList (fun a ha => h a (mem_toList.mp ha))

end System

variable [Fintype V]

abbrev Sub (V : Type) := V → Finset V → System V

def edges (v : V) (Y : Finset V) : Finset (System V) :=
  (univ.filter (fun w => Y ⊆ {v,w})).image (System.edge v)

theorem in_edges {E : System V} {v : V} {Y : Finset V} :
    E ∈ edges v Y ↔ ∃ w, Y ⊆ {v,w} ∧ System.edge v w = E := by
  simp [edges]

def options (sub : Sub V) : ℕ → V → Finset V → Finset (System V)
  | 0, v, Y => {sub v Y}
  | s+1, v, Y => edges v Y ∪
      univ.biUnion (fun z : V => Y.powerset.biUnion (fun W =>
        (options sub s v (insert z W) ×ˢ options sub s z (Y \ W)).image
          (fun t => System.joint t.1 t.2)))

theorem option_cases {E : System V} {v : V} {Y : Finset V} {sub : Sub V} {s : ℕ} :
    E ∈ options sub (s+1) v Y ↔ E ∈ edges v Y ∨
      ∃ (z : V) (W : Finset V), W ∈ Y.powerset ∧
        ∃ a ∈ options sub s v (insert z W), ∃ b ∈ options sub s z (Y \ W),
          System.joint a b = E := by
  simp only [options,mem_union,mem_biUnion,mem_univ,true_and,mem_image,
    Prod.exists,mem_product,and_assoc]
  apply or_congr_right
  constructor
  · rintro ⟨z,W,hW,a,b,ha,hb,he⟩; exact ⟨z,W,hW,a,ha,b,hb,he⟩
  · rintro ⟨z,W,hW,a,ha,b,hb,he⟩; exact ⟨z,W,hW,a,b,ha,hb,he⟩

def grammar (s : ℕ) : ℕ → Sub V
  | 0, v, Y => System.menu (edges v Y)
  | m+1, v, Y => System.menu (options (grammar s m) s v Y)

theorem options_correct {G : Net V} {sub : Sub V} {r : ℝ} (hr : 1 ≤ r)
    (hc : ∀ v Y, (sub v Y).Serves G v Y r) (s : ℕ) (v : V) (Y : Finset V)
    {E : System V} (he : E ∈ options sub s v Y) : E.Block G v Y r := by
  induction s generalizing v Y E with
  | zero =>
    rw [options,mem_singleton] at he
    exact he ▸ (hc v Y).block
  | succ s ih =>
    rcases option_cases.mp he with he|⟨z,W,_,a,ha,b,hb,rfl⟩
    · obtain ⟨w,hw,rfl⟩ := in_edges.mp he
      exact (System.serves_edge hw hr).block
    · exact (ih _ _ ha).joint (ih _ _ hb)

theorem correct (G : Net V) (s m : ℕ) (v : V) (Y : Finset V) :
    (grammar s m v Y).Serves G v Y ((m:ℝ)+1) := by
  induction m generalizing v Y with
  | zero =>
    rw [grammar]
    apply System.menu_serves
    intro a ha
    obtain ⟨w,hw,rfl⟩ := in_edges.mp ha
    exact System.serves_edge hw (by norm_num)
  | succ m ih =>
    rw [grammar,Nat.cast_succ]
    exact System.menu_serves (fun _ ha => (options_correct (by simp) ih s v Y ha).finish)

end DirectedSteiner.Rounding.Endpoint

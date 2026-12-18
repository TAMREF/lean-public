import DirectedSteiner.Endpoint.Menu
import DirectedSteiner.Endpoint.Model

/-! Balanced decomposition embeds each compressed input in the fixed system. Only the witness changes when the input tree changes. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

variable {V : Type} {G : Net V} {t : Piece V} {v : V} {Y : Finset V}

theorem System.menu_models {F : Finset (System V)} {a : System V}
    (ha : a ∈ F) (h : a.Models G t) : (menu F).Models G t := by
  have hi : ∀ L : List (System V), a ∈ L → (listChoice L).Models G t := by
    intro L hl
    induction L with
    | nil => simp at hl
    | cons b l ih =>
      rcases List.mem_cons.mp hl with rfl|hl
      · exact h.left _
      · exact (ih hl).right _
  exact hi F.toList (mem_toList.mpr ha)

variable [Fintype V]

theorem edge_witness (hc : t.Clean G) (ht : t.fits v) (hy : Y ⊆ insert v t.points)
    (hs : t.size ≤ 1) : ∃ a ∈ edges v Y, a.Models G t := by
  obtain ⟨e,z,rfl⟩ := Piece.single (t:=t) (by simpa [Piece.small] using hs)
  rw [Piece.fits] at ht
  subst v
  exact ⟨_,in_edges.mpr ⟨_,hy,rfl⟩,System.models_edge hc⟩

def Covers (G : Net V) (sub : Sub V) (d : ℕ) :=
  ∀ (t : Piece V) (v : V) (Y : Finset V), t.Clean G → t.fits v →
    Y ⊆ insert v t.points → t.small d → (sub v Y).Models G t

theorem options_witness {sub : Sub V} {d : ℕ} (h : Covers G sub d)
    (s : ℕ) (hc : t.Clean G) (ht : t.fits v) (hy : Y ⊆ insert v t.points)
    (hs : t.small (d+s)) : ∃ a ∈ options sub s v Y, a.Models G t := by
  induction s generalizing v Y t with
  | zero => exact ⟨_,mem_singleton_self _,h t v Y hc ht hy hs⟩
  | succ s ih =>
    by_cases h1 : t.size ≤ 1
    · obtain ⟨a,ha,he⟩ := edge_witness hc ht hy h1
      exact ⟨_,option_cases.mpr (.inl ha),he⟩
    obtain ⟨x,y,z,sp,hx,hy'⟩ := Piece.balanced ht (by omega)
    obtain ⟨hcx,hcy⟩ := sp.clean hc
    obtain ⟨W,hW,h₁,h₂⟩ := sp.requirements hy
    obtain ⟨a,ha,hma⟩ := ih hcx sp.left h₁ (Piece.shrinks hs hx)
    obtain ⟨b,hb,hmb⟩ := ih hcy sp.right h₂ (Piece.shrinks hs hy')
    exact ⟨_,option_cases.mpr (.inr ⟨z,W,hW,a,ha,b,hb,rfl⟩),hma.join hmb sp hc⟩

theorem covers (G : Net V) (s m : ℕ) : Covers G (grammar s m) (s*m) := by
  induction m with
  | zero =>
    intro t v Y hc ht hy hs
    have h1 : t.size ≤ 1 := by simpa [Piece.small] using hs
    obtain ⟨a,ha,he⟩ := edge_witness hc ht hy h1
    rw [grammar]
    exact System.menu_models ha he
  | succ m ih =>
    intro t v Y hc ht hy hs
    rw [Nat.mul_succ] at hs
    obtain ⟨a,ha,he⟩ := options_witness ih s hc ht hy hs
    rw [grammar]
    exact System.menu_models ha he

end DirectedSteiner.Rounding.Endpoint

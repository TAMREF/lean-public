import DirectedSteiner.Endpoint.Draw

/-! Variance adds throughout an entire block of joint decisions. A choice mixes second moments without consuming another unit of depth. -/

noncomputable section
open Finset
open scoped Classical
namespace DirectedSteiner.Rounding.Endpoint

namespace System
open Gamble
variable {V : Type}

def LinksTo (E : System V) (G : Net V) (v : V) (Y : Finset V) :=
  ∀ c p, E.Valid G p → 0 < (p []).cap → (E.draw G c p).Links G c v Y

structure Serves (E : System V) (G : Net V) (v : V) (Y : Finset V) (r : ℝ) : Prop where
  links : E.LinksTo G v Y
  score : ∀ c p, E.Valid G p → (E.draw G c p).Score r (p []).cap (p []).mass

structure Block (E : System V) (G : Net V) (v : V) (Y : Finset V) (r : ℝ) : Prop where
  links : E.LinksTo G v Y
  variance : ∀ c p, E.Valid G p → (E.draw G c p).Variance r (p []).cap (p []).mass

variable {E a b : System V} {G : Net V} {v w : V} {Y W : Finset V} {r : ℝ}

theorem Serves.block (h : E.Serves G v Y r) : E.Block G v Y r :=
  ⟨h.links,fun c p hp => (h.score c p hp).accumulate (bounds hp).lo⟩

theorem Block.finish (h : E.Block G v Y r) : E.Serves G v Y (r+1) :=
  ⟨h.links,fun c p hp => (h.variance c p hp).result (bounds hp).lo (bounds hp).mass⟩

theorem serves_dead : (dead : System V).Serves G v Y r := by
  constructor
  · intro c p hp hu
    rw [Valid] at hp
    rw [hp] at hu
    exact (lt_irrefl _ hu).elim
  · intro c p hp
    rw [Valid] at hp
    rw [hp]
    exact zero_score

theorem serves_edge (hy : Y ⊆ {v,w}) (hr : 1 ≤ r) : (edge v w).Serves G v Y r := by
  constructor
  · intro c p hp hu z hz
    rw [draw] at hz
    cases hz
    exact ticket_good (hp.2.2.reachable hu) _ hy
  · intro c p hp
    obtain ⟨hb,hm,_⟩ := hp
    have h : ((edge v w).draw G c p).Score 1 (p []).cap (p []).mass := by
      apply leaf_score
      · intro t
        simp only [ticket]
        split
        · exact conserve (hb.mass t).1 (hb.mass t).2
        · rename_i hn; rw [mul_zero,hm t hn]
      · intro t
        refine ⟨(hb.mass t).1,?_⟩
        simp only [ticket]
        split
        · exact rate_one ..
        · exact zero_le_one
    exact ⟨h.first,fun t => (h.second t).trans (mul_le_mul_of_nonneg_right hr (hb.mass t).1)⟩

theorem Serves.choice (ha : a.Serves G v Y r) (hb : b.Serves G v Y r) :
    (System.choice a b).Serves G v Y r := by
  constructor
  · intro c p hp hu
    obtain ⟨hl,hh,he⟩ := capacity hp
    exact Links.select hl hh hu (ha.links c _ hp.1)
      (fun hg => hb.links c _ hp.2.1 (he ▸ hg))
  · intro c p hp
    obtain ⟨hl,hh,he⟩ := capacity hp
    obtain ⟨hx,hy,_,hz⟩ := hp
    have hm : (p []).mass = (left p []).mass + (right p []).mass := congrArg Row.mass hz
    rw [hm,draw]
    exact (ha.score c _ hx).mix (by rw [he]; exact hb.score c _ hy) hl hh

theorem Block.joint (ha : a.Block G v (insert w W) r) (hb : b.Block G w (Y \ W) r) :
    (System.joint a b).Block G v Y r := by
  constructor
  · intro c p hp hu
    obtain ⟨hx,hy,_,hl,hr,_⟩ := hp
    have h := (ha.links c _ hx (hl.trans_gt hu)).append (hb.links c _ hy (hr.trans_gt hu))
    intro z hz
    apply (h z hz).weaken
    intro t ht
    by_cases he : t ∈ W
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,he⟩)
  · intro c p hp
    obtain ⟨hx,hy,_,hl,hr,he⟩ := hp
    have h₁ := ha.variance c _ hx
    have h₂ := hb.variance c _ hy
    rw [hl] at h₁
    rw [hr] at h₂
    have hm : (p []).mass = (left p []).mass + (right p []).mass := congrArg Row.mass he
    rw [hm]
    exact h₁.join h₂

end System
end DirectedSteiner.Rounding.Endpoint

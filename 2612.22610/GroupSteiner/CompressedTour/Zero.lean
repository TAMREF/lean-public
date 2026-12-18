import GroupSteiner.CompressedTour.Floyd

/-! Contract the zero-price components inside the component of the root.
Membership in both kinds of component is decided by the computed table. -/

noncomputable section
open Finset
open scoped Classical
namespace GroupSteiner.Network
variable {V E G : Type} [Fintype V] [Fintype E] (N : Network V E G)
    {u v w : V}

def free : Finset E := univ.filter (fun e => N.price e = 0)

omit [Fintype V] in
theorem free_bill : N.bill N.free = 0 :=
  sum_eq_zero fun _ he => (mem_filter.mp he).2

omit [Fintype V] in
theorem free_restrict {S : Finset E} {c : ℕ} (h : N.Hike S u v c) (hc : c = 0) :
    N.Hike N.free u v c := by
  induction h with
  | idle => exact .idle _
  | edge _ hj => exact .edge (mem_filter.mpr ⟨mem_univ _,hc⟩) hj
  | join _ _ p q => exact (p (by omega)).join (q (by omega))

def component := univ.filter fun v => (N.matrix N.root v).Nonempty
def cluster (u : V) := univ.filter fun v => (N.matrix u v).Nonempty ∧ (N.entry u v).1 = 0

theorem mem_component : v ∈ N.component ↔ N.Reach univ N.root v := by
  simp [component,N.matrix_iff]

theorem mem_cluster : v ∈ N.cluster u ↔ N.Hike univ u v 0 := by
  simp only [cluster,mem_filter,mem_univ,true_and,N.matrix_iff]
  constructor
  · rintro ⟨hr,he⟩
    exact he ▸ N.entry_path hr
  · exact fun h => ⟨⟨0,h⟩,Nat.eq_zero_of_le_zero (N.entry_le h)⟩

theorem cluster_eq (h : N.Hike univ u v 0) : N.cluster u = N.cluster v := by
  ext z
  rw [N.mem_cluster,N.mem_cluster]
  exact ⟨fun hz => h.symm.join hz,fun hz => h.join hz⟩

def pick (s : Finset V) : V := if h : s.Nonempty then h.choose else N.root
def rep (u : V) := N.pick (N.cluster u)

theorem to_rep (u : V) : N.Hike univ u (N.rep u) 0 := by
  have hn : (N.cluster u).Nonempty := ⟨u,N.mem_cluster.mpr (.idle _)⟩
  apply N.mem_cluster.mp
  rw [rep,pick,dite_eq_left hn]
  exact hn.choose_spec

theorem rep_eq (h : N.Hike univ u v 0) : N.rep u = N.rep v :=
  congrArg N.pick (N.cluster_eq h)

theorem rep_idem (u : V) : N.rep (N.rep u) = N.rep u := N.rep_eq (N.to_rep u).symm

def core := N.component.filter fun u => N.rep u = u
abbrev Vertex := ↥N.core

theorem core_size : Fintype.card N.Vertex ≤ Fintype.card V := by
  unfold Vertex
  rw [Fintype.card_coe]
  exact card_le_univ _

theorem at_core (h : N.Reach univ N.root v) : N.rep v ∈ N.core :=
  mem_filter.mpr ⟨N.mem_component.mpr (h.trans ⟨_,N.to_rep v⟩),N.rep_idem _⟩

def origin : N.Vertex := ⟨N.rep N.root,N.at_core (Reach.refl ..)⟩

def project (u : V) : N.Vertex :=
  if h : u ∈ N.component then ⟨N.rep u,N.at_core (N.mem_component.mp h)⟩ else N.origin

theorem project_value (h : N.Reach univ N.root v) : (N.project v).val = N.rep v := by
  rw [project,dite_eq_left (N.mem_component.mpr h)]

theorem project_root : N.project N.root = N.origin :=
  Subtype.ext (N.project_value (Reach.refl ..))

theorem origin_path : N.Hike N.free N.root N.origin.val 0 := N.free_restrict (N.to_rep _) rfl

theorem project_path (h : N.Reach univ N.root v) : N.Hike univ v (N.project v).val 0 := by
  rw [N.project_value h]
  exact N.to_rep _

theorem connected (p : N.Vertex) : N.Reach univ N.root p.val :=
  N.mem_component.mp (mem_filter.mp p.property).1

theorem fixed (p : N.Vertex) : N.rep p.val = p.val := (mem_filter.mp p.property).2

theorem pair (p q : N.Vertex) : N.Reach univ p.val q.val :=
  (N.connected p).symm.trans (N.connected q)

end GroupSteiner.Network

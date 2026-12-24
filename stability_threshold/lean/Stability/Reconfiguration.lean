import Stability.Main

/-!
Interface with the usual graph formulation. The counted walks used in
the proof are equivalent to ordinary walks in the reconfiguration graph.
-/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b : V → C} {m : V → ℕ} {i : ℕ}

abbrev Coloring (G : Graph V) (L : Lists V C) := {a : V → C // Good G L a}

def reconfiguration (G : Graph V) (L : Lists V C) : Graph (Coloring G L) where
  adj a b := ∃ v, Step a.val b.val v
  symm := by rintro a b ⟨v,h⟩; exact ⟨v,h.symm⟩
  loop a := by rintro ⟨v,h,_⟩; exact h rfl

/-- An ordinary walk with exactly the specified number of edges. -/
inductive Route {W : Type} (H : Graph W) : W → W → ℕ → Prop
  | nil (x) : Route H x x 0
  | cons {x y z n} : H.adj x y → Route H y z n → Route H x z (n+1)

theorem to_route (p : Walk G L a b m) :
    Route (reconfiguration G L) ⟨a,p.start⟩ ⟨b,p.finish⟩ (∑ x, m x) := by
  induction p with
  | nil => rw [sum_const_zero]; exact .nil _
  | cons _ s _ ih => rw [sum_tick]; exact .cons ⟨_,s⟩ ih

theorem of_route {x y : Coloring G L} (p : Route (reconfiguration G L) x y i) :
    ∃ m, Walk G L x.val y.val m ∧ ∑ v, m v = i := by
  induction p with
  | nil x => exact ⟨_,.nil x.property,by simp⟩
  | @cons x y z n e _ ih =>
    obtain ⟨v,h⟩ := e
    obtain ⟨m,w,l⟩ := ih
    exact ⟨_,.cons x.property h w,by rw [sum_tick,l]⟩

theorem within_iff {x y : Coloring G L} :
    Within G L x.val y.val i ↔ ∃ l ≤ i, Route (reconfiguration G L) x y l := by
  constructor
  · rintro ⟨m,p,h⟩
    exact ⟨_,h,to_route p⟩
  rintro ⟨l,h,p⟩
  obtain ⟨m,q,e⟩ := of_route p
  exact ⟨m,q,e.le.trans h⟩

def distance {W : Type} (H : Graph W) (x y : W) : WithTop ℕ :=
  if h : ∃ n, Route H x y n then ↑(Nat.find h) else ⊤

theorem distance_le {W : Type} {H : Graph W} {x y : W} :
    distance H x y ≤ ↑i ↔ ∃ l ≤ i, Route H x y l := by
  unfold distance
  split
  next h =>
    refine (WithTop.coe_le_coe (a := Nat.find h) (b := i)).trans ?_
    exact ⟨fun le => ⟨_,le,Nat.find_spec h⟩,fun ⟨_,h',p⟩ => (Nat.find_min' h p).trans h'⟩
  next h =>
    exact iff_of_false (WithTop.coe_lt_top _).not_ge (fun ⟨l,_,p⟩ => h ⟨l,p⟩)

theorem diameter_iff {k : ℕ} :
    diameter G k ≤ ↑i ↔ ∀ x y, distance (reconfiguration G (palette V k)) x y ≤ ↑i := by
  simp only [diameter_le,distance_le,← within_iff]
  exact ⟨fun h x y => h _ _ x.property y.property,
    fun h a b ha hb => h ⟨a,ha⟩ ⟨b,hb⟩⟩

theorem list_distance (size : Large G L) (x y : Coloring G L) :
    distance (reconfiguration G L) x y ≤ ↑(Fintype.card V + mu G) :=
  distance_le.mpr (within_iff.mp (lemma4 size x.property y.property))

end Stability

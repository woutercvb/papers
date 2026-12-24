import Stability.Walk
import Stability.Cycles

/-! Claim 1 for an arbitrary even cycle, indexed by alternating rows. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b : V → C} {m : V → ℕ} {n : ℕ}

def SwapEdge (G : Graph V) (a b : V → C) (x y : V) :=
  G.adj x y ∧ a x = b y ∧ a y = b x

/-- Extending the matching of the complement by one row-to-row matching. -/
theorem row_tight (p : Walk G L a b m)
    (short : 2 * ∑ v, m v ≤ 3 * Fintype.card V)
    (l r : Fin n → V) (il : Injective l) (ir : Injective r) (dis : ∀ i j, l i ≠ r j)
    (edges : ∀ i, SwapEdge G a b (l i) (r i))
    (rest : Matching G univ) (sw : Swaps rest a b)
    (off : ∀ v, rest.f v = v ↔ (∃ i, l i = v) ∨ ∃ j, r j = v) :
    ∀ i, m (l i) + m (r i) = 3 := by
  obtain ⟨f,left,right,keep⟩ := Matching.pair_rows l r il ir dis rest.f
  have outside (v) (h : rest.f v ≠ v) : f v = rest.f v := by
    obtain ⟨hl,hr⟩ := not_or.mp (mt (off v).mpr h)
    exact keep v hl hr
  have prop (v) : f (f v) = v ∧ G.adj v (f v) ∧ a (f v) = b v := by
    by_cases h : rest.f v = v
    · rcases (off v).mp h with ⟨i,rfl⟩|⟨i,rfl⟩
      · rw [left,right]
        exact ⟨rfl,(edges i).1,(edges i).2.2⟩
      rw [right,left]
      exact ⟨rfl,G.symm (edges i).1,(edges i).2.1⟩
    rw [outside _ h,outside _ (rest.moved h)]
    exact ⟨rest.inv v,rest.edge _ h,sw v h⟩
  let M : Matching G univ :=
    ⟨f,fun v => (prop v).1,fun v _ => (prop v).2.1,fun _ _ => mem_univ _⟩
  intro i
  have e := tight M p (fun v _ => (prop v).2.2) (fun v => (G.ne (prop v).2.1).symm) short (l i)
  rwa [show M.f (l i) = r i from left i] at e

/-- The order on the cycle is l₀, r₀, l₁, r₁, … . The fixed points of
rest are exactly the vertices of the cycle. -/
theorem claim1_cycle (p : Walk G L a b m)
    (short : 2 * ∑ v, m v ≤ 3 * Fintype.card V)
    (l r : Fin n → V) (il : Injective l) (ir : Injective r) (dis : ∀ i j, l i ≠ r j)
    (even : ∀ i, SwapEdge G a b (l i) (r i))
    (odd : ∀ i, SwapEdge G a b (l (finRotate n i)) (r i))
    (rest : Matching G univ) (sw : Swaps rest a b)
    (off : ∀ v, rest.f v = v ↔ (∃ i, l i = v) ∨ ∃ j, r j = v) :
    (∀ i, m (l i) = 1 ∧ m (r i) = 2) ∨ (∀ i, m (l i) = 2 ∧ m (r i) = 1) := by
  have h := row_tight p short l r il ir dis even rest sw off
  have g := row_tight p short (l ∘ finRotate n) r (il.comp (finRotate n).injective) ir
    (fun i j => dis _ _) odd rest sw (by
      intro v
      rw [off]
      exact or_congr ((finRotate n).exists_congr_right (q := fun i => l i = v)).symm Iff.rfl)
  have step (i) : m (l (finRotate n i)) = m (l i) := Nat.add_right_cancel ((g i).trans (h i).symm)
  have counts (i) : (m (l i) = 1 ∧ m (r i) = 2) ∨ (m (l i) = 2 ∧ m (r i) = 1) := by
    have := p.pos (v := l i) (by rw [← (even i).2.2]; exact p.start.2 (even i).1)
    have := p.pos (v := r i) (by rw [← (even i).2.1]; exact (p.start.2 (even i).1).symm)
    have := h i
    omega
  by_cases one : ∀ i, m (l i) = 1 ∧ m (r i) = 2
  · exact .inl one
  obtain ⟨i,hi⟩ := not_forall.mp one
  right
  intro j
  have eq := Cycles.rotate_const (fun t => m (l t)) step i j
  have := counts i
  have := counts j
  omega

end Stability

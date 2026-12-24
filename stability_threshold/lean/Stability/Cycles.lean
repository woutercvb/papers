import Stability.Core
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The two alternating matchings on the z-cycles. Each fibre of an
ordered label is enumerated cyclically. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V]

namespace Cycles

theorem rotate_const {n : ℕ} {B : Type} (f : Fin n → B)
    (step : ∀ i, f (finRotate n i) = f i) (x y : Fin n) : f x = f y := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    have all (i : ℕ) (h : i < n+1) : f ⟨i,h⟩ = f 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← finRotate_of_lt (show i < n by omega),step]
        exact ih (by omega)
    exact (all x x.isLt).trans (all y y.isLt).symm

variable {B : Type} (key : V → B)
def turn (b : B) : Equiv.Perm {x // key x = b} :=
  let e := Fintype.equivFin {x // key x = b}
  (e.trans (finRotate _)).trans e.symm

def next (x : V) := (turn key (key x) ⟨x,rfl⟩).val
def prev (x : V) := ((turn key (key x)).symm ⟨x,rfl⟩).val

@[simp] theorem key_next (x) : key (next key x) = key x := (turn key (key x) ⟨x,rfl⟩).property
@[simp] theorem key_prev (x) : key (prev key x) = key x := ((turn key (key x)).symm ⟨x,rfl⟩).property

theorem nxt {b : B} (x : {x // key x = b}) : next key x = (turn key b x).val := by
  rcases x with ⟨x,rfl⟩; rfl
theorem prv {b : B} (x : {x // key x = b}) : prev key x = ((turn key b).symm x).val := by
  rcases x with ⟨x,rfl⟩; rfl
@[simp] theorem prev_next (x) : prev key (next key x) = x := by
  unfold next
  rw [prv,Equiv.symm_apply_apply]
@[simp] theorem next_prev (x) : next key (prev key x) = x := by
  unfold prev
  rw [nxt,Equiv.apply_symm_apply]

theorem constant (f : V → C) (s : B) (step : ∀ x, key x = s → f (next key x) = f x)
    {x y} (hx : key x = s) (hy : key y = s) : f x = f y := by
  let e := Fintype.equivFin {x // key x = s}
  have st (i) : f (e.symm (finRotate _ i)).val = f (e.symm i).val := by
    have h := step _ (e.symm i).property
    rw [nxt] at h
    simpa [turn,e] using h
  have h := rotate_const (fun i => f (e.symm i).val) st (e ⟨x,hx⟩) (e ⟨y,hy⟩)
  simpa using h

/- Connect each rising label to the reverse of its successor.
For a descending label take the inverse operation. -/
variable {k : ℕ} (lab : V → Fin k × Fin k) (flip : V → V)
def other (x : V) := if (lab x).1 < (lab x).2 then flip (next lab x) else prev lab (flip x)

theorem alternate (fkey : ∀ x, lab (flip x) = (lab x).swap)
    (inv : ∀ x, flip (flip x) = x) (distinct : ∀ x, (lab x).1 ≠ (lab x).2) :
    (∀ x, lab (other lab flip x) = (lab x).swap) ∧ Involutive (other lab flip) := by
  have a (x) : lab (other lab flip x) = (lab x).swap := by
    unfold other
    split <;> simp [fkey]
  refine ⟨a,?_⟩
  intro x
  rw [other,a]
  simp only [Prod.fst_swap,Prod.snd_swap]
  rcases lt_or_gt_of_ne (distinct x) with h|h
  · rw [if_neg h.not_gt,other,if_pos h,inv,prev_next]
  rw [if_pos h,other,if_neg h.not_gt,next_prev,inv]

/-- Equality in the two matching counts makes the count constant on
each ordered label, giving the tournament in Lemma 5. -/
theorem orientation (fkey : ∀ x, lab (flip x) = (lab x).swap)
    (count : V → ℕ)
    (pos : ∀ x, 1 ≤ count x)
    (one : ∀ x, count x + count (flip x) = 3)
    (two : ∀ x, count x + count (other lab flip x) = 3)
    (a b : Fin k) (ne : a ≠ b) :
    (∀ x, lab x = (a,b) → count x = 1) ∨ (∀ x, lab x = (b,a) → count x = 1) := by
  have go (c d : Fin k) (lt : c < d) :
      (∀ x, lab x = (c,d) → count x = 1) ∨ (∀ x, lab x = (d,c) → count x = 1) := by
    have st (x) (hx : lab x = (c,d)) : count (next lab x) = count x := by
      have h := two x
      rw [other,if_pos (by simpa [hx])] at h
      have := one (next lab x)
      omega
    by_cases h : ∀ x, lab x = (c,d) → count x = 1
    · exact .inl h
    push_neg at h
    obtain ⟨x,hx,nx⟩ := h
    right
    intro y hy
    have u := constant lab count (c,d) st hx (show lab (flip y) = (c,d) by rw [fkey,hy]; rfl)
    have := pos x
    have := pos y
    have := one y
    omega
  exact (lt_or_gt_of_ne ne).elim (go a b) (fun h => (go b a h).symm)

end Cycles
end Stability

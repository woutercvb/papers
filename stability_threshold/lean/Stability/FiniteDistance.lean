import Stability.Diameter

/-! A direct finiteness check in the connectivity range. A path lower
bound in this range is witnessed by reachable colourings. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b : V → C}

variable {D k : ℕ}

theorem finite_aux (bd : Bounded G D)
    (size : ∀ x, (G.nb x).card + 2 ≤ (L x).card)
    (S : Finset V) (ha : Good G L a) (hb : Good G L b)
    (fixed : ∀ x, x ∉ S → a x = b x) : Within G L a b (S.card * (D+1)) := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    have : a = b := funext (fun x => fixed x (by simp))
    subst b
    exact Within.refl ha _
  | @insert v S h ih =>
    obtain ⟨t,ht,p,e,old,_⟩ := set_target size ha hb v
    have r := ih ht (by
      intro x hx
      by_cases g : x = v
      · rwa [g]
      exact old _ (fixed _ (by simp [g,hx])))
    apply (p.trans r).mono
    rw [card_insert_of_notMem h,Nat.succ_mul]
    have : (blockers G a b v).card ≤ D := (card_filter_le _ _).trans (bd v)
    omega

theorem diameter_finite (bd : Bounded G D) (hk : D+2 ≤ k) :
    diameter G k < ⊤ := by
  refine lt_of_le_of_lt (diameter_le.mpr ?_) (WithTop.coe_lt_top (Fintype.card V * (D+1)))
  intro a b ha hb
  rw [← card_univ]
  apply finite_aux bd _ _ ha hb (by simp)
  intro x
  simp [palette]
  have := bd x
  omega

end Stability

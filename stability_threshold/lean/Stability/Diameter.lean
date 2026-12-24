import Stability.Lower
import Stability.Upper
import Stability.Family
import Mathlib.Data.Nat.Lattice

/-! Extended natural diameter and the stable range. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V} {D k r : ℕ}

/-- The least uniform path bound. When some two colourings cannot
communicate the bound is infinite. An empty reconfiguration graph has
diameter zero under this convention. -/
def diameter (G : Graph V) (k : ℕ) : WithTop ℕ :=
  if h : ∃ n, DiamAtMost G k n then ↑(Nat.find h) else ⊤

theorem diameter_le : diameter G k ≤ (r : WithTop ℕ) ↔ DiamAtMost G k r := by
  unfold diameter
  split
  next h =>
    refine (WithTop.coe_le_coe (a := Nat.find h) (b := r)).trans ?_
    exact ⟨fun le a b ha hb => (Nat.find_spec h a b ha hb).mono le, Nat.find_min' h⟩
  next h =>
    exact iff_of_false (WithTop.coe_lt_top _).not_ge (fun e => h ⟨r,e⟩)

theorem diameter_top (h : ∀ n, ¬DiamAtMost G k n) : diameter G k = ⊤ := by
  unfold diameter
  rw [dif_neg (not_exists.mpr h)]

theorem stable_eq (h : StableAt G k) :
    diameter G k = ↑(Fintype.card V + mu G) := by
  obtain ⟨upper,a,b,ha,hb,lower⟩ := h
  have ex : ∃ r, DiamAtMost G k r := ⟨_,upper⟩
  apply le_antisymm (diameter_le.mpr upper)
  unfold diameter
  rw [dif_pos ex]
  apply WithTop.coe_le_coe.mpr
  obtain ⟨m,p,l⟩ := Nat.find_spec ex a b ha hb
  exact (lower m p).trans l

theorem stable (bd : Bounded G D) (hk : cutoff D ≤ k) : StableAt G k := by
  refine ⟨?_,lemma3 bd hk⟩
  intro a b ha hb
  refine lemma4 ?_ ha hb
  intro v
  have := bd v
  simp only [palette,card_univ,Fintype.card_fin]
  unfold cutoff at *
  omega

theorem stable_diameter (bd : Bounded G D) (hk : cutoff D ≤ k) :
    diameter G k = ↑(Fintype.card V + mu G) := stable_eq (stable bd hk)

theorem Hard.gt {e : ℕ} (h : Hard G k e) (hr : 2*r < 3*Fintype.card V + 2*e) :
    (r : WithTop ℕ) < diameter G k := by
  apply lt_of_not_ge
  rw [diameter_le]
  intro le
  obtain ⟨a,b,ha,hb,l⟩ := h
  obtain ⟨m,p,bound⟩ := le a b ha hb
  have := l m p
  omega

/-- Stability is required at every larger palette size. -/
def StableFrom (G : Graph V) (t : ℕ) :=
  1 ≤ t ∧ ∀ k ≥ t, diameter G k = ↑(Fintype.card V + mu G)

theorem eventual (G : Graph V) : ∃ t, StableFrom G t :=
  ⟨cutoff (Fintype.card V),by unfold cutoff; omega,fun _ h =>
    stable_diameter (fun _ => card_le_univ _) h⟩

def threshold (G : Graph V) := Nat.find (eventual G)
theorem threshold_spec (G : Graph V) : StableFrom G (threshold G) :=
  Nat.find_spec (eventual G)

theorem threshold_le (bd : Bounded G D) : threshold G ≤ cutoff D :=
  Nat.find_min' (eventual G) ⟨by unfold cutoff; omega,fun _ h => stable_diameter bd h⟩

theorem threshold_gt (bad : diameter G k ≠ ↑(Fintype.card V + mu G)) : k < threshold G :=
  lt_of_not_ge (fun h => bad ((threshold_spec G).2 k h))

/-- The supremum over finite graphs in a class. -/
abbrev Class := ∀ {V : Type}, [Fintype V] → Graph V → Prop
def values (P : Class) : Set ℕ :=
  {t | ∃ (V : Type) (_ : Fintype V) (G : Graph V), P G ∧ threshold G = t}
def classThreshold (P : Class) := sSup (values P)

theorem sharp (P : Class) (bd : ∀ {W : Type} [Fintype W] (H : Graph W), P H → Bounded H D)
    (mem : P G) (eq : threshold G = cutoff D) : classThreshold P = cutoff D := by
  have h : IsGreatest (values P) (cutoff D) := by
    refine ⟨⟨V,_,G,mem,eq⟩,?_⟩
    rintro _ ⟨W,inst,H,h,rfl⟩
    exact threshold_le (bd _ h)
  exact h.csSup_eq

end Stability

import Stability.FiniteDistance

/-! The two numbered theorems. All graphs here range over arbitrary
finite vertex types in Type. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V} {D k : ℕ}

theorem regular_bounded (h : Regular G D) : Bounded G D := fun v => (h v).le

theorem regular_max (h : Regular G D) (c : Connected G) : MaxDegree G D :=
  ⟨regular_bounded h,c.1.elim (fun v => ⟨v,h v⟩)⟩

/-- Theorem 2. Because the matching is perfect, n is even. Thus the
natural-number division in this statement represents 3n/2 exactly. -/
theorem theorem2 (hd : 4 ≤ D) (lo : D+2 ≤ k) (hi : k ≤ 2*D-2) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Connected G ∧ Regular G D ∧ Perfect G ∧
      3 * Fintype.card V / 2 = Fintype.card V + mu G ∧
      ↑(3 * Fintype.card V / 2 : ℕ) < diameter G k ∧ diameter G k < ⊤ := by
  obtain ⟨V,inst,G,conn,reg,perf,_,hard⟩ := family hd lo hi (q := D-2) le_rfl
  have := perfect_mu G perf
  exact ⟨V,inst,G,conn,reg,perf,by omega,hard.gt (by omega),diameter_finite (regular_bounded reg) lo⟩

/-- The complete graph on Δ+1 vertices. -/
def clique (D : ℕ) : Graph (Fin (D+1)) :=
  ⟨fun x y => x ≠ y,fun h => Ne.symm h,fun _ h => h rfl⟩

theorem clique_regular (D : ℕ) : Regular (clique D) D := by
  intro v
  have eq : (clique D).nb v = univ.erase v := by ext; simp [clique,ne_comm]
  rw [eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega

theorem clique_connected (D : ℕ) : Connected (clique D) := by
  refine ⟨⟨0⟩,?_⟩
  intro f edge x y
  by_cases e : x = y
  · rw [e]
  exact edge e

theorem frozen {a b : Fin (D+1) → Fin (D+1)} {m}
    (sur : Surjective a) (p : Walk (clique D) (palette _ (D+1)) a b m) : a = b := by
  cases p with
  | nil => rfl
  | @cons _ z _ _ v _ step q =>
    obtain ⟨w,h⟩ := sur (z v)
    have ne : w ≠ v := by rintro rfl; exact step.1 h
    exact (q.start.2 (show (clique D).adj w v from ne) ((step.2 _ ne).symm.trans h)).elim

theorem clique_infinite (hd : 0 < D) : diameter (clique D) (D+1) = ⊤ := by
  let x : Fin (D+1) := ⟨0,by omega⟩
  let y : Fin (D+1) := ⟨1,by omega⟩
  let f := Equiv.swap x y
  apply diameter_top
  intro r h
  have a : Good (clique D) (palette _ (D+1)) id := ⟨fun _ => mem_univ _, fun _ _ e => e⟩
  have b : Good (clique D) (palette _ (D+1)) f :=
    ⟨fun _ => mem_univ _,fun _ _ e => f.injective.ne e⟩
  obtain ⟨m,p,_⟩ := h id f a b
  have e : x = y := (congrFun (frozen surjective_id p) x).trans (Equiv.swap_apply_left _ _)
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val e)

/-- Sharpness is realised by a connected regular graph for every Δ. -/
theorem extremal (hd : 0 < D) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Connected G ∧ Regular G D ∧ threshold G = cutoff D := by
  by_cases small : D ≤ 3
  · refine ⟨_,inferInstance,clique D,clique_connected _,clique_regular _,
      le_antisymm (threshold_le (regular_bounded (clique_regular _))) ?_⟩
    have h := threshold_gt (G := clique D) (k := D+1) (by
      rw [clique_infinite hd]
      exact (WithTop.coe_lt_top _).ne.symm)
    unfold cutoff
    omega
  obtain ⟨V,inst,G,conn,reg,_,eq,gt,_⟩ :=
    theorem2 (D := D) (k := 2*D-2) (by omega) (by omega) le_rfl
  rw [eq] at gt
  have h := threshold_gt gt.ne.symm
  refine ⟨V,inst,G,conn,reg,le_antisymm (threshold_le (regular_bounded reg)) ?_⟩
  unfold cutoff
  omega

def degreeClass (D : ℕ) : Class := fun G => MaxDegree G D
def regularClass (D : ℕ) : Class := fun G => Regular G D

/-- Theorem 1. Both suprema are attained. -/
theorem theorem1 (D : ℕ) (hd : 0 < D) :
    classThreshold (degreeClass D) = max (D+2) (2*D-1) ∧
    classThreshold (regularClass D) = max (D+2) (2*D-1) := by
  obtain ⟨V,inst,G,c,r,e⟩ := extremal hd
  exact ⟨sharp (degreeClass D) (fun _ h => h.1) (G := G) (regular_max r c) e,
    sharp (regularClass D) (fun _ h => regular_bounded h) (G := G) r e⟩

end Stability

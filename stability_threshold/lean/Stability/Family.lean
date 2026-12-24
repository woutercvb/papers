import Stability.Regular

/-! Restrictions of walks and the quantitative family in Theorem 2. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V} {D k q : ℕ}

def Hard (G : Graph V) (k excess : ℕ) :=
  ∃ a b, Good G (palette V k) a ∧ Good G (palette V k) b ∧
    ∀ m, Walk G (palette V k) a b m → 3 * Fintype.card V + 2 * excess ≤ 2 * ∑ v, m v

namespace Copies
variable [NeZero q]

theorem restrict (i : Idx q) {a b : Vertex q V → Fin k} {m : Vertex q V → ℕ}
    (p : Walk (graph G D q) (palette _ k) a b m) :
    Walk G (palette V k) (fun v => a (i,v)) (fun v => b (i,v)) (fun v => m (i,v)) := by
  have good (z : Vertex q V → Fin k) (h : Good (graph G D q) (palette _ k) z) :
      Good G (palette V k) (fun v => z (i,v)) :=
    ⟨fun _ => mem_univ _,fun _ _ e => h.2 (Or.inl ⟨rfl,e⟩)⟩
  induction p with
  | nil h => exact .nil (good _ h)
  | @cons a z b m u h s p ih =>
    obtain ⟨j,x⟩ := u
    by_cases e : i = j
    · subst j
      have t : Step (fun v => a (i,v)) (fun v => z (i,v)) x :=
        ⟨s.1,fun v hv => s.2 _ (by simp [hv])⟩
      convert Walk.cons (good _ h) t ih using 1
      funext v
      simp [tick]
    have eq : (fun v => a (i,v)) = (fun v => z (i,v)) :=
      funext (fun v => s.2 _ (by simp [e]))
    rw [eq]
    simpa [tick,e] using ih

theorem excess (D q : ℕ) [NeZero q] {a b : V → Fin k}
    (ha : Good G (palette V k) a) (hb : Good G (palette V k) b)
    (diff : ∀ v, a v ≠ b v)
    (long : ∀ m, Walk G (palette V k) a b m → 3 * Fintype.card V + 2 ≤ 2 * ∑ v, m v) :
    Hard (graph G D q) k (2*q) := by
  refine ⟨lift q a b,lift q b a,proper ha hb diff,proper hb ha (fun _ => (diff _).symm),?_⟩
  intro m p
  have per (i : Idx q) : 3 * Fintype.card V + 2 ≤ 2 * ∑ v, m (i,v) := by
    have r := restrict i p
    rcases i with ⟨_|_,i⟩
    · exact long _ r
    exact long _ r.rev
  have h := sum_le_sum (s := univ) (fun i _ => per i)
  have hcard : Fintype.card (Idx q) = 2*q := by simp [Idx,Fintype.card_prod]
  rw [sum_const_nat (m := 3 * Fintype.card V + 2) (fun _ _ => rfl),card_univ,hcard] at h
  simp only [two_mul (∑ _, _),sum_add_distrib] at h
  rw [show (univ : Finset (Vertex q V)) = univ ×ˢ univ from univ_product_univ.symm,
    sum_product,Fintype.card_prod,hcard]
  calc
    _ = 2*q*(3 * Fintype.card V + 2) := by ring
    _ ≤ _ := by rw [two_mul (∑ _, _)]; exact h
end Copies

/-- For every m ≥ Δ-2 the construction gives a connected Δ-regular graph
on 2m · 3k · k! vertices with an excess of at least 2m. -/
theorem family (hd : 4 ≤ D) (lo : D+2 ≤ k) (hi : k ≤ 2*D-2) (hq : D-2 ≤ q) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Connected G ∧ Regular G D ∧ Perfect G ∧
      Fintype.card V = 2*q*(3*k*k.factorial) ∧ Hard G k (2*q) := by
  cases k with
  | zero => omega
  | succ n =>
    have hn : 1 ≤ n := by omega
    letI : NeZero q := ⟨by omega⟩
    obtain ⟨P,_⟩ := Gadget.spokes lo hi
    let H := Gadget.graph P hn
    let s : Gadget.Slot n := (Equiv.refl _,0)
    have y : (H.nb (Gadget.Y s)).card = 2 := by
      unfold H
      rw [Gadget.y_nb,card_pair (by simp [Gadget.X,Gadget.Z])]
    obtain ⟨a,b⟩ := Gadget.proper P hn
    refine ⟨_,inferInstance,Copies.graph H D q,
      Copies.connected (Gadget.connected P hn (by omega)) hd _ y,
      Copies.regular (Gadget.bounded P hn hd) (Gadget.at_least_two P hn) hq,
      Copies.perfect (Gadget.perfect P hn) _ _,?_,
      Copies.excess D q a b (Gadget.different hn) (fun _ => Gadget.lemma5 P hn)⟩
    rw [Fintype.card_prod,Gadget.order]
    simp [Copies.Idx,Fintype.card_prod]

/-- Unbounded orders witness infinitely many different examples. -/
theorem unbounded_family (hd : 4 ≤ D) (lo : D+2 ≤ k) (hi : k ≤ 2*D-2) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Connected G ∧ Regular G D ∧ Perfect G ∧ N < Fintype.card V ∧
      ∃ e, Fintype.card V = e * (3*k*k.factorial) ∧ Hard G k e := by
  let q := N+D
  obtain ⟨V,inst,G,conn,reg,perf,sz,h⟩ := family hd lo hi (q := q) (by unfold q; omega)
  refine ⟨V,inst,G,conn,reg,perf,?_,2*q,sz,h⟩
  rw [sz]
  exact lt_of_lt_of_le (show N < 2*q by unfold q; omega)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.factorial_pos _)))

end Stability

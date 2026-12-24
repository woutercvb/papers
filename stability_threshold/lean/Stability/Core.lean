import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
Finite simple graphs, matchings and paths. A path is indexed by the number of
changes at *each* vertex. This allows restriction and exact counting without
choosing a shortest path or assigning a finite value to an infinite distance.
-/

open Finset Function
open scoped Classical
noncomputable section
namespace Stability

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loop : ∀ x, ¬ adj x x

variable {V C : Type} [Fintype V] (G : Graph V)

def Graph.nb (v : V) := univ.filter (G.adj v)
@[simp] theorem Graph.mem {v w : V} : w ∈ G.nb v ↔ G.adj v w := by simp [nb]
omit [Fintype V] in
theorem Graph.ne {v w : V} (h : G.adj v w) : v ≠ w := by
  rintro rfl
  exact G.loop _ h

/-- The palette bound in Lemmas 3 and 4. -/
def cutoff (d : ℕ) := max (d + 2) (2 * d - 1)

def Bounded (D : ℕ) := ∀ v, (G.nb v).card ≤ D
def Regular (D : ℕ) := ∀ v, (G.nb v).card = D
def MaxDegree (D : ℕ) := Bounded G D ∧ ∃ v, (G.nb v).card = D

/-- Fixed points represent unsaturated vertices. -/
structure Matching (S : Finset V) where
  f : V → V
  inv : ∀ v, f (f v) = v
  edge : ∀ v, f v ≠ v → G.adj v (f v)
  inside : ∀ v, f v ≠ v → v ∈ S

variable {G} {S T : Finset V}
namespace Matching
def supp (M : Matching G S) := univ.filter (fun v => M.f v ≠ v)
@[simp] theorem mem (M : Matching G S) {v} : v ∈ M.supp ↔ M.f v ≠ v := by
  simp [supp]
theorem sub (M : Matching G S) : M.supp ⊆ S := fun v h => M.inside v (M.mem.mp h)
omit [Fintype V] in
theorem inj (M : Matching G S) : Injective M.f := Involutive.injective M.inv
omit [Fintype V] in
theorem moved (M : Matching G S) {v} (h : M.f v ≠ v) : M.f (M.f v) ≠ M.f v :=
  M.inj.ne h
def empty (G : Graph V) (S : Finset V) : Matching G S :=
  ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

instance : Fintype (Matching G S) :=
  Fintype.ofInjective Matching.f (by rintro ⟨f,_,_,_⟩ ⟨g,_,_,_⟩ h; congr)

theorem paired_sum (M : Matching G S) (m : V → ℕ) :
    ∑ v, (m v + m (M.f v)) = 2 * ∑ v, m v := by
  let e : V ≃ V := ⟨M.f, M.f, M.inv, M.inv⟩
  rw [sum_add_distrib, Nat.two_mul, show ∑ v, m (M.f v) = ∑ v, m v from e.sum_comp m]

/-- Count each edge at the earlier of its endpoints in any enumeration. -/
theorem even (M : Matching G S) : M.supp.card = 2 * (M.supp.card / 2) := by
  let e := Fintype.equivFin V
  let mark (v : V) := if e v < e (M.f v) then 1 else 0
  have pair (v) : mark v + mark (M.f v) = if M.f v ≠ v then 1 else 0 := by
    unfold mark
    rw [M.inv]
    by_cases h : M.f v = v
    · simp [h]
    have := e.injective.ne h
    rw [if_pos h]
    split_ifs <;> omega
  have count := M.paired_sum mark
  simp_rw [pair] at count
  rw [← sum_filter] at count
  have : M.supp.card = 2 * ∑ v, mark v := by simpa [supp] using count
  omega

omit [Fintype V] in
/-- Pair corresponding entries of two disjoint rows, keeping the old map
off the rows. Used for Hall representatives and for even swap cycles. -/
theorem pair_rows {ι : Type} (l r : ι → V) (il : Injective l) (ir : Injective r)
    (dis : ∀ i j, l i ≠ r j) (base : V → V) :
    ∃ f : V → V, (∀ i, f (l i) = r i) ∧ (∀ i, f (r i) = l i) ∧
      ∀ v, (¬∃ i, l i = v) → (¬∃ i, r i = v) → f v = base v := by
  refine ⟨Function.extend l r (Function.extend r l base), il.extend_apply _ _, ?_, ?_⟩
  · intro i
    rw [extend_apply' _ _ _ (fun ⟨j,e⟩ => dis j i e),ir.extend_apply]
  intro v hl hr
  rw [extend_apply' _ _ _ hl,extend_apply' _ _ _ hr]

/-- Glue two disjoint matchings. -/
theorem join (M : Matching G S) (N : Matching G T) (hd : Disjoint S T)
    {U} (hs : S ⊆ U) (ht : T ⊆ U) :
    ∃ P : Matching G U, P.supp.card = M.supp.card + N.supp.card := by
  let f v := if v ∈ S then M.f v else N.f v
  have dis := Finset.disjoint_left.mp hd
  have inv (v) : f (f v) = v := by
    by_cases h : v ∈ S
    · have h' : M.f v ∈ S := by
        by_cases e : M.f v = v
        · rwa [e]
        exact M.inside _ (M.moved e)
      simp [f,h,h',M.inv]
    have h' : N.f v ∉ S := by
      by_cases e : N.f v = v
      · rwa [e]
      exact fun hv => dis hv (N.inside _ (N.moved e))
    simp [f,h,h',N.inv]
  let P : Matching G U := ⟨f, inv,
    by intro v; unfold f; split; exact M.edge _; exact N.edge _,
    by intro v; unfold f; split
       · exact fun h => hs (M.inside _ h)
       · exact fun h => ht (N.inside _ h)⟩
  have he : P.supp = M.supp ∪ N.supp := by
    ext v
    simp only [mem,mem_union,P,f]
    split <;> grind [Matching.inside]
  exact ⟨P, by rw [he, card_union_of_disjoint (hd.mono M.sub N.sub)]⟩
end Matching

variable (G)
theorem exists_best : ∃ M : Matching G univ, ∀ N : Matching G univ,
    N.supp.card ≤ M.supp.card := by
  obtain ⟨M,_,h⟩ := exists_max_image univ (fun M : Matching G univ => M.supp.card)
    ⟨.empty G _,mem_univ _⟩
  exact ⟨M,fun N => h N (mem_univ _)⟩

def best := (exists_best G).choose

theorem optimal (M : Matching G univ) : M.supp.card ≤ (best G).supp.card :=
  (exists_best G).choose_spec M

def mu := (best G).supp.card / 2
theorem mu_spec : (best G).supp.card = 2 * mu G := (best G).even
def Perfect := ∃ M : Matching G univ, ∀ v, M.f v ≠ v
theorem perfect_mu (h : Perfect G) : Fintype.card V = 2 * mu G := by
  obtain ⟨M,h⟩ := h
  have e : M.supp = univ := by ext; simp [h]
  have hi := optimal G M
  rw [e,card_univ] at hi
  rw [← mu_spec]
  exact le_antisymm hi (card_le_univ _)

abbrev Lists (V C : Type) := V → Finset C
def Good (L : Lists V C) (a : V → C) :=
  (∀ v, a v ∈ L v) ∧ ∀ ⦃v w⦄, G.adj v w → a v ≠ a w

def ColOn (G : Graph V) (S : Finset V) (a : V → C) :=
  ∀ x ∈ S, ∀ y ∈ S, G.adj x y → a x ≠ a y

omit [Fintype V] in
/-- Extend a partial colouring, or change a colour if v is already in S. -/
theorem ColOn.paint {G : Graph V} {S : Finset V} {a : V → C} {v : V} {d : C}
    (col : ColOn G S a) (free : ∀ y ∈ S, G.adj v y → a y ≠ d) :
    ColOn G (insert v S) (fun x => if x = v then d else a x) := by
  intro x hx y hy e
  have ne := G.ne e
  by_cases u : x = v
  · subst x
    simpa [ne.symm] using (free _ ((mem_insert.mp hy).resolve_left ne.symm) e).symm
  have sx := (mem_insert.mp hx).resolve_left u
  by_cases t : y = v
  · subst y; simpa [u] using free _ sx (G.symm e)
  simpa [u,t] using col x sx y ((mem_insert.mp hy).resolve_left t) e

def Free (G : Graph V) (a : V → C) (v : V) (d : C) := ∀ y, G.adj v y → a y ≠ d

/-- Avoid the colours already on the neighbours and one extra colour.
Used both to extend the swap colouring and to dislodge a blocker. -/
theorem fresh {G : Graph V} (a : V → C) (v : V) (avoid : C) (s : Finset C)
    (size : (G.nb v).card + 2 ≤ s.card) : ∃ d ∈ s, d ≠ avoid ∧ Free G a v d := by
  have bound := (card_insert_le avoid ((G.nb v).image a)).trans
    (Nat.add_le_add_right card_image_le 1)
  obtain ⟨d,hd,miss⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt bound (show _ < s.card by omega))
  exact ⟨d,hd,fun h => miss (by simp [h]),fun y hy e =>
    miss (mem_insert_of_mem (mem_image.mpr ⟨y,G.mem.mpr hy,e⟩))⟩

def Step (a b : V → C) (v : V) :=
  a v ≠ b v ∧ ∀ w, w ≠ v → a w = b w

omit [Fintype V] in
theorem Step.symm {a b : V → C} {v} (h : Step a b v) : Step b a v :=
  ⟨h.1.symm,fun w e => (h.2 w e).symm⟩

def tick (v : V) (m : V → ℕ) (w : V) := m w + if w = v then 1 else 0

inductive Walk (L : Lists V C) : (V → C) → (V → C) → (V → ℕ) → Prop
  | nil {a} : Good G L a → Walk L a a (fun _ => 0)
  | cons {a b c m v} : Good G L a → Step a b v → Walk L b c m → Walk L a c (tick v m)

def Within (L : Lists V C) (a b : V → C) (n : ℕ) :=
  ∃ m, Walk G L a b m ∧ ∑ v, m v ≤ n

abbrev palette (V : Type) (k : ℕ) : Lists V (Fin k) := fun _ => univ

def DiamAtMost (k n : ℕ) := ∀ a b, Good G (palette V k) a → Good G (palette V k) b →
  Within G (palette V k) a b n

def StableAt (k : ℕ) := DiamAtMost G k (Fintype.card V + mu G) ∧
  ∃ a b, Good G (palette V k) a ∧ Good G (palette V k) b ∧
  ∀ m, Walk G (palette V k) a b m → Fintype.card V + mu G ≤ ∑ v, m v

end Stability

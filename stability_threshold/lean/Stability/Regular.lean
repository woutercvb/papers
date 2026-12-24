import Stability.Connected
import Mathlib.Algebra.Group.Fin.Basic

/-! Section 5. Degree completion by cyclic bipartite links. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V}

namespace Copies
abbrev Idx (q : ℕ) := Bool × Fin q
abbrev Vertex (q : ℕ) (V : Type) := Idx q × V
variable {q D : ℕ} [NeZero q]

def jump (i : Idx q) (t : Fin q) : Idx q :=
  (!i.1, if i.1 then i.2 - t else i.2 + t)

theorem jump_twice (i : Idx q) (t : Fin q) : jump (jump i t) t = i := by
  rcases i with ⟨_|_,i⟩ <;> simp [jump]
theorem jump_ne (i : Idx q) (t : Fin q) : jump i t ≠ i := by
  rcases i with ⟨_|_,i⟩ <;> simp [jump]
theorem jump_inj (i : Idx q) : Injective (jump i) := by
  intro t s h
  have e := congrArg Prod.snd h
  simp only [jump] at e
  split at e
  · exact sub_right_injective e
  exact add_left_cancel e

def deficit (G : Graph V) (D : ℕ) (x : V) := D - (G.nb x).card
def graph (G : Graph V) (D q : ℕ) [NeZero q] : Graph (Vertex q V) where
  adj u v := (u.1 = v.1 ∧ G.adj u.2 v.2) ∨
    (u.2 = v.2 ∧ ∃ t : Fin q, t.val < deficit G D u.2 ∧ jump u.1 t = v.1)
  symm := by
    rintro u v (⟨e,h⟩|⟨e,t,h,f⟩)
    · exact .inl ⟨e.symm,G.symm h⟩
    exact .inr ⟨e.symm,t,by rwa [← e],by rw [← f,jump_twice]⟩
  loop u := by
    rintro (h|⟨_,t,_,e⟩)
    · exact G.loop _ h.2
    exact jump_ne _ _ e

theorem regular (bd : Bounded G D) (min : ∀ v, 2 ≤ (G.nb v).card)
    (hq : D-2 ≤ q) : Regular (graph G D q) D := by
  rintro ⟨i,x⟩
  have l : deficit G D x ≤ q := (Nat.sub_le_sub_left (min x) D).trans hq
  let f (v : V) := (i,v)
  let g (t : Fin (deficit G D x)) := (jump i (Fin.castLE l t),x)
  have fi : Injective f := fun _ _ h => congrArg Prod.snd h
  have gi : Injective g := fun _ _ h => Fin.castLE_injective l
    (jump_inj i (congrArg Prod.fst h))
  have eq : (graph G D q).nb (i,x) = (G.nb x).image f ∪ univ.image g := by
    ext u
    rw [Graph.mem,mem_union]
    constructor
    · rintro (⟨e,h⟩|⟨e,t,lt,h⟩)
      · exact .inl (mem_image.mpr ⟨u.2,G.mem.mpr h,Prod.ext e rfl⟩)
      exact .inr (mem_image.mpr ⟨⟨t.val,lt⟩,mem_univ _,Prod.ext h e⟩)
    rintro (h|h)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact .inl ⟨rfl,G.mem.mp hy⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact .inr ⟨rfl,Fin.castLE l t,t.isLt,rfl⟩
  have dis : Disjoint ((G.nb x).image f) (univ.image g) := by
    apply disjoint_left.mpr
    intro w h e
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    obtain ⟨y,_,he⟩ := mem_image.mp h
    exact jump_ne i (Fin.castLE l t) (congrArg Prod.fst he.symm)
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ fi,card_image_of_injective _ gi,
    card_univ,Fintype.card_fin,deficit,Nat.add_sub_of_le (bd x)]

theorem perfect (h : Perfect G) (D q) [NeZero q] : Perfect (graph G D q) := by
  obtain ⟨M,full⟩ := h
  let N : Matching (graph G D q) univ :=
    ⟨fun v => (v.1,M.f v.2),fun v => by simp [M.inv],fun v _ => Or.inl ⟨rfl,M.edge _ (full _)⟩,
      fun _ _ => mem_univ _⟩
  exact ⟨N,fun v e => full v.2 (congrArg Prod.snd e)⟩

theorem connected (h : Connected G) (hd : 4 ≤ D)
    (w : V) (deg : (G.nb w).card = 2) : Connected (graph G D q) := by
  refine ⟨⟨(false,0),w⟩,?_⟩
  intro f edge
  have localEq (i : Idx q) (v) : f (i,v) = f (i,w) :=
    h.2 (fun x => f (i,x)) (fun _ _ g => edge (Or.inl ⟨rfl,g⟩)) v w
  have cross (i t : Fin q) (ht : t.val < 2) : f ((false,i),w) = f ((true,i+t),w) :=
    edge (Or.inr ⟨rfl,t,by simp [deficit,deg]; omega,rfl⟩)
  have zero (i) : f ((false,i),w) = f ((true,i),w) := by
    simpa using cross i 0 (by simp)
  have all (i : ℕ) (hi : i < q) : f ((false,⟨i,hi⟩),w) = f ((false,0),w) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let a : Fin q := ⟨i,by omega⟩
      let t : Fin q := ⟨1,by omega⟩
      have e : a + t = ⟨i+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      rw [← e,zero,← cross a t (by exact Nat.lt_succ_self 1)]
      exact ih (by omega)
  have eq (u : Vertex q V) : f u = f ((false,0),w) := by
    rcases u with ⟨⟨_|_,i⟩,v⟩ <;> rw [localEq]
    · exact all i.val i.isLt
    rw [← zero]; exact all i.val i.isLt
  exact fun x y => (eq x).trans (eq y).symm

def lift (q : ℕ) (a b : V → C) (v : Vertex q V) := if v.1.1 then b v.2 else a v.2

theorem proper {k : ℕ} {a b : V → Fin k} (ha : Good G (palette V k) a)
    (hb : Good G (palette V k) b) (diff : ∀ v, a v ≠ b v) :
    Good (graph G D q) (palette _ k) (lift q a b) := by
  refine ⟨fun _ => mem_univ _,?_⟩
  rintro u v (⟨e,g⟩|⟨e,t,_,g⟩)
  · unfold lift
    rw [e]
    split
    · exact hb.2 g
    exact ha.2 g
  unfold lift
  rw [← g,← e]
  cases h : u.1.1 <;> simp [jump,h,diff,Ne.symm (diff _)]

end Copies
end Stability

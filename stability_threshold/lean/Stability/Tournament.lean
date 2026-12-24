import Stability.Core

/-! Rédei's insertion argument for a directed Hamilton path. Completeness
on distinct pairs suffices. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {C : Type} {k : ℕ}

theorem insert_path {R : C → C → Prop} (total : ∀ a b, a ≠ b → R a b ∨ R b a)
    (x : C) (l : List C) (chain : l.IsChain R) (fresh : x ∉ l) :
    ∃ t : List C, t.IsChain R ∧ t.length = l.length + 1 ∧
      (∀ a, a ∈ t ↔ a = x ∨ a ∈ l) ∧
      ∀ z, R z x → (z :: l).IsChain R → (z :: t).IsChain R := by
  induction l with
  | nil => exact ⟨[x],List.isChain_singleton _,rfl,by simp,by simp⟩
  | cons y l ih =>
    simp only [List.mem_cons,not_or] at fresh
    rcases total x y fresh.1 with h|h
    · exact ⟨x :: y :: l,List.isChain_cons_cons.mpr ⟨h,chain⟩,rfl,
        by simp,fun _ e _ => List.isChain_cons_cons.mpr ⟨e,List.isChain_cons_cons.mpr ⟨h,chain⟩⟩⟩
    obtain ⟨t,_,len,mem,ext⟩ := ih chain.tail fresh.2
    have ch := ext y h chain
    exact ⟨y :: t,ch,by simp [len],by simp [mem,or_left_comm],
      fun _ _ c => List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp c).1,ch⟩⟩

theorem hamilton {R : Fin k → Fin k → Prop} (total : ∀ a b, a ≠ b → R a b ∨ R b a) :
    ∃ p : Equiv.Perm (Fin k), ∀ i (hi : i+1 < k), R (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩) := by
  have aux (S : Finset (Fin k)) :
      ∃ l : List (Fin k), l.IsChain R ∧ l.length = S.card ∧ ∀ x, x ∈ l ↔ x ∈ S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert x S h ih =>
      obtain ⟨l,hl,e,m⟩ := ih
      obtain ⟨t,ht,u,v,_⟩ := insert_path total x l hl (by simpa [m])
      exact ⟨t,ht,by rw [u,e,card_insert_of_notMem h],by simp [v,m]⟩
  obtain ⟨l,hl,e,m⟩ := aux univ
  simp at e m
  let f (i : Fin k) := l.get ⟨i.val,by omega⟩
  have sur : Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := List.get_of_mem (m x)
    exact ⟨⟨i.val,by omega⟩,hi⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,rfl⟩),
    fun i hi => List.isChain_iff_get.mp hl i (by omega)⟩

end Stability

import Stability.Construction
import Stability.Block

open Finset Function
open scoped Classical
noncomputable section
namespace Stability

namespace Gadget
variable {n D : ℕ} (P : Spokes n D) (hn : 1 ≤ n)

theorem centre (p : Perm n) :
    (graph P hn).nb (X (p,Fin.last n)) =
      insert (Y (p,Fin.last n)) (P.S.image (fun i => X (p,i))) := by
  ext u
  have far (i : I n) : ¬along (Fin.last n) i := by
    simp [along]; omega
  have far' (i : I n) : ¬along i (Fin.last n) := by simp [along]
  have no : Fin.last n ∉ P.S := by intro h; have := P.below _ h; simp at this
  rcases u with ⟨_|_|_,q,i⟩ <;>
    simp [graph,X,Y,edges,link,far,far',no,eq_comm,and_comm]

theorem path_nb (p : Perm n) (i : I n) (hi : i.val < n) :
    (graph P hn).nb (X (p,i)) ⊆
      {Y (p,i), X (p,Fin.last n), X (p,index n (i.val-1)), X (p,index n (i.val+1))} := by
  rintro ⟨_|_|_,q,j⟩ h <;> simp only [Graph.mem,graph,X,edges] at h
  · obtain ⟨rfl,e⟩ := h
    simp only [mem_insert,mem_singleton,Y,X,Prod.mk.injEq]
    simp [link,along,index,Fin.ext_iff] at e ⊢
    omega
  · exact mem_insert.mpr (.inl (congrArg Y h.symm))

theorem y_nb (s : Slot n) : (graph P hn).nb (Y s) = {X s,Z s} := by
  ext v
  rcases v with ⟨_|_|_,t⟩ <;> simp [graph,X,Y,Z,edges,eq_comm]

theorem z_nb (s : Slot n) : (graph P hn).nb (Z s) = {Y s,Z (flip s),Z (alt s)} := by
  ext v
  rcases v with ⟨_|_|_,t⟩ <;> simp [graph,Y,Z,edges,eq_comm]

theorem centre_degree (hd : 4 ≤ D) (p : Perm n) :
    ((graph P hn).nb (X (p,Fin.last n))).card = D := by
  have inj : Injective (fun i => X (p,i)) := fun i j h =>
    congrArg (fun u : Vertex n => u.2.2) h
  rw [centre,card_insert_of_notMem (by simp [Y,X]),card_image_of_injective _ inj,P.size]
  omega

theorem bounded (hd : 4 ≤ D) : Bounded (graph P hn) D := by
  rintro ⟨_|_|_,p,i⟩
  · by_cases e : i = Fin.last n
    · subst i
      exact (centre_degree P hn hd p).le
    exact (card_le_card (path_nb P hn p i (by simp [Fin.ext_iff] at e; omega))).trans
      (card_le_four.trans hd)
  · change ((graph P hn).nb (Y (p,i))).card ≤ D
    rw [y_nb]
    exact card_le_two.trans (by omega)
  change ((graph P hn).nb (Z (p,i))).card ≤ D
  rw [z_nb]
  exact card_le_three.trans (by omega)

theorem exact_degree (hd : 4 ≤ D) : MaxDegree (graph P hn) D :=
  ⟨bounded P hn hd,_,centre_degree P hn hd (Equiv.refl _)⟩

def atPos (p : Perm n) (i : ℕ) := X (p,index n i)

theorem consecutive (p : Perm n) (i : ℕ) (hi : i+1 < n) :
    (graph P hn).adj (atPos p i) (atPos p (i+1)) :=
  ⟨rfl,Or.inl (by simp [along,index]; omega)⟩

theorem spoke (p : Perm n) (i : ℕ) (hi : index n i ∈ P.S) :
    (graph P hn).adj (X (p,Fin.last n)) (atPos p i) :=
  ⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,hi⟩))⟩

theorem isBlock (p : Perm n) : Block (graph P hn) alpha beta (atPos p) (n-1)
    (X (p,Fin.last n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    simp [atPos,X,index,Fin.ext_iff]; omega
  · intro i hi
    refine ⟨consecutive P hn p i (by omega),?_⟩
    change p (finRotate _ (index n i)) = p (index n (i+1))
    rw [next_idx (by omega)]
  · obtain ⟨i,hi,h,e⟩ := P.covers n le_rfl
    rw [show n-1 = i by omega]
    exact (graph P hn).symm (spoke P hn p i h)
  · change p (finRotate _ (index n (n-1))) = p (Fin.last n)
    rw [next_idx (by omega),Nat.sub_add_cancel hn]
    exact congrArg p (by simp [index,Fin.ext_iff])
  · obtain ⟨i,hi,h,e⟩ := P.covers 0 (Nat.zero_le _)
    rw [show 0 = i by omega]
    exact spoke P hn p i h
  · change p (finRotate _ (Fin.last n)) = p (index n 0)
    rw [finRotate_last]
    exact congrArg p (by simp [index])
  intro d
  obtain ⟨j,rfl⟩ := p.surjective d
  obtain ⟨i,hi,h,e⟩ := P.covers j.val (by omega)
  refine ⟨i,by omega,spoke P hn p i h,?_⟩
  change p (index n i) = p j ∨ p (finRotate _ (index n i)) = p j
  rw [next_idx hi]
  simp [index,Fin.ext_iff]
  omega

end Gadget
end Stability

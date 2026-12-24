import Stability.Main

/-! The remark following Theorem 1. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type}

def TriangleFree (G : Graph V) :=
  ∀ x y z, G.adj x y → G.adj y z → G.adj z x → False

def TwoDegenerate (G : Graph V) :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, (S.filter (G.adj x)).card ≤ 2

namespace Gadget
variable {n D : ℕ} (P : Spokes n D) (hn : 1 ≤ n)

def rank : Vertex n → ℕ
  | (Layer.y,_) => 0
  | (Layer.z,_) => 1
  | (Layer.x,s) => 2 + s.2.val

/-- Eliminate y, then z, then the path in order, and finally w. -/
theorem degenerate : TwoDegenerate (graph P hn) := by
  intro S hs
  obtain ⟨v,hv,mn⟩ := exists_min_image S rank hs
  refine ⟨v,hv,?_⟩
  rw [show S.filter ((graph P hn).adj v) = (graph P hn).nb v ∩ S by
    ext; simp [and_comm]]
  rcases v with ⟨_|_|_,p,i⟩
  · have sub : (graph P hn).nb (X (p,i)) ∩ S ⊆
        {X (p,index n (i.val+1)), X (p,Fin.last n)} := by
      intro u hu
      obtain ⟨e,hs⟩ := mem_inter.mp hu
      have h := mn u hs
      rcases u with ⟨_|_|_,q,j⟩ <;> simp only [Graph.mem,graph,X,edges] at e
      · obtain ⟨rfl,e⟩ := e
        have l (k) (hk : k ∈ P.S) := P.below _ hk
        simp only [rank] at h
        simp [link,along,Fin.ext_iff] at e
        simp [X,index,Fin.ext_iff]
        by_cases ij : j ∈ P.S
        · have := l j ij; omega
        omega
      simp [rank] at h
    exact (card_le_card sub).trans card_le_two
  · apply (card_le_card inter_subset_left).trans
    change ((graph P hn).nb (Y (p,i))).card ≤ 2
    rw [y_nb]; exact card_le_two
  have sub : (graph P hn).nb (Z (p,i)) ∩ S ⊆ {Z (flip (p,i)), Z (alt (p,i))} := by
    intro u hu
    obtain ⟨e,h⟩ := mem_inter.mp hu
    rw [z_nb] at e
    rcases mem_insert.mp e with rfl|e
    · have := mn _ h
      simp [rank,Y] at this
    exact e
  exact (card_le_card sub).trans card_le_two

theorem no_link_triangle (even : EvenSpokes P) (i j k : I n)
    (a : link P i j) (b : link P j k) (c : link P k i) : False := by
  have form (x y : I n) (e : link P x y) :
      (x.val+1 = y.val ∧ y.val < n) ∨ (y.val+1 = x.val ∧ x.val < n) ∨
      (x.val = n ∧ y.val < n ∧ y.val % 2 = 0) ∨
      (y.val = n ∧ x.val < n ∧ x.val % 2 = 0) := by
    rcases e with h|h|⟨rfl,h⟩|⟨rfl,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨rfl,P.below _ h,even _ h⟩))
    exact .inr (.inr (.inr ⟨rfl,P.below _ h,even _ h⟩))
  have a' := form _ _ a
  have b' := form _ _ b
  have c' := form _ _ c
  omega

theorem triangle_free (even : EvenSpokes P) : TriangleFree (graph P hn) := by
  rintro ⟨_|_|_,s⟩ ⟨_|_|_,t⟩ ⟨_|_|_,u⟩ a b c <;>
    simp only [graph,edges] at a b c
  · exact no_link_triangle P even _ _ _ a.2 b.2 c.2
  · subst t; subst u; exact link_ne P a.2 rfl
  · subst s; subst t; exact link_ne P c.2 rfl
  · subst t; subst u; exact link_ne P b.2 rfl
  · subst t; subst u; exact (graph P hn).loop (Z s) b
  · subst t; subst u; exact (graph P hn).loop (Z s) c
  · subst t; subst u; exact (graph P hn).loop (Z s) a
  have e := reverse_label hn c
  rw [reverse_label hn b,reverse_label hn a] at e
  exact neq hn s (congrArg Prod.fst e)

end Gadget

def sparseClass (D : ℕ) : Class := fun G =>
  MaxDegree G D ∧ TriangleFree G ∧ TwoDegenerate G

/-- The remark after Theorem 1. -/
theorem sparse_threshold (D : ℕ) (hd : 4 ≤ D) :
    classThreshold (sparseClass D) = 2*D-1 := by
  let n := 2*D-3
  have e : n+1 = 2*D-2 := by unfold n; omega
  have hn : 1 ≤ n := by omega
  obtain ⟨P,even⟩ := Gadget.spokes (n := n) (D := D) (by omega) (by omega)
  specialize even e
  let H := Gadget.graph P hn
  obtain ⟨a,b⟩ := Gadget.proper P hn
  have h : Hard H (n+1) 1 :=
    ⟨_,_,a,b,fun _ p => by simpa using Gadget.lemma5 P hn p⟩
  have deg := Gadget.exact_degree P hn hd
  have pe := perfect_mu H (Gadget.perfect P hn)
  have gt := threshold_gt (h.gt (r := Fintype.card (Gadget.Vertex n) + mu H) (by omega)).ne.symm
  have eq : threshold H = cutoff D := le_antisymm (threshold_le deg.1) (by unfold cutoff; omega)
  have m : sparseClass D H := ⟨deg,Gadget.triangle_free P hn even,Gadget.degenerate P hn⟩
  rw [sharp (sparseClass D) (fun _ h => h.1.1) m eq]
  unfold cutoff
  omega

end Stability

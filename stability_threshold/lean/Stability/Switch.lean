import Stability.Swap

/-! The three-edge switch in the complete component of Section 2. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V}

namespace Matching
variable {D k : ℕ} {S : Finset V} (M : Matching G univ)

def fan (x y : V) := G.adj x y ∧ G.adj x (M.f y)

theorem triple (bd : Bounded G D) (hk : cutoff D ≤ k) (ns : S.Nonempty)
    (cl : Closed M.swapG S) (sat : ∀ x ∈ S, (M.swapG.nb x).card = k)
    (complete : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → M.swapG.adj x y) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, M.fan x y ∧ M.fan (M.f x) z ∧ M.fan y z := by
  have info (x) (hx : x ∈ S) := (M.size_info bd hk x).2 (sat _ hx)
  have mv (x) (hx : x ∈ S) := (info _ hx).1
  have mate (x) (hx : x ∈ S) := cl x hx _ (M.pair (mv _ hx))
  have cross (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : M.f x ≠ y) :
      G.adj x (M.f y) ∨ G.adj (M.f x) y := by
    rcases complete x hx _ (mate y hy) (fun e => ne (by rw [e,M.inv])) with h|⟨_,_,h⟩
    · exact .inl h
    exact .inr (by rwa [M.inv] at h)
  have star (x) (hx : x ∈ S) (y) (hy : y ∈ S) (n : x ≠ y) (m : M.f x ≠ y) :
      M.fan x y ∨ M.fan (M.f x) y ∨ M.fan y x ∨ M.fan (M.f y) x := by
    rcases complete x hx y hy n with e|⟨_,_,e⟩ <;> rcases cross x hx y hy m with f|f
    · exact .inl ⟨e,f⟩
    · exact .inr (.inr (.inl ⟨G.symm e,G.symm f⟩))
    · exact .inr (.inr (.inr ⟨G.symm f,G.symm e⟩))
    exact .inr (.inl ⟨f,e⟩)
  have first : ∃ x ∈ S, ∃ y ∈ S, M.fan x y := by
    obtain ⟨x,hx⟩ := ns
    have more : 1 < (M.swapG.nb x).card := by
      rw [sat _ hx]
      exact lt_of_lt_of_le (by omega : 1 < D+2) ((le_max_left _ _).trans hk)
    obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
      (show ({M.f x} : Finset V).card < (M.swapG.nb x).card by simpa)
    have e := M.swapG.mem.mp hy
    have cy := cl _ hx _ e
    rcases star x hx y cy (M.swapG.ne e) (Ne.symm (mt mem_singleton.mpr ny)) with h|h|h|h
    · exact ⟨_,hx,_,cy,h⟩
    · exact ⟨_,mate _ hx,_,cy,h⟩
    · exact ⟨_,cy,_,hx,h⟩
    exact ⟨_,mate _ cy,_,hx,h⟩
  obtain ⟨x,hx,y,hy,f⟩ := first
  have hX := mate x hx
  have ny : M.f x ≠ y := by
    intro e
    exact G.ne f.2 (by rw [← e,M.inv])
  have no : ¬G.adj (M.f x) y := fun e => G.ne f.1 (by
    have h := (info _ hx).2.2 _ f.2 (by rwa [M.inv])
    exact M.inj h.symm)
  let A := (G.nb x).erase (M.f x)
  let B := (G.nb (M.f x)).erase x
  have edge := M.edge x (mv _ hx)
  have eq : A.card = B.card := by
    unfold A B
    rw [card_erase_of_mem (G.mem.mpr edge),card_erase_of_mem (G.mem.mpr (G.symm edge)),
      (info _ hx).2.1,(info _ hX).2.1]
  have miss : ¬B ⊆ A := by
    intro h
    have e := eq_of_subset_of_card_le h eq.le
    have g : y ∈ A := mem_erase.mpr ⟨ny.symm,G.mem.mpr f.1⟩
    rw [← e] at g
    exact no (G.mem.mp (mem_erase.mp g).2)
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp miss
  obtain ⟨zx,ez⟩ := mem_erase.mp hz
  have g := G.mem.mp ez
  have cz := cl _ hX _ (M.orig g)
  have ng : ¬G.adj x z := fun e => hz' (mem_erase.mpr ⟨(G.ne g).symm,G.mem.mpr e⟩)
  have F : M.fan (M.f x) z := ⟨g,by
    rcases complete _ hx _ cz zx.symm with h|h
    · contradiction
    exact h.2.2⟩
  have yz : y ≠ z := by rintro rfl; contradiction
  have yz' : M.f y ≠ z := by intro e; exact ng (e ▸ f.2)
  have flip (u v) (a : M.fan u v) : M.fan u (M.f v) := ⟨a.2,by rw [M.inv]; exact a.1⟩
  rcases star y hy z cz yz yz' with h|h|h|h
  · exact ⟨x,hx,y,hy,z,cz,f,F,h⟩
  · exact ⟨x,hx,_,mate _ hy,z,cz,flip _ _ f,F,h⟩
  · exact ⟨_,hX,z,cz,y,hy,F,by rw [M.inv]; exact f,h⟩
  exact ⟨_,hX,_,mate _ cz,y,hy,flip _ _ F,by rw [M.inv]; exact f,h⟩

/-- Replace xx', yy', zz' by xy', x'z, yz'. The old edges yz and x'z'
are mirror images for the new matching. -/
theorem switch (x X y Y z Z : V) (px : M.f x = X) (py : M.f y = Y) (pz : M.f z = Z)
    (hx : x ≠ X) (hy : y ≠ Y) (hz : z ≠ Z)
    (a : G.adj x y) (b : G.adj x Y) (c : G.adj X z) (d : G.adj X Z)
    (e : G.adj y z) (f : G.adj y Z) :
    ∃ N : Matching G univ, N.supp = M.supp ∧
      (∀ u, u ≠ x → u ≠ X → u ≠ y → u ≠ Y → u ≠ z → u ≠ Z → N.f u = M.f u) ∧
      N.f y = Z ∧ N.f z = X := by
  have pX : M.f X = x := px ▸ M.inv x
  have pY : M.f Y = y := py ▸ M.inv y
  have pZ : M.f Z = z := pz ▸ M.inv z
  have n1 := G.ne a
  have n2 := G.ne b
  have n3 := G.ne c
  have n4 := G.ne d
  have n5 := G.ne e
  have n6 := G.ne f
  let g (u : V) := if u = x then Y else if u = Y then x else
    if u = X then z else if u = z then X else if u = y then Z else if u = Z then y else M.f u
  have aux (u) : g (g u) = u ∧ (g u ≠ u → G.adj u (g u)) ∧ (g u = u ↔ M.f u = u) := by
    have := M.inv u
    have := M.edge u
    have := G.symm b
    have := G.symm c
    have := G.symm f
    unfold g
    grind (splits := 25)
  let N : Matching G univ := ⟨g,fun u => (aux u).1,fun u => (aux u).2.1,fun u _ => mem_univ u⟩
  refine ⟨N,?_,?_,?_,?_⟩
  · ext u
    exact N.mem.trans ((not_congr (aux u).2.2).trans M.mem.symm)
  · intro u h1 h2 h3 h4 h5 h6
    simp [N,g,h1,h2,h3,h4,h5,h6]
  · change g y = Z; unfold g; grind
  · change g z = X; unfold g; grind

end Matching
end Stability

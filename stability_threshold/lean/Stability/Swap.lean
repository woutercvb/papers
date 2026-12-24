import Stability.Critical

/-! Section 2. Symmetry of the swap graph permits a short direct proof
of the special case of Brooks' theorem used here. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V} {D k : ℕ} {S : Finset V}

namespace Matching
variable (M : Matching G univ)

def swapG : Graph V where
  adj x y := G.adj x y ∨ (M.f x ≠ x ∧ M.f y ≠ y ∧ G.adj (M.f x) (M.f y))
  symm := by
    rintro x y (h|⟨a,b,c⟩)
    · exact .inl (G.symm h)
    exact .inr ⟨b,a,G.symm c⟩
  loop x := by simp [G.loop]

theorem orig {x y} (h : G.adj x y) : M.swapG.adj x y := Or.inl h
theorem pair {x} (h : M.f x ≠ x) : M.swapG.adj x (M.f x) := M.orig (M.edge x h)

theorem mirror {x y} (hx : M.f x ≠ x) (hy : M.f y ≠ y)
    (e : M.swapG.adj x y) : M.swapG.adj (M.f x) (M.f y) := by
  rcases e with e|⟨_,_,e⟩
  · exact Or.inr ⟨M.moved hx,M.moved hy,by rwa [M.inv,M.inv]⟩
  exact M.orig e

def mirrored (x : V) := (G.nb (M.f x)).image M.f

theorem size_info (bd : Bounded G D) (hk : cutoff D ≤ k) (x : V) :
    (M.swapG.nb x).card ≤ k ∧ ((M.swapG.nb x).card = k →
      M.f x ≠ x ∧ (G.nb x).card = D ∧
      ∀ y, G.adj x y → G.adj (M.f x) (M.f y) → y = M.f x) := by
  have l := (le_max_left _ _).trans hk
  have r := (le_max_right _ _).trans hk
  have h := bd x
  have h' := bd (M.f x)
  by_cases f : M.f x = x
  · have eq : M.swapG.nb x = G.nb x := by ext; simp [swapG,f]
    rw [eq]; omega
  let A := G.nb x
  let B := M.mirrored x
  have b : B.card ≤ D := card_image_le.trans h'
  have incl : M.swapG.nb x ⊆ A ∪ B := by
    intro y hy
    rcases M.swapG.mem.mp hy with e|⟨_,_,e⟩
    · exact mem_union_left _ (G.mem.mpr e)
    exact mem_union_right _ (mem_image.mpr ⟨M.f y,G.mem.mpr e,M.inv y⟩)
  have both : M.f x ∈ A ∩ B := mem_inter.mpr ⟨G.mem.mpr (M.edge _ f),
    mem_image_of_mem _ (G.mem.mpr (G.symm (M.edge _ f)))⟩
  have t := card_pos.mpr ⟨_,both⟩
  have u := card_union_add_card_inter A B
  have z := card_le_card incl
  change A.card ≤ D at h
  refine ⟨by omega,fun he => ⟨f,show A.card = D by omega,?_⟩⟩
  intro y ey my
  exact card_le_one.mp (show (A ∩ B).card ≤ 1 by omega) y
    (mem_inter.mpr ⟨G.mem.mpr ey,mem_image.mpr ⟨_,G.mem.mpr my,M.inv _⟩⟩) _ both

/-- Precolour two nonadjacent vertices alike. Any failure to extend
leaves a nonempty piece attached to the pair, avoiding common neighbours. -/
theorem obstruction [NeZero k] (bd : Bounded M.swapG k)
    (bad : ¬∃ a : V → Fin k, ColOn M.swapG S a)
    (minS : ∀ T : Finset V, T.Nonempty → T ⊆ S → Closed M.swapG T → S ⊆ T)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (no : ¬M.swapG.adj x y) :
    ∃ T : Finset V, T ⊆ S ∧ x ∉ T ∧ y ∉ T ∧
      (∀ u ∈ T, ∀ z, M.swapG.adj u z → z ∈ T ∨ z = x ∨ z = y) ∧
      (∀ u ∈ T, M.swapG.adj u x → M.swapG.adj u y → False) ∧
      ∃ u ∈ T, M.swapG.adj u x ∨ M.swapG.adj u y := by
  have ind : ∀ u ∈ ({x,y} : Finset V), ∀ z ∈ ({x,y} : Finset V), ¬M.swapG.adj u z := by
    have := mt (@M.swapG.symm y x) no
    simp [M.swapG.loop,no,this]
  obtain ⟨T,nt,sub,_,_,h⟩ := critical _ k bd {x,y} S (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩) ind bad
  have st := sub.trans sdiff_subset
  have ex : x ∉ T := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
  have ey : y ∉ T := fun h => (mem_sdiff.mp (sub h)).2 (by simp)
  have cl (u) (hu : u ∈ T) (z) (e : M.swapG.adj u z) : z ∈ T ∨ z = x ∨ z = y := by
    simpa using (h _ hu).2.1 z e
  refine ⟨T,st,ex,ey,cl,fun u hu a b =>
    ne ((h _ hu).2.2 x (by simp) y (by simp) a b),?_⟩
  by_contra! e
  exact ex (minS T nt st (fun u hu z g => (cl u hu z g).resolve_right (by
    rintro (rfl|rfl) <;> grind)) hx)

/-- The only possible obstruction is a complete saturated component. -/
theorem brooks [NeZero k] (bd : Bounded G D) (hk : cutoff D ≤ k)
    (bad : ¬∃ a : V → Fin k, ColOn M.swapG univ a) :
    ∃ S : Finset V, S.Nonempty ∧ Closed M.swapG S ∧
      (∀ x ∈ S, (M.swapG.nb x).card = k) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → M.swapG.adj x y := by
  let H := M.swapG
  have lim : Bounded H k := fun x => (M.size_info bd hk x).1
  obtain ⟨S,ns,cl,sat,no,minS⟩ := minimal_closed H k lim bad
  have mv (x) (hx : x ∈ S) := ((M.size_info bd hk x).2 (sat _ hx)).1
  have pair (x) (hx : x ∈ S) := M.pair (mv x hx)
  have mate (x) (hx : x ∈ S) := cl x hx _ (pair _ hx)
  have mir (x) (hx : x ∈ S) (y) (hy : y ∈ S) := M.mirror (mv _ hx) (mv _ hy)
  -- A pair of parallel cross-edges gives two common neighbours.
  have twin (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : H.adj x y) (ne : M.f x ≠ y) :
      H.adj (M.f x) y := by
    by_contra he
    obtain ⟨T,st,nx,ny,ct,avoid,u,hu,hit⟩ := M.obstruction lim no minS (mate _ hx) hy ne he
    have ex : x ∉ T := fun h => avoid x h (pair _ hx) e
    have ey : M.f y ∉ T := fun h => avoid _ h (H.symm (mir _ hx _ hy e)) (H.symm (pair _ hy))
    have me : M.f u ∈ T := (ct _ hu _ (pair _ (st hu))).resolve_right (by
      rintro (g|g)
      · exact ex ((M.inj g) ▸ hu)
      exact ey (by rw [← g,M.inv]; exact hu))
    -- A boundary edge from u reflects to one from its mate to x or y'.
    have miss (w) (edge : H.adj (M.f u) w) (notT : w ∉ T) (a : w ≠ M.f x) (b : w ≠ y) :
        False := by
      exact ((ct _ me _ edge).resolve_left notT).elim a b
    rcases hit with h|h
    · have a := mir u (st hu) _ (mate _ hx) h
      rw [M.inv] at a
      exact miss x a ex (mv _ hx).symm (H.ne e)
    exact miss _ (mir u (st hu) y hy h) ey (M.inj.ne (H.ne e).symm) (mv y hy)
  -- Now partners are twins. Two vertices at distance two can share a colour.
  have tri (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ S)
      (a : H.adj x y) (b : H.adj y z) (ne : x ≠ z) : H.adj x z := by
    by_contra he
    obtain ⟨T,st,nx,nz,ct,avoid,u,hu,hit⟩ := M.obstruction lim no minS hx hz ne he
    have ey : y ∉ T := fun h => avoid y h (H.symm a) b
    -- Whichever endpoint u touches, its twin lies in T. The common
    -- neighbour y must then lie in T as well, a contradiction.
    have away (w) (hw : w ∈ S) (e : H.adj w y)
        (wf : w = x ∨ w = z) (g : H.adj u w) : False := by
      have out : M.f w ≠ x ∧ M.f w ≠ z := by
        have pairW := pair w hw
        have := mv w hw
        have rev := H.symm pairW
        grind
      have inside : M.f w ∈ T := by
        by_cases f : M.f w = u
        · rwa [f]
        have adj := H.symm (twin w hw u (st hu) (H.symm g) f)
        exact (ct _ hu _ adj).resolve_right (not_or.mpr out)
      have neq : M.f w ≠ y := by rintro rfl; contradiction
      have := ct _ inside _ (twin w hw y hy e neq)
      have := H.ne a
      have := H.ne b
      grind
    exact hit.elim (away x hx a (.inl rfl)) (away z hz (H.symm b) (.inr rfl))
  refine ⟨S,ns,cl,sat,?_⟩
  intro x hx y hy ne
  let U := insert x (H.nb x)
  have hU : U ⊆ S := insert_subset_iff.mpr ⟨hx,fun v h => cl _ hx v (H.mem.mp h)⟩
  have cU : Closed H U := by
    intro v hv w e
    rcases mem_insert.mp hv with rfl|g
    · exact mem_insert_of_mem (H.mem.mpr e)
    by_cases q : x = w
    · simp [U,q]
    exact mem_insert_of_mem (H.mem.mpr (tri _ hx v (hU hv) _ (cl _ (hU hv) _ e) (H.mem.mp g) e q))
  exact H.mem.mp ((mem_insert.mp (minS U ⟨x,mem_insert_self _ _⟩ hU cU hy)).resolve_left ne.symm)
end Matching
end Stability

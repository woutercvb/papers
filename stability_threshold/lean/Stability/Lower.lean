import Stability.Switch
import Stability.Walk

open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V} {D k : ℕ}

namespace Matching
/-- Minimise the number of saturated swap-graph vertices while keeping
the support of a maximum matching. The switch strictly improves this count. -/
theorem colourable [NeZero k] (bd : Bounded G D) (hk : cutoff D ≤ k) :
    ∃ (M : Matching G univ) (a : V → Fin k),
      M.supp = (best G).supp ∧ ColOn M.swapG univ a := by
  let A := univ.filter (fun M : Matching G univ => M.supp = (best G).supp)
  let sat (M : Matching G univ) := univ.filter (fun v => (M.swapG.nb v).card = k)
  obtain ⟨M,hm,low⟩ := exists_min_image A (fun M => (sat M).card)
    ⟨best G,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have ms := (mem_filter.mp hm).2
  by_cases ok : ∃ a : V → Fin k, ColOn M.swapG univ a
  · obtain ⟨a,h⟩ := ok
    exact ⟨M,a,ms,h⟩
  obtain ⟨S,ns,cl,full,complete⟩ := M.brooks bd hk ok
  obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := M.triple bd hk ns cl full complete
  have mv (u) (hu : u ∈ S) := ((M.size_info bd hk u).2 (full _ hu)).1
  have mate (u) (hu : u ∈ S) := cl u hu _ (M.pair (mv _ hu))
  obtain ⟨N,eq,rest,ey,ez⟩ := M.switch x _ y _ z _ rfl rfl rfl
    (mv x hx).symm (mv y hy).symm (mv z hz).symm p.1 p.2 q.1 q.2 r.1 r.2
  have le := low N (mem_filter.mpr ⟨mem_univ _,eq.trans ms⟩)
  have out (u) (hu : u ∉ S) : N.f u = M.f u := by
    have := mate _ hx
    have := mate _ hy
    have := mate _ hz
    apply rest <;> grind
  have keep (u) (hu : u ∈ S) : N.f u ∈ S := by
    by_cases h : N.f u = u
    · rwa [h]
    exact cl _ hu _ (M.orig (N.edge u h))
  have sub : sat N ⊆ sat M := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases g : u ∈ S
    · exact full u g
    have ng : N.f u ∉ S := by
      intro h
      have := keep _ h
      rw [N.inv] at this; exact g this
    have incl : N.swapG.nb u ⊆ M.swapG.nb u := by
      intro v hv
      apply M.swapG.mem.mpr
      rcases N.swapG.mem.mp hv with e|⟨a,b,c⟩
      · exact M.orig e
      have hn : v ∉ S := fun h => ng (cl _ (keep _ h) _ (M.orig (G.symm c)))
      rw [out u g] at a c
      rw [out v hn] at b c
      exact Or.inr ⟨a,b,c⟩
    exact le_antisymm (M.size_info bd hk u).1
      ((mem_filter.mp hu).2.symm.le.trans (card_le_card incl))
  have eqSat := eq_of_subset_of_card_le sub le
  have sy : y ∈ sat N := by rw [eqSat]; exact mem_filter.mpr ⟨mem_univ _,full y hy⟩
  have e := ((N.size_info bd hk y).2 (mem_filter.mp sy).2).2.2 z r.1
    (by rw [ey,ez]; exact G.symm q.2)
  exact (mv z hz (by rw [ey] at e; exact e.symm)).elim

/-- Swap matched colours and extend to unmatched vertices one at a time. -/
theorem extend (M : Matching G univ) (bd : Bounded G D) (hk : cutoff D ≤ k)
    {a : V → Fin k} (ca : ColOn M.swapG univ a) (T : Finset V) :
    ∃ b, Swaps M a b ∧ (∀ x ∈ T ∪ M.supp, a x ≠ b x) ∧ ColOn G (T ∪ M.supp) b := by
  induction T using Finset.induction_on with
  | empty =>
    rw [empty_union]
    refine ⟨a ∘ M.f,fun _ _ => rfl,fun x hx =>
      ca _ (mem_univ _) _ (mem_univ _) (M.pair (M.mem.mp hx)),?_⟩
    intro x hx y hy e
    exact ca _ (mem_univ _) _ (mem_univ _) (M.mirror (M.mem.mp hx) (M.mem.mp hy) (M.orig e))
  | @insert v T hn ih =>
    rw [insert_union]
    by_cases h : v ∈ M.supp
    · rwa [insert_eq_of_mem (mem_union_right T h)]
    obtain ⟨b,sw,diff,col⟩ := ih
    obtain ⟨d,_,ne,free⟩ := fresh (G := G) b v (a v) (univ : Finset (Fin k)) (by
      have := bd v
      have := (le_max_left _ _).trans hk
      simp only [card_univ,Fintype.card_fin]; omega)
    refine ⟨fun x => if x = v then d else b x,?_,?_,?_⟩
    · intro x hx
      have ne : x ≠ v := by rintro rfl; exact h (M.mem.mpr hx)
      simpa [ne] using sw x hx
    · intro x hx
      dsimp only
      split
      next ex => subst x; exact ne.symm
      next ex => exact diff _ ((mem_insert.mp hx).resolve_left ex)
    exact col.paint (fun y _ => free y)
end Matching

/-- Lemma 3. -/
theorem lemma3 (bd : Bounded G D) (hk : cutoff D ≤ k) :
    ∃ a b, Good G (palette V k) a ∧ Good G (palette V k) b ∧
      ∀ m, Walk G (palette V k) a b m → Fintype.card V + mu G ≤ ∑ v, m v := by
  have l := (le_max_left _ _).trans hk
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨M,a,eq,h⟩ := Matching.colourable bd hk
  obtain ⟨b,sw,diff,col⟩ := M.extend bd hk h univ
  rw [union_eq_left.mpr (subset_univ _)] at diff col
  refine ⟨a,b,⟨fun _ => mem_univ _,fun _ _ e => h _ (mem_univ _) _ (mem_univ _) (M.orig e)⟩,
    ⟨fun _ => mem_univ _,fun _ _ e => col _ (mem_univ _) _ (mem_univ _) e⟩,?_⟩
  intro m p
  have lo := lower_count M p sw (fun v => diff v (mem_univ _))
  rw [eq,mu_spec] at lo
  omega

end Stability

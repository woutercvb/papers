import Stability.Process

/-! Lemma 4. We keep fixed vertices in the ambient graph. Their colours
remain forbidden automatically by properness, implementing list deletion. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b : V → C} {v : V}

def Progress (G : Graph V) (L : Lists V C) (a b : V → C) :=
  ∃ (S : Finset V) (M : Matching G S) (z t : V → C) (r : ℕ),
    S.Nonempty ∧ (∀ x ∈ S, a x ≠ b x) ∧ Meet G L a b z t r ∧
    2*r ≤ 2*S.card + M.supp.card ∧ (∀ x ∈ S, z x = t x) ∧
    ∀ x, a x = b x → z x = t x

theorem large_component (size : Large G L) (ha : Good G L a) (hb : Good G L b)
    (many : Many G a v (b v)) : Progress G L a b := by
  let d := b v
  let A := univ.filter (OnSide a b d)
  have memA (x) : x ∈ A ↔ OnSide a b d x := by simp [A]
  have bip (x) (hx : x ∈ A) (y) (hy : y ∈ A) (e : G.adj x y) :
      (a x = d ↔ ¬a y = d) ∧ a x ≠ b x := by
    have := (memA _).mp hx
    have := (memA _).mp hy
    have := ha.2 e
    have := hb.2 e
    unfold OnSide at *
    grind
  have hv : v ∈ A := (memA v).mpr (.inr rfl)
  have hh : Hub G A v := by
    obtain ⟨x,y,hx,hy,ex,ey,ne⟩ := many
    exact ⟨x,(memA x).mpr (.inl ex),y,(memA y).mpr (.inl ey),hx,hy,ne⟩
  -- Take the union of all nontrivial components with at least three vertices.
  let S := A.filter (fun x => Hub G A x ∨ ∃ y ∈ A, G.adj x y ∧ Hub G A y)
  have sa : S ⊆ A := filter_subset _ _
  have enlarge (x) (hx : x ∈ A) (h : Hub G A x) : Hub G S x := by
    obtain ⟨y,hy,z,hz,e,f,n⟩ := show Hub G A x from h
    exact ⟨y,mem_filter.mpr ⟨hy,.inr ⟨x,hx,G.symm e,h⟩⟩,
      z,mem_filter.mpr ⟨hz,.inr ⟨x,hx,G.symm f,h⟩⟩,e,f,n⟩
  have hs (x) (hx : x ∈ S) : Hub G S x ∨ ∃ y ∈ S, G.adj x y ∧ Hub G S y := by
    rcases (mem_filter.mp hx).2 with h|⟨y,hy,e,h⟩
    · exact .inl (enlarge _ (sa hx) h)
    exact .inr ⟨y,mem_filter.mpr ⟨hy,.inl h⟩,e,enlarge _ hy h⟩
  have closed (x) (hx : x ∈ S) (y) (hy : y ∈ A) (e : G.adj x y) : y ∈ S := by
    by_cases h : Hub G A x
    · exact mem_filter.mpr ⟨hy,.inr ⟨x,sa hx,G.symm e,h⟩⟩
    obtain ⟨z,hz,f,u⟩ := (mem_filter.mp hx).2.resolve_left h
    have : y = z := by by_contra ne; exact h ⟨y,hy,z,hz,e,f,ne⟩
    exact this.symm ▸ (show z ∈ S from mem_filter.mpr ⟨hz,.inl u⟩)
  have side (x) (hx : x ∈ S) : OnSide a b d x ∧ a x ≠ b x := by
    have ex : ∃ y ∈ S, G.adj x y := by
      rcases hs _ hx with ⟨y,h,_,_,e,_⟩|⟨y,h,e,_⟩ <;> exact ⟨y,h,e⟩
    obtain ⟨y,hy,e⟩ := ex
    exact ⟨(memA _).mp (sa hx),(bip _ (sa hx) _ (sa hy) e).2⟩
  obtain ⟨W,cov,minW,hub,priv⟩ := cover_exists G S hs
  obtain ⟨M,hm⟩ := konig cov minW (fun x => a x = d)
    (fun x hx y hy e => (bip x (sa hx) y (sa hy) e).1)
  obtain ⟨z,t,p,hfix,done,keep⟩ := process size ha hb side cov.1 hub priv W (Subset.refl _)
  let R := S \ W
  have rs (x) (hx : x ∈ R) : OnSide z t d x := by
    obtain ⟨u,l⟩ := keep _ (mem_sdiff.mp hx).2
    exact ((side _ (mem_sdiff.mp hx).1).1).imp u.mpr l.mpr
  have clean (x) (hx : x ∈ R) (y) (e : G.adj x y) : ¬OnSide z t d y := by
    intro o
    by_cases hy : y ∈ W
    · obtain ⟨u,g⟩ := done y hy
      exact o.elim g (fun h => g (u.trans h))
    obtain ⟨u,l⟩ := keep y hy
    have h := (memA y).mpr (o.imp u.mp l.mp)
    obtain ⟨sx,wx⟩ := mem_sdiff.mp hx
    exact (cov.2 x sx y (closed x sx y h e) e).elim wx hy
  obtain ⟨Z,B,q,f,g,_⟩ := finish_side p.1 p.2.1 rs clean R (Subset.refl _)
  refine ⟨S,M,Z,B,_,⟨v,mem_filter.mpr ⟨hv,.inl hh⟩⟩,fun x hx => (side x hx).2,
    p.trans q,?_,?_,fun x h => f x (hfix x h)⟩
  · have : R.card = S.card - W.card := card_sdiff_of_subset cov.1
    have := card_le_card cov.1
    omega
  · intro x hx
    by_cases hw : x ∈ W
    · exact f x (done _ hw).1
    exact g x (mem_sdiff.mpr ⟨hx,hw⟩)

theorem advance (size : Large G L) (ha : Good G L a) (hb : Good G L b) (ne : a ≠ b) :
    Progress G L a b := by
  by_cases direct : ∃ x, a x ≠ b x ∧ Free G a x (b x)
  · obtain ⟨x,diff,f⟩ := direct
    obtain ⟨z,hz,p,e,k⟩ := paint ha x _ (hb.1 x) f
    refine ⟨{x},.empty _ _,z,b,1,singleton_nonempty _,by simpa,Meet.left hz hb p,
      by simp,by simpa,?_⟩
    intro y h
    rw [k y (by rintro rfl; contradiction),h]
  by_cases big : ∃ x, Many G a x (b x)
  · obtain ⟨x,m⟩ := big
    exact large_component size ha hb m
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
  have ex : ¬Free G a u (b u) := fun h => direct ⟨u,hu,h⟩
  unfold Free at ex
  push_neg at ex
  obtain ⟨v,e,ev⟩ := ex
  have hv : a v ≠ b v := by rw [ev]; exact hb.2 e
  have small := not_exists.mp big
  obtain ⟨z,hz,p,f,k,keep⟩ := clear_one size ha hb v (small v)
  have free : Free G z u (b u) := by
    intro y hy g
    by_cases h : y = v
    · subst y; exact hb.2 e (g.symm.trans f)
    have t := (keep y h).mp (g.trans ev.symm)
    exact small u ⟨y,v,hy,e,t.trans ev,ev,h⟩
  obtain ⟨t,ht,q,g,l⟩ := paint hz u _ (hb.1 u) free
  let S : Finset V := {u,v}
  have uv := G.ne e
  have sub : ({u} : Finset V) ⊆ S := by simp [S]
  obtain ⟨M,hm⟩ := match_of_reps (G := G) sub (fun _ => v)
    (by intro x y _; exact Subtype.ext ((mem_singleton.mp x.property).trans (mem_singleton.mp y.property).symm))
    (by intro x; have h : x.val = u := mem_singleton.mp x.property
        simp [S,uv.symm,h,e])
  refine ⟨S,M,t,b,3,⟨u,by simp [S]⟩,?_,Meet.left ht hb (p.trans q),?_,?_,?_⟩
  · simp [S,hu,hv]
  · simp [S,uv] at hm ⊢; omega
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact g
    rw [mem_singleton.mp h,l v uv.symm,f]
  · intro x h
    rw [l _ (by rintro rfl; contradiction),k _ h]

theorem upper_aux (size : Large G L) (U : Finset V) (ha : Good G L a) (hb : Good G L b)
    (fix : ∀ x, x ∉ U → a x = b x) :
    ∃ (M : Matching G U) (r : ℕ), Within G L a b r ∧ 2*r ≤ 2*U.card + M.supp.card := by
  induction U using Finset.strongInductionOn generalizing a b with
  | _ U ih =>
    by_cases h : a = b
    · subst b; exact ⟨.empty _ _,0,Within.refl ha _,by simp⟩
    obtain ⟨S,M,z,t,r,ne,diff,p,bound,done,old⟩ := advance size ha hb h
    have sub : S ⊆ U := by
      intro x hx
      by_contra hn
      exact diff x hx (fix x hn)
    obtain ⟨N,l,q,le⟩ := ih _ (sdiff_ssubset sub ne) p.1 p.2.1 (by
      intro y hy
      by_cases ey : y ∈ S
      · exact done _ ey
      exact old y (fix _ (fun h => hy (mem_sdiff.mpr ⟨h,ey⟩))))
    obtain ⟨P,ep⟩ := M.join N disjoint_sdiff sub sdiff_subset
    obtain ⟨_,_,u,v,pu,pv,uv⟩ := p
    have := card_sdiff_add_card_eq_card sub
    exact ⟨P,_,(pu.trans q).trans pv.rev,by omega⟩

/-- Lemma 4, for arbitrary finite lists in any colour type. -/
theorem lemma4 (size : Large G L) (ha : Good G L a) (hb : Good G L b) :
    Within G L a b (Fintype.card V + mu G) := by
  obtain ⟨M,r,p,h⟩ := upper_aux size univ ha hb (by simp)
  have := optimal G M
  rw [card_univ] at h
  rw [mu_spec] at this
  exact p.mono (by omega)

end Stability

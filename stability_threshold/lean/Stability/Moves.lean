import Stability.Walk

/-! Local moves for list recolouring. A vertex already agreed on is never disturbed. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b : V → C} {v : V} {i j : ℕ}

def Large (G : Graph V) (L : Lists V C) := ∀ v, cutoff (G.nb v).card ≤ (L v).card

theorem paint (ha : Good G L a) (v : V) (d : C) (hd : d ∈ L v) (hf : Free G a v d) :
    ∃ a', Good G L a' ∧ Within G L a a' 1 ∧ a' v = d ∧ ∀ x, x ≠ v → a' x = a x := by
  let z x := if x = v then d else a x
  have good : Good G L z := by
    constructor
    · intro x
      by_cases h : x = v
      · simpa [z,h]
      simpa [z,h] using ha.1 x
    have col : ColOn G univ a := fun _ _ _ _ e => ha.2 e
    have h := col.paint (v := v) (d := d) (fun y _ => hf y)
    rw [insert_eq_of_mem (mem_univ _)] at h
    exact fun _ _ e => h _ (mem_univ _) _ (mem_univ _) e
  exact ⟨z,good,Within.one (v := v) ha good (by intros; simp_all [z]),
    by simp [z], by intros; simp_all [z]⟩

theorem spare (size : ∀ x, (G.nb x).card + 2 ≤ (L x).card) (ha : Good G L a) (v : V) :
    ∃ a', Good G L a' ∧ Within G L a a' 1 ∧ a' v ≠ a v ∧ ∀ x, x ≠ v → a' x = a x := by
  obtain ⟨d,hd,ne,free⟩ := fresh (G := G) a v (a v) (L v) (size v)
  obtain ⟨z,hz,p,e,f⟩ := paint ha v d hd free
  exact ⟨z,hz,p,by rw [e]; exact ne,f⟩

def Many (G : Graph V) (a : V → C) (v : V) (d : C) :=
  ∃ x y, G.adj v x ∧ G.adj v y ∧ a x = d ∧ a y = d ∧ x ≠ y

def blockers (G : Graph V) (a b : V → C) (v : V) :=
  (G.nb v).filter (fun x => a x = b v)

/-- Dislodge each blocker once, then give v its target colour. In Lemma 4
there is at most one blocker. The same move proves finiteness for k ≥ Δ+2. -/
theorem set_target (size : ∀ x, (G.nb x).card + 2 ≤ (L x).card)
    (ha : Good G L a) (hb : Good G L b) (v : V) :
    ∃ z, Good G L z ∧ Within G L a z ((blockers G a b v).card + 1) ∧ z v = b v ∧
      (∀ x, a x = b x → z x = b x) ∧ ∀ x, x ≠ v → (z x = a v ↔ a x = a v) := by
  let B := blockers G a b v
  have mem (x) : x ∈ B ↔ G.adj v x ∧ a x = b v := by simp [B,blockers]
  have clear (T : Finset V) (ht : T ⊆ B) :
      ∃ t, Good G L t ∧ Within G L a t T.card ∧
        (∀ x ∈ T, t x ≠ b v) ∧ ∀ x ∉ T, t x = a x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨a,ha,Within.refl ha _,by simp,by simp⟩
    | @insert x T hx ih =>
      obtain ⟨bx,sub⟩ := insert_subset_iff.mp ht
      obtain ⟨t,good,p,done,unchanged⟩ := ih sub
      obtain ⟨u,hu,q,ne,keep⟩ := spare size good x
      rw [card_insert_of_notMem hx]
      have old := (unchanged x hx).trans ((mem x).mp bx).2
      refine ⟨u,hu,p.trans q,?_,?_⟩ <;> simp only [mem_insert] <;> grind
  obtain ⟨t,ht,p,done,unchanged⟩ := clear B (Subset.refl _)
  have free : Free G t v (b v) := by
    intro x e
    by_cases h : x ∈ B
    · exact done x h
    rw [unchanged x h]
    exact fun eq => h ((mem x).mpr ⟨e,eq⟩)
  obtain ⟨z,hz,q,e,keep⟩ := paint ht v _ (hb.1 v) free
  refine ⟨z,hz,p.trans q,e,?_,?_⟩
  · intro x eq
    by_cases h : x = v
    · rwa [h]
    have out : x ∉ B := by
      intro hx
      obtain ⟨adj,occ⟩ := (mem x).mp hx
      exact hb.2 adj (occ.symm.trans eq)
    rw [keep x h,unchanged x out,eq]
  intro x hx
  rw [keep x hx]
  by_cases h : x ∈ B
  · have adj := ((mem x).mp h).1
    have tv := unchanged v (by simp [mem,G.loop])
    exact iff_of_false (by rw [← tv]; exact (ht.2 adj).symm) (ha.2 adj).symm
  rw [unchanged x h]

theorem clear_one (size : Large G L) (ha : Good G L a) (hb : Good G L b)
    (v : V) (h : ¬Many G a v (b v)) :
    ∃ z, Good G L z ∧ Within G L a z 2 ∧ z v = b v ∧
      (∀ x, a x = b x → z x = b x) ∧ ∀ x, x ≠ v → (z x = a v ↔ a x = a v) := by
  have le : (blockers G a b v).card ≤ 1 := by
    simp only [card_le_one,blockers,mem_filter,Graph.mem]
    exact fun x hx y hy => Classical.byContradiction fun ne => h ⟨x,y,hx.1,hy.1,hx.2,hy.2,ne⟩
  obtain ⟨z,hz,p,rest⟩ := set_target (fun x => (le_max_left _ _).trans (size x)) ha hb v
  exact ⟨z,hz,p.mono (by omega),rest⟩

omit [Fintype V] in
theorem duplicate {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (hne : x ≠ y) (e : a x = a y) : (s.image a).card < s.card := by
  refine lt_of_le_of_ne card_image_le ?_
  intro h
  exact hne (card_image_iff.mp h hx hy e)

/-- The two repetitions may be in opposite neighbourhoods or across them. -/
theorem common_free (size : Large G L)
    (h : Many G a v (b v))
    (h2 : (∃ x, G.adj v x ∧ a x = b x) ∨ Many G b v (a v)) :
    ∃ d ∈ L v, Free G a v d ∧ Free G b v d := by
  let A := (G.nb v).image a
  let B := (G.nb v).image b
  obtain ⟨x,y,hx,hy,ex,ey,ne⟩ := h
  have la : A.card < (G.nb v).card :=
    duplicate (G.mem.mpr hx) (G.mem.mpr hy) ne (ex.trans ey.symm)
  have lb : B.card ≤ (G.nb v).card := card_image_le
  have ls := (le_max_right _ _).trans (size v)
  have hc := card_union_add_card_inter A B
  have lt : (A ∪ B).card < (L v).card := by
    rcases h2 with ⟨z,hz,ez⟩|⟨u,w,hu,hw,eu,ew,nn⟩
    · have hp : 0 < (A ∩ B).card := card_pos.mpr
        ⟨a z,mem_inter.mpr ⟨mem_image_of_mem _ (G.mem.mpr hz),
          mem_image.mpr ⟨z,G.mem.mpr hz,ez.symm⟩⟩⟩
      omega
    · have : B.card < (G.nb v).card :=
        duplicate (G.mem.mpr hu) (G.mem.mpr hw) nn (eu.trans ew.symm)
      omega
  obtain ⟨d,hd,he⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨d,hd,fun z hz e => he (mem_union_left _ (mem_image.mpr ⟨z,G.mem.mpr hz,e⟩)),
    fun z hz e => he (mem_union_right _ (mem_image.mpr ⟨z,G.mem.mpr hz,e⟩))⟩

/-- A two-sided local agreement and its cost. -/
def Meet (G : Graph V) (L : Lists V C) (a b a' b' : V → C) (r : ℕ) :=
  Good G L a' ∧ Good G L b' ∧
    ∃ i j, Within G L a a' i ∧ Within G L b b' j ∧ i+j ≤ r

variable {a' b' a'' b'' : V → C}

theorem Meet.flip (p : Meet G L a b a' b' i) : Meet G L b a b' a' i := by
  obtain ⟨u,v,x,y,h,k,l⟩ := p
  exact ⟨v,u,y,x,k,h,by omega⟩
theorem Meet.trans (p : Meet G L a b a' b' i) (q : Meet G L a' b' a'' b'' j) :
    Meet G L a b a'' b'' (i+j) := by
  obtain ⟨_,_,x,y,h,k,l⟩ := p
  obtain ⟨u,v,w,z,r,s,t⟩ := q
  exact ⟨u,v,_,_,h.trans r,k.trans s,by omega⟩
theorem Meet.left (ha : Good G L a') (hb : Good G L b) (p : Within G L a a' i) :
    Meet G L a b a' b i := ⟨ha,hb,i,0,p,Within.refl hb 0,by omega⟩

/-- In a cover step the two neighbours have either retained c on the other
side, or one of them has already been processed. A private neighbour retains c. -/
theorem cover_move (size : Large G L) (ha : Good G L a) (hb : Good G L b)
    (h : a v ≠ b v)
    (h1 : ∃ x, G.adj v x ∧ b x = a v)
    (h2 : (∃ x, G.adj v x ∧ a x = b x) ∨ Many G b v (a v)) :
    ∃ z t, Meet G L a b z t 2 ∧ z v = t v ∧ z v ≠ a v ∧
      (∀ x, a x = b x → z x = t x) ∧
      ∀ x, x ≠ v → (z x = a v ↔ a x = a v) ∧ (t x = a v ↔ b x = a v) := by
  by_cases hm : Many G a v (b v)
  · obtain ⟨d,hd,f,g⟩ := common_free size hm h2
    obtain ⟨z,hz,p,e,k⟩ := paint ha v d hd f
    obtain ⟨t,ht,q,u,l⟩ := paint hb v d hd g
    obtain ⟨x,hx,ex⟩ := h1
    exact ⟨z,t,⟨hz,ht,1,1,p,q,by decide⟩,e.trans u.symm,by rw [e,← ex]; exact (g x hx).symm,
      by intro y hy; have ne : y ≠ v := by rintro rfl; contradiction
         rw [k y ne,l y ne,hy], by intro y hy; rw [k y hy,l y hy]; simp⟩
  obtain ⟨z,hz,p,e,k,l⟩ := clear_one size ha hb v hm
  exact ⟨z,b,Meet.left hz hb p,e,by rw [e]; exact h.symm,k,
    fun x hx => ⟨l _ hx,Iff.rfl⟩⟩

end Stability

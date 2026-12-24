import Stability.Obstruction

/-! Connectivity via the equivalent criterion that a predicate constant
across each edge is constant everywhere. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type}

def Connected (G : Graph V) := Nonempty V ∧
  ∀ f : V → Prop, (∀ ⦃x y⦄, G.adj x y → f x = f y) → ∀ x y, f x = f y

namespace Gadget
variable {n D : ℕ} (P : Spokes n D) (hn : 1 ≤ n)

theorem at_least_two (v : Vertex n) : 2 ≤ ((graph P hn).nb v).card := by
  let G := graph P hn
  have two (x y z) (e : G.adj x y) (f : G.adj x z) (ne : y ≠ z) : 2 ≤ (G.nb x).card :=
    one_lt_card.mpr ⟨y,G.mem.mpr e,z,G.mem.mpr f,ne⟩
  rcases v with ⟨_|_|_,p,i⟩
  · have H := isBlock P hn p
    have e : G.adj (X (p,i)) (Y (p,i)) := show (p,i) = (p,i) from rfl
    by_cases h : i = Fin.last n
    · subst i; exact two _ _ _ e H.first_adj (by simp [Y,atPos,X])
    have hi : i.val < n := by simp [Fin.ext_iff] at h; omega
    have ix : X (p,i) = atPos p i.val := by rw [atPos,idx hi.le]
    by_cases he : i.val = n-1
    · exact two (X (p,i)) _ (X (p,Fin.last n)) e (by rw [ix,he]; exact H.last_adj) (by simp [X,Y])
    exact two (X (p,i)) _ (atPos p (i.val+1)) e (by rw [ix]; exact consecutive P hn p _ (by omega))
      (by simp [Y,atPos,X])
  · change 2 ≤ ((graph P hn).nb (Y (p,i))).card
    rw [y_nb,card_pair (by simp [X,Z])]
  exact two (Z (p,i)) (Y (p,i)) (Z (flip (p,i))) (show (p,i) = (p,i) from rfl)
    (Or.inl rfl) (by simp [Y,Z])

theorem perm3 (hn' : 2 ≤ n) (a b c : I n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ p : Perm n, lab (p,index n 0) = (a,b) ∧ lab (p,index n 1) = (b,c) := by
  let x := index n 0
  let y := index n 1
  let z := index n 2
  have xy : x ≠ y := by simp [x,y,index,Fin.ext_iff]; omega
  have xz : x ≠ z := by simp [x,z,index,Fin.ext_iff]; omega
  have yz : y ≠ z := by simp [y,z,index,Fin.ext_iff]; omega
  let p := Equiv.swap x a
  have px : p x = a := Equiv.swap_apply_left _ _
  let q := p.trans (Equiv.swap (p y) b)
  have qx : q x = a := by
    change Equiv.swap (p y) b (p x) = a
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne xy) (px.symm ▸ ab),px]
  have qy : q y = b := Equiv.swap_apply_left _ _
  let r := q.trans (Equiv.swap (q z) c)
  have rx : r x = a := by
    change Equiv.swap (q z) c (q x) = a
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne xz) (qx.symm ▸ ac),qx]
  have ry : r y = b := by
    change Equiv.swap (q z) c (q y) = b
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne yz) (qy.symm ▸ bc),qy]
  have rz : r z = c := Equiv.swap_apply_left _ _
  refine ⟨r,?_⟩
  simp only [lab,next_idx (show 0 < n by omega),next_idx (show 1 < n by omega)]
  exact ⟨Prod.ext rx ry,Prod.ext ry rz⟩

/-- The order-pair cycles are joined by the first two positions of blocks. -/
theorem join_cycles (hn' : 2 ≤ n) (g : Slot n → Prop)
    (rev : ∀ s, g s = g (flip s)) (alt' : ∀ s, g s = g (alt s))
    (chain : ∀ p : Perm n, g (p,index n 0) = g (p,index n 1)) :
    ∀ s t, g s = g t := by
  have hn : 1 ≤ n := by omega
  have along' (s) (lt : (lab s).1 < (lab s).2) : g (Cycles.next lab s) = g s := by
    have e := alt' s
    rw [alt,Cycles.other,if_pos lt] at e
    exact (rev _).trans e.symm
  have rising (s t : Slot n) (eq : lab s = lab t) (lt : (lab s).1 < (lab s).2) :
      g s = g t :=
    Cycles.constant lab g (lab s) (fun u h => along' u (by rwa [h])) rfl eq.symm
  have same (s t : Slot n) (eq : lab s = lab t) : g s = g t := by
    rcases lt_or_gt_of_ne (neq hn s) with h|h
    · exact rising s t eq h
    rw [rev s,rev t]
    exact rising _ _ (by rw [flipped,flipped,eq]) (by rw [flipped]; exact h)
  have share (s t : Slot n) (eq : (lab s).1 = (lab t).1) : g s = g t := by
    by_cases e : (lab s).2 = (lab t).2
    · exact same _ _ (Prod.ext eq e)
    obtain ⟨p,h,k⟩ := perm3 hn' (lab s).2 (lab s).1 (lab t).2
      (neq hn s).symm e (by rw [eq]; exact neq hn t)
    have me := chain p
    exact (rev s).trans ((same _ _ (by rw [flipped,h]; rfl)).trans
      (me.trans (same _ _ (by rw [k,eq]))))
  intro s t
  by_cases e : (lab s).1 = (lab t).1
  · exact share _ _ e
  by_cases u : (lab s).2 = (lab t).1
  · exact (rev s).trans (share _ _ (by rw [flipped]; exact u))
  obtain ⟨p,h,_⟩ := perm3 hn' (lab s).1 (lab t).1 (lab s).2 e (neq hn _) (Ne.symm u)
  let r : Slot n := (p,index n 0)
  have hr : lab r = ((lab s).1,(lab t).1) := h
  exact (share s r (by rw [hr])).trans
    ((rev r).trans (share _ t (by rw [flipped,hr]; rfl)))

theorem connected (hn' : 2 ≤ n) : Connected (graph P hn) := by
  refine ⟨⟨X (Equiv.refl _,0)⟩,?_⟩
  intro f edge
  have xy (s) : f (X s) = f (Y s) := edge (show (graph P hn).adj (X s) (Y s) from
    (show s = s from rfl))
  have yz (s) : f (Y s) = f (Z s) := edge (show (graph P hn).adj (Y s) (Z s) from
    (show s = s from rfl))
  let g (s : Slot n) := f (Z s)
  have rev (s) : g s = g (flip s) := edge (show (graph P hn).adj (Z s) (Z (flip s))
    from Or.inl rfl)
  have alt' (s) : g s = g (alt s) := edge (show (graph P hn).adj (Z s) (Z (alt s))
    from Or.inr rfl)
  have all := join_cycles hn' g rev alt' (by
    intro p
    unfold g
    rw [← yz,← xy,← yz,← xy]
    exact edge (consecutive P hn p 0 (by omega)))
  have proj (v : Vertex n) : f v = g v.2 := by
    rcases v with ⟨_|_|_,s⟩
    · exact (xy _).trans (yz _)
    · exact yz _
    rfl
  exact fun v w => (proj v).trans ((all _ _).trans (proj w).symm)

end Gadget
end Stability

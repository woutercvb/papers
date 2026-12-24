import Stability.Moves
import Stability.Cover

open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b : V → C}

variable {S W : Finset V} {d : C}

/-- The two sides of the colour-d graph. -/
def OnSide (a b : V → C) (d : C) (x : V) := a x = d ∨ b x = d

/-- Process an arbitrary subset of the chosen minimum cover. -/
theorem process (size : Large G L) (ha : Good G L a) (hb : Good G L b)
    (side : ∀ x ∈ S, OnSide a b d x ∧ a x ≠ b x)
    (sub : W ⊆ S) (hub : ∀ x ∈ W, Hub G S x)
    (priv : ∀ x ∈ W, ∃ y ∈ S, y ∉ W ∧ G.adj x y)
    (T : Finset V) (ht : T ⊆ W) :
    ∃ z t, Meet G L a b z t (2*T.card) ∧
      (∀ x, a x = b x → z x = t x) ∧
      (∀ x ∈ T, z x = t x ∧ z x ≠ d) ∧
      ∀ x, x ∉ T → (z x = d ↔ a x = d) ∧ (t x = d ↔ b x = d) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨a,b,Meet.left ha hb (Within.refl ha _),by simp,by simp,by simp⟩
  | @insert v T hn ih =>
    obtain ⟨hv,ht⟩ := insert_subset_iff.mp ht
    obtain ⟨z,t,p,hfix,done,keep⟩ := ih ht
    have hh (x) (hx : x ∈ S) (he : x ∉ T) : OnSide z t d x ∧ z x ≠ t x := by
      obtain ⟨u,l⟩ := keep _ he
      obtain ⟨o,g⟩ := side _ hx
      unfold OnSide at *
      grind
    obtain ⟨o,diff⟩ := hh _ (sub hv) hn
    have ortho (x) (hx : x ∈ S) (hn' : x ∉ T) (e : G.adj v x) :
        (z v = d → t x = d) ∧ (t v = d → z x = d) := by
      have := (hh _ hx hn').1
      have := p.1.2 e
      have := p.2.1.2 e
      unfold OnSide at *
      grind
    obtain ⟨w,hw,hw',evw⟩ := priv _ hv
    have ow := ortho _ hw (fun h => hw' (ht h)) evw
    -- A processed neighbour gives agreement. Otherwise the two
    -- neighbours of a hub repeat d in the opposite colouring.
    have rep (a b : V → C) (agree : ∀ x ∈ T, a x = b x)
        (opposite : ∀ x ∈ S, x ∉ T → G.adj v x → b x = d) :
        (∃ x, G.adj v x ∧ a x = b x) ∨ Many G b v d := by
      obtain ⟨x,hx,y,hy,ex,ey,ne⟩ := hub v hv
      by_cases h : x ∈ T
      · exact .inl ⟨x,ex,agree _ h⟩
      by_cases j : y ∈ T
      · exact .inl ⟨y,ey,agree _ j⟩
      exact .inr ⟨x,y,ex,ey,opposite _ hx h ex,opposite _ hy j ey,ne⟩
    have step : ∃ Z B, Meet G L z t Z B 2 ∧ Z v = B v ∧ Z v ≠ d ∧
        (∀ x, z x = t x → Z x = B x) ∧
        ∀ x, x ≠ v → (Z x = d ↔ z x = d) ∧ (B x = d ↔ t x = d) := by
      rcases o with o|o
      · subst d
        exact cover_move size p.1 p.2.1 diff ⟨w,evw,ow.1 rfl⟩
          (rep z t (fun x hx => (done x hx).1) (fun x hx h e => (ortho x hx h e).1 rfl))
      subst d
      have hr := rep t z (fun x hx => (done x hx).1.symm) (fun x hx h e => (ortho x hx h e).2 rfl)
      obtain ⟨B,Z,q,e,f,g,k⟩ := cover_move size p.2.1 p.1 diff.symm ⟨w,evw,ow.2 rfl⟩ hr
      exact ⟨Z,B,q.flip,e.symm,by rw [← e]; exact f,fun x h => (g _ h.symm).symm,
        fun x h => (k _ h).symm⟩
    obtain ⟨Z,B,q,e,f,g,k⟩ := step
    rw [card_insert_of_notMem hn, Nat.mul_succ]
    refine ⟨Z,B,p.trans q,fun x h => g _ (hfix _ h),?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|u
      · exact ⟨e,f⟩
      exact ⟨g x (done _ u).1,mt (k x (by rintro rfl; contradiction)).1.mp (done x u).2⟩
    intro x hx
    simp only [mem_insert,not_or] at hx
    exact ⟨(k _ hx.1).1.trans (keep _ hx.2).1,(k _ hx.1).2.trans (keep _ hx.2).2⟩

/-- Once the cover has lost d, complete the independent side, one move each. -/
theorem finish_side (ha : Good G L a) (hb : Good G L b)
    (side : ∀ x ∈ S, OnSide a b d x)
    (clean : ∀ x ∈ S, ∀ y, G.adj x y → ¬OnSide a b d y) (T : Finset V) (ht : T ⊆ S) :
    ∃ z t, Meet G L a b z t T.card ∧ (∀ x, a x = b x → z x = t x) ∧
      (∀ x ∈ T, z x = t x) ∧ ∀ x, x ∉ T → z x = a x ∧ t x = b x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨a,b,Meet.left ha hb (Within.refl ha _),by simp,by simp,by simp⟩
  | @insert v T hn ih =>
    obtain ⟨hv,ht⟩ := insert_subset_iff.mp ht
    obtain ⟨z,t,p,fix,done,k⟩ := ih ht
    have free : Free G z v d ∧ Free G t v d := by
      have h (x) (e : G.adj v x) : z x ≠ d ∧ t x ≠ d := by
        obtain ⟨u,w⟩ := k x (fun h => clean v hv x e (side x (ht h)))
        rw [u,w]
        exact not_or.mp (clean v hv x e)
      exact ⟨fun x e => (h x e).1, fun x e => (h x e).2⟩
    have step : ∃ Z B, Meet G L z t Z B 1 ∧ Z v = B v ∧
        ∀ x, x ≠ v → Z x = z x ∧ B x = t x := by
      obtain ⟨u,w⟩ := k _ hn
      rcases side v hv with e|e
      · have g := u.trans e
        obtain ⟨B,hB,q,f,l⟩ := paint p.2.1 v d (g ▸ p.1.1 v) free.2
        exact ⟨z,B,(Meet.left hB p.1 q).flip,g.trans f.symm,fun x h => ⟨rfl,l x h⟩⟩
      have g := w.trans e
      obtain ⟨Z,hZ,q,f,l⟩ := paint p.1 v d (g ▸ p.2.1.1 v) free.1
      exact ⟨Z,t,Meet.left hZ p.2.1 q,f.trans g.symm,fun x h => ⟨l x h,rfl⟩⟩
    obtain ⟨Z,B,q,e,l⟩ := step
    rw [card_insert_of_notMem hn]
    refine ⟨Z,B,p.trans q,?_,?_,?_⟩
    · intro x h
      by_cases u : x = v
      · rwa [u]
      rw [(l x u).1,(l x u).2,fix x h]
    · intro x h
      rcases mem_insert.mp h with rfl|h
      · exact e
      have u : x ≠ v := by rintro rfl; contradiction
      rw [(l x u).1,(l x u).2,done x h]
    intro x h
    simp only [mem_insert,not_or] at h
    rw [(l _ h.1).1,(l _ h.1).2]
    exact k x h.2

end Stability

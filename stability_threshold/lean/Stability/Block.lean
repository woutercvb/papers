import Stability.Walk

/-! Claim 2. Split the walk at the first and last changes of the centre. -/
namespace Stability
variable {V C : Type} {G : Graph V} {L : Lists V C}
  {a b d e : V → C} {m r s : V → ℕ} {v w : V}

/-- A path with a centre w. The labels follow the cyclic order of the colours. -/
structure Block (G : Graph V) (a b : V → C) (x : ℕ → V) (l : ℕ) (w : V) : Prop where
  apart : ∀ i, i ≤ l → x i ≠ w
  path : ∀ i, i < l → G.adj (x i) (x (i+1)) ∧ b (x i) = a (x (i+1))
  last_adj : G.adj (x l) w
  last_colour : b (x l) = a w
  first_adj : G.adj w (x 0)
  first_colour : b w = a (x 0)
  covers : ∀ c, ∃ i ≤ l, G.adj w (x i) ∧ (a (x i) = c ∨ b (x i) = c)

/-- A vertex that can change at most once and still needs to change
after the cut must retain its initial colour up to the cut. -/
theorem Walk.before_cut (q : Walk G L a d r) (step : Step d e w) (t : Walk G L e b s)
    (away : v ≠ w) (single : r v + s v ≤ 1) (ne : d v ≠ b v) : d v = a v := by
  have := t.pos (v := v) (by rwa [← step.2 v away])
  exact (q.zero (by omega : r v = 0)).symm

theorem claim2 {l : ℕ} {x : ℕ → V} (h : Block G a b x l w)
    (p : Walk G L a b m) (single : ∀ i, i ≤ l → m (x i) = 1) : 3 ≤ m w := by
  have pos := p.pos (v := w) (by rw [h.first_colour]; exact p.start.2 h.first_adj)
  obtain ⟨d,e,r,s,q,step,t,hr,hs⟩ := p.split pos
  have counts (i) (hi : i ≤ l) : r (x i) + s (x i) = 1 := by
    simpa [single i hi,h.apart i hi,eq_comm] using hs (x i)
  -- Work backwards from the last path vertex at the first change of w.
  have before (i) (hi : i ≤ l) : e (x i) = a (x i) := by
    rw [← step.2 _ (h.apart i hi)]
    refine Nat.decreasingInduction (motive := fun j _ => d (x j) = a (x j)) ?_ ?_ hi
    · intro j hj ih
      apply q.before_cut step t (h.apart j hj.le) (counts j hj.le).le
      rw [(h.path j hj).2,← ih]
      exact q.finish.2 (h.path j hj).1
    apply q.before_cut step t (h.apart l le_rfl) (counts l le_rfl).le
    rw [h.last_colour,q.zero hr]
    exact q.finish.2 h.last_adj
  have left := t.pos (v := w) (by
    rw [h.first_colour,← before 0 (Nat.zero_le _)]
    exact t.start.2 h.first_adj)
  -- Reverse the remaining walk and work forwards at the last change of w.
  obtain ⟨f,g,u,z,H,back,K,hu,ratio⟩ := t.rev.split left
  have remaining (i) (hi : i ≤ l) : u (x i) + z (x i) ≤ 1 := by
    have := counts i hi
    have := ratio (x i)
    omega
  have after (i) (hi : i ≤ l) : g (x i) = b (x i) := by
    rw [← back.2 _ (h.apart i hi)]
    induction i with
    | zero =>
      apply H.before_cut back K (h.apart _ hi) (remaining _ hi)
      rw [before _ hi,← h.first_colour,H.zero hu]
      exact (H.finish.2 h.first_adj).symm
    | succ i ih =>
      apply H.before_cut back K (h.apart _ hi) (remaining _ hi)
      rw [before _ hi,← (h.path i hi).2,← ih (by omega)]
      exact (H.finish.2 (h.path i hi).1).symm
  -- With only two changes, the intermediate colour conflicts at one of the cuts.
  by_contra! hsmall
  have a1 := hs w
  have a2 := ratio w
  simp at a1 a2
  have same := K.zero (by omega : z w = 0)
  obtain ⟨i,hi,adj,hit⟩ := h.covers (e w)
  rcases hit with hit|hit
  · exact t.start.2 adj ((before _ hi).trans hit).symm
  exact K.start.2 adj (same.trans ((after _ hi).trans hit).symm)

end Stability

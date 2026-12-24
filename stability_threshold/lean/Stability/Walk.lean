import Stability.Core

open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V C : Type} [Fintype V] {G : Graph V} {L : Lists V C}
  {a b c : V → C} {m n : V → ℕ} {v w : V} {i j : ℕ}

theorem sum_tick (v : V) (m : V → ℕ) : ∑ w, tick v m w = (∑ w, m w) + 1 := by
  simp [tick, sum_add_distrib, ← sum_filter]
  rw [show (univ.filter fun a => a = v) = {v} by ext; simp, card_singleton]

namespace Walk
omit [Fintype V]
theorem start (p : Walk G L a b m) : Good G L a := by cases p <;> assumption
theorem finish (p : Walk G L a b m) : Good G L b := by induction p <;> assumption
theorem zero (p : Walk G L a b m) (h : m v = 0) : a v = b v := by
  induction p with
  | nil => rfl
  | @cons a d b m u _ s _ ih =>
    by_cases e : v = u
    · simp [tick,e] at h
    exact (s.2 _ e).trans (ih (by simpa [tick,e] using h))

theorem pos (p : Walk G L a b m) (h : a v ≠ b v) : 1 ≤ m v :=
  Nat.one_le_iff_ne_zero.mpr (mt p.zero h)

theorem trans (p : Walk G L a b m) (q : Walk G L b c n) :
    Walk G L a c (fun x => m x + n x) := by
  induction p with
  | nil => simpa
  | @cons a d b m u h s _ ih =>
    have e : (fun x => tick u m x + n x) = tick u (fun x => m x + n x) := by
      funext x
      simp [tick, Nat.add_right_comm]
    rw [e]
    exact .cons h s (ih q)

theorem rev (p : Walk G L a b m) : Walk G L b a m := by
  induction p with
  | nil h => exact .nil h
  | @cons a d b m u h s p ih =>
    convert ih.trans (.cons p.start s.symm (.nil h)) using 1
    funext x
    simp [tick]

/-- At the first change of v, record both adjacent states and both subpaths. -/
theorem split (p : Walk G L a b m) (h : 0 < m v) :
    ∃ d e r s, Walk G L a d r ∧ Step d e v ∧ Walk G L e b s ∧ r v = 0 ∧
      ∀ x, m x = r x + s x + if x = v then 1 else 0 := by
  induction p with
  | nil => exact (Nat.lt_irrefl _ h).elim
  | @cons a d b m u ha t p ih =>
    by_cases e : v = u
    · subst u
      exact ⟨_,_,_,_,.nil ha,t,p,rfl,by intro x; simp [tick]⟩
    obtain ⟨d',e',r,s,q,step,z,hr,he⟩ := ih (by simpa [tick,e] using h)
    refine ⟨_,_,_,_,.cons ha t q,step,z,by simp [tick,e,hr],?_⟩
    intro x
    specialize he x
    simp only [tick]
    omega

/-- Swap obstruction. A single endpoint forces two changes at the other. -/
theorem swap (p : Walk G L a b m) (h : G.adj v w)
    (e : a v = b w) (f : a w = b v) (hv : m v = 1) : 2 ≤ m w := by
  obtain ⟨d,z,r,s,q,t,u,hr,hs⟩ := p.split (by omega : 0 < m v)
  have hn := (G.ne h).symm
  have hd := q.zero hr
  have hz := u.zero (v := v) (by have := hs v; simp at this; omega)
  have hl := q.pos (v := w) (by rw [f, ← hz, t.2 _ hn]; exact u.start.2 h)
  have hu := u.pos (v := w) (by rw [← t.2 _ hn, ← e, hd]; exact (q.finish.2 h).symm)
  have := hs w
  simp [hn] at this
  omega

theorem swap_sum (p : Walk G L a b m) (h : G.adj v w)
    (e : a v = b w) (f : a w = b v) : 3 ≤ m v + m w := by
  have := p.pos (v := v) (by rw [← f]; exact p.start.2 h)
  have := p.pos (v := w) (by rw [← e]; exact (p.start.2 h).symm)
  have := p.swap h e f
  omega
end Walk

namespace Within
theorem refl (h : Good G L a) (i : ℕ) : Within G L a a i :=
  ⟨_, .nil h, by simp⟩
theorem mono (p : Within G L a b i) (h : i ≤ j) : Within G L a b j :=
  let ⟨m,q,r⟩ := p
  ⟨m,q,r.trans h⟩
theorem rev (p : Within G L a b i) : Within G L b a i :=
  let ⟨m,q,r⟩ := p
  ⟨m,q.rev,r⟩
theorem trans (p : Within G L a b i) (q : Within G L b c j) : Within G L a c (i+j) := by
  obtain ⟨m,u,r⟩ := p
  obtain ⟨n,t,s⟩ := q
  exact ⟨_,u.trans t,by rw [sum_add_distrib]; exact Nat.add_le_add r s⟩
theorem one (ha : Good G L a) (hb : Good G L b) (h : ∀ w, w ≠ v → a w = b w) :
    Within G L a b 1 := by
  by_cases e : a v = b v
  · have : a = b := by ext x; by_cases q : x = v; rwa [q]; exact h x q
    rw [this]
    exact refl hb _
  exact ⟨_,.cons ha (v := v) ⟨e,h⟩ (.nil hb), by rw [sum_tick]; simp⟩
end Within

def Swaps (M : Matching G univ) (a b : V → C) :=
  ∀ v, M.f v ≠ v → a (M.f v) = b v

/-- Last step of Lemma 3. Count twice over the matching involution. -/
theorem lower_count (M : Matching G univ) (p : Walk G L a b m)
    (h : Swaps M a b) (diff : ∀ v, a v ≠ b v) :
    2 * Fintype.card V + M.supp.card ≤ 2 * ∑ v, m v := by
  have H : ∀ v, 2 + (if M.f v ≠ v then 1 else 0) ≤ m v + m (M.f v) := by
    intro v
    split
    next hv => exact p.swap_sum (M.edge _ hv) (by simpa [M.inv] using h _ (M.moved hv)) (h _ hv)
    next hv => have := p.pos (diff v); simp at hv; rw [hv]; omega
  rw [← M.paired_sum]
  have Hs := sum_le_sum (s := univ) (fun v _ => H v)
  rw [sum_add_distrib, ← sum_filter] at Hs
  simpa [Matching.supp, Nat.mul_comm] using Hs

/-- Claim 1, applied to any perfect matching contained in the swap edges. -/
theorem tight (M : Matching G univ) (p : Walk G L a b m) (h : Swaps M a b)
    (full : ∀ v, M.f v ≠ v) (short : 2 * ∑ v, m v ≤ 3 * Fintype.card V) (v : V) :
    m v + m (M.f v) = 3 := by
  have H (x : V) := p.swap_sum (M.edge x (full x))
    (by simpa [M.inv] using h _ (full (M.f x))) (h x (full x))
  by_contra e
  have lt := sum_lt_sum (s := univ) (fun x _ => H x)
    ⟨v, mem_univ _, lt_of_le_of_ne (H v) (Ne.symm e)⟩
  rw [M.paired_sum] at lt
  simp [Nat.mul_comm] at lt
  omega

end Stability

import Stability.Geometry
import Stability.Tournament

/-! The two perfect matchings and the tournament contradiction of Lemma 5. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability

namespace Gadget
variable {n D : ℕ} (P : Spokes n D) (hn : 1 ≤ n)
def pairUp (r : Slot n → Slot n) : Vertex n → Vertex n
  | (Layer.x,s) => Y s
  | (Layer.y,s) => X s
  | (Layer.z,s) => Z (r s)

theorem matching (r : Slot n → Slot n) (inv : Involutive r)
    (link : ∀ s, flip s = r s ∨ alt s = r s) :
    ∃ M : Matching (graph P hn) univ, M.f = pairUp r ∧
      (∀ v, M.f v ≠ v) ∧ Swaps M alpha beta := by
  have inv' (x) : pairUp r (pairUp r x) = x := by
    rcases x with ⟨_|_|_,s⟩ <;> simp [pairUp,X,Y,Z,inv s]
  have e (x) : (graph P hn).adj x (pairUp r x) := by
    rcases x with ⟨_|_|_,s⟩
    · exact show s = s from rfl
    · exact show s = s from rfl
    exact link s
  let M : Matching (graph P hn) univ := ⟨pairUp r,inv',fun x _ => e x,fun _ _ => mem_univ _⟩
  refine ⟨M,rfl,fun x => ((graph P hn).ne (e x)).symm,?_⟩
  have key (s) := reverse_label hn (link s)
  rintro ⟨_|_|_,s⟩ _ <;> simp [M,pairUp,X,Y,Z,alpha,beta,label,key]

theorem perfect : Perfect (graph P hn) := by
  obtain ⟨M,_,full,_⟩ := matching P hn flip twice (fun _ => .inl rfl)
  exact ⟨M,full⟩

/-- Lemma 5. The doubled form is integral, including the additive one. -/
theorem lemma5 {m : Vertex n → ℕ}
    (p : Walk (graph P hn) (palette _ (n+1)) alpha beta m) :
    3 * Fintype.card (Vertex n) + 2 ≤ 2 * ∑ v, m v := by
  have even := perfect_mu _ (perfect P hn)
  by_contra! h
  have short : 2 * ∑ v, m v ≤ 3 * Fintype.card (Vertex n) := by omega
  obtain ⟨M,em,full,sw⟩ := matching P hn flip twice (fun _ => .inl rfl)
  have f := Cycles.alternate lab flip flipped twice (neq hn)
  obtain ⟨N,en,full',sw'⟩ := matching P hn alt f.2 (fun _ => .inr rfl)
  have one (u) := tight M p sw full short u
  have two (u) := tight N p sw' full' short u
  simp only [em] at one
  simp only [en] at two
  have pos (x : Vertex n) := p.pos (different hn x)
  let R (a b : I n) := ∀ s, lab s = (a,b) → m (Z s) = 1
  have total : ∀ a b, a ≠ b → R a b ∨ R b a :=
    Cycles.orientation lab flip flipped (fun s => m (Z s))
      (fun s => pos (Z s)) (fun s => one (Z s)) (fun s => two (Z s))
  obtain ⟨q,hq⟩ := hamilton total
  have xy (s) : m (X s) + m (Y s) = 3 := one (X s)
  have single (i) (hi : i ≤ n-1) : m (atPos q i) = 1 := by
    let s : Slot n := (q,index n i)
    have ez : m (Z s) = 1 := by
      apply hq i (by omega)
      change (q (index n i),q (finRotate _ (index n i))) = _
      rw [next_idx (by omega),idx (show i ≤ n by omega),idx (show i+1 ≤ n by omega)]
    have yz : (graph P hn).adj (Z s) (Y s) := show s = s from rfl
    have my := p.swap yz rfl rfl ez
    have := xy s
    have := pos (X s)
    change m (X s) = 1
    omega
  have triple := claim2 (isBlock P hn q) p single
  have := xy (q,Fin.last n)
  have := pos (Y (q,Fin.last n))
  omega

end Gadget
end Stability

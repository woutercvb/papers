import Stability.Cycles
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Section 4. With zero-based indices, k = n+1 and w has index n.
The extra two layers are the y- and z-vertices. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability

namespace Gadget
variable {n D : ℕ}

abbrev I (n : ℕ) := Fin (n+1)
abbrev Perm (n : ℕ) := Equiv.Perm (I n)
abbrev Slot (n : ℕ) := Perm n × I n

/-- Each permutation and index gives the three vertices xᵢ, yᵢ, zᵢ.
The final x-vertex is the centre w. -/
inductive Layer | x | y | z
  deriving DecidableEq

instance : Fintype Layer := ⟨{.x,.y,.z},by rintro (_|_|_) <;> simp⟩

abbrev Vertex (n : ℕ) := Layer × Slot n
def X (s : Slot n) : Vertex n := (Layer.x,s)
def Y (s : Slot n) : Vertex n := (Layer.y,s)
def Z (s : Slot n) : Vertex n := (Layer.z,s)

def index (n i : ℕ) : I n := ⟨min n i,by omega⟩
theorem idx {i : ℕ} (h : i ≤ n) : index n i = ⟨i,by omega⟩ :=
  Fin.ext (min_eq_right h)
theorem next_idx {i : ℕ} (h : i < n) :
    finRotate (n+1) (index n i) = index n (i+1) := by
  rw [idx h.le,idx h,finRotate_of_lt h]

structure Spokes (n D : ℕ) where
  S : Finset (I n)
  below : ∀ i ∈ S, i.val < n
  size : S.card = D-1
  covers : ∀ j ≤ n, ∃ i < n, index n i ∈ S ∧ (j = i ∨ j = i+1)

def EvenSpokes (P : Spokes n D) := ∀ i ∈ P.S, i.val % 2 = 0

/-- Start with every other position and the final one, then pad to D-1
spokes. At the endpoint the initial set already has the required size. -/
theorem spokes (lo : D+2 ≤ n+1) (hi : n+1 ≤ 2*D-2) :
    ∃ P : Spokes n D, n+1 = 2*D-2 → EvenSpokes P := by
  let f (i : Fin (D-1)) := index n (min (2*i.val) (n-1))
  let A := univ.image f
  let B := (univ : Finset (I n)).erase (Fin.last n)
  have sb : A ⊆ B := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    apply mem_erase.mpr
    exact ⟨by simp [f,index,Fin.ext_iff]; omega,mem_univ _⟩
  have sm : A.card ≤ D-1 := card_image_le.trans (by simp)
  have bg : D-1 ≤ B.card := by simp [B]; omega
  obtain ⟨S,sa,sub,sz⟩ := exists_subsuperset_card_eq sb sm bg
  refine ⟨⟨S,?_,sz,?_⟩,?_⟩
  · intro i h
    have := (mem_erase.mp (sub h)).1
    simp [Fin.ext_iff] at this
    omega
  · intro j hj
    let t : Fin (D-1) := ⟨j/2, by omega⟩
    exact ⟨min (2*(j/2)) (n-1),by omega,sa (mem_image_of_mem f (mem_univ t)),by omega⟩
  intro endpt
  have inj : Injective f := by
    intro i j h
    simp [f,index,Fin.ext_iff] at h
    apply Fin.ext; omega
  have eq : A = S := eq_of_subset_of_card_le sa (by
    rw [sz]; simp [A,card_image_of_injective _ inj])
  intro i hi
  change i ∈ S at hi
  rw [← eq] at hi
  obtain ⟨t,_,rfl⟩ := mem_image.mp hi
  simp [f,index]; omega

def lab (s : Slot n) : I n × I n := (s.1 s.2, s.1 (finRotate (n+1) s.2))
theorem neq (hn : 1 ≤ n) (s : Slot n) : (lab s).1 ≠ (lab s).2 := by
  apply s.1.injective.ne
  intro e
  have h := coe_finRotate s.2
  rw [← e] at h
  split at h
  next he => rw [he,Fin.val_last] at h; omega
  omega

def flip (s : Slot n) : Slot n := (s.1.trans (Equiv.swap (lab s).1 (lab s).2),s.2)
theorem flipped (s : Slot n) : lab (flip s) = (lab s).swap := by
  simp [flip,lab]
theorem twice (s : Slot n) : flip (flip s) = s := by
  rw [flip,flipped]
  simp [flip,Equiv.swap_comm (lab s).2 (lab s).1]
  refine Prod.ext ?_ rfl
  ext i
  simp

def alt (s : Slot n) := Cycles.other lab flip s

theorem reverse_label (hn : 1 ≤ n) {s t : Slot n} (h : flip s = t ∨ alt s = t) :
    lab t = (lab s).swap := by
  rcases h with rfl|rfl
  · exact flipped _
  exact (Cycles.alternate lab flip flipped twice (neq hn)).1 _

def label : Vertex n → I n × I n
  | (Layer.y,s) => (lab s).swap
  | (_,s) => lab s
def alpha (x : Vertex n) := (label x).1
def beta (x : Vertex n) := (label x).2

theorem different (hn : 1 ≤ n) (x : Vertex n) : alpha x ≠ beta x := by
  rcases x with ⟨_|_|_,s⟩
  · exact neq hn s
  · exact (neq hn s).symm
  exact neq hn s

def along (i j : I n) := i.val+1 = j.val ∧ j.val < n

variable (P : Spokes n D)

def link (i j : I n) := along i j ∨ along j i ∨
    (i = Fin.last n ∧ j ∈ P.S) ∨ (j = Fin.last n ∧ i ∈ P.S)

theorem link_ne {i j : I n} (e : link P i j) : i ≠ j := by
  rintro rfl
  have h : Fin.last n ∉ P.S := by
    intro g
    have := P.below _ g
    simp at this
  unfold link along at e
  grind

def edges : Vertex n → Vertex n → Prop
  | (Layer.x,s),(Layer.x,t) => s.1 = t.1 ∧ link P s.2 t.2
  | (Layer.x,s),(Layer.y,t) => s = t
  | (Layer.y,s),(Layer.x,t) => s = t
  | (Layer.y,s),(Layer.z,t) => s = t
  | (Layer.z,s),(Layer.y,t) => s = t
  | (Layer.z,s),(Layer.z,t) => flip s = t ∨ alt s = t
  | _,_ => False

theorem good_edge (hn : 1 ≤ n) {x y : Vertex n} (e : edges P x y) :
    alpha x ≠ alpha y ∧ beta x ≠ beta y := by
  rcases x with ⟨_|_|_,s⟩ <;> rcases y with ⟨_|_|_,t⟩ <;> simp only [edges] at e
  · obtain ⟨u,h⟩ := e
    simp only [alpha,beta,label,lab,u]
    exact ⟨t.1.injective.ne (link_ne P h), t.1.injective.ne ((finRotate _).injective.ne (link_ne P h))⟩
  · subst t; exact ⟨neq hn s,(neq hn s).symm⟩
  · subst t; exact ⟨(neq hn s).symm,neq hn s⟩
  · subst t; exact ⟨(neq hn s).symm,neq hn s⟩
  · subst t; exact ⟨neq hn s,(neq hn s).symm⟩
  simp only [alpha,beta,label,reverse_label hn e,Prod.fst_swap,Prod.snd_swap]
  exact ⟨neq hn s,(neq hn s).symm⟩

def graph (hn : 1 ≤ n) : Graph (Vertex n) where
  adj := edges P
  symm := by
    rintro ⟨_|_|_,s⟩ ⟨_|_|_,t⟩ e <;> simp only [edges] at e ⊢
    · unfold link at *; grind
    · exact e.symm
    · exact e.symm
    · exact e.symm
    · exact e.symm
    rcases e with rfl|rfl
    · exact .inl (twice _)
    exact .inr ((Cycles.alternate lab flip flipped twice (neq hn)).2 _)
  loop _ h := (good_edge P hn h).1 rfl

theorem proper (hn : 1 ≤ n) :
    Good (graph P hn) (palette _ (n+1)) alpha ∧ Good (graph P hn) (palette _ (n+1)) beta :=
  ⟨⟨fun _ => mem_univ _,fun _ _ h => (good_edge P hn h).1⟩,
   ⟨fun _ => mem_univ _,fun _ _ h => (good_edge P hn h).2⟩⟩

theorem order (n) : Fintype.card (Vertex n) = 3 * (n+1) * (n+1).factorial := by
  have three : Fintype.card Layer = 3 := by decide
  simp [Vertex,Slot,Perm,I,Fintype.card_prod,Fintype.card_perm,three]
  ring

end Gadget
end Stability

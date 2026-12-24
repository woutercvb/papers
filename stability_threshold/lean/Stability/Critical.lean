import Stability.Core
import Mathlib.Data.Finset.Powerset

/-! A specialised Brooks argument for graphs with a matching symmetry. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {k : ℕ}

def Closed (G : Graph V) (S : Finset V) := ∀ x ∈ S, ∀ y, G.adj x y → y ∈ S

/-- All vertices in the independent set F receive colour zero. -/
def ExtendsZero (G : Graph V) (k : ℕ) [NeZero k] (F T : Finset V) :=
  ∃ a : V → Fin k, ColOn G (T ∪ F) a ∧ ∀ x ∈ F, a x = 0

/-- A minimal obstruction to extending an independent precoloured set. -/
theorem critical (G : Graph V) (k : ℕ) [NeZero k] (bd : Bounded G k)
    (F S : Finset V) (sub : F ⊆ S) (ind : ∀ x ∈ F, ∀ y ∈ F, ¬ G.adj x y)
    (bad : ¬∃ a : V → Fin k, ColOn G S a) :
    ∃ T : Finset V, T.Nonempty ∧ T ⊆ S \ F ∧
      ¬ExtendsZero G k F T ∧ (∀ U ⊂ T, ExtendsZero G k F U) ∧
      ∀ x ∈ T, (G.nb x).card = k ∧ (∀ y, G.adj x y → y ∈ T ∨ y ∈ F) ∧
        ∀ y ∈ F, ∀ z ∈ F, G.adj x y → G.adj x z → y = z := by
  let ok := ExtendsZero G k F
  let A := (S \ F).powerset.filter (fun U => ¬ok U)
  have mem (U) : U ∈ A ↔ U ⊆ S \ F ∧ ¬ok U := by simp [A]
  have no : ¬ok (S \ F) := by
    rintro ⟨a,h,_⟩
    rw [sdiff_union_of_subset sub] at h
    exact bad ⟨a,h⟩
  obtain ⟨T,ht,mn⟩ := exists_min_image A card ⟨_,(mem _).mpr ⟨Subset.refl _,no⟩⟩
  obtain ⟨st,nt⟩ := (mem T).mp ht
  have ne : T.Nonempty := by
    by_contra! h
    apply nt
    unfold ok ExtendsZero
    rw [not_nonempty_iff_eq_empty.mp h,empty_union]
    exact ⟨fun _ => 0,fun x hx y hy e => (ind x hx y hy e).elim,by simp⟩
  have minimal (U) (h : U ⊂ T) : ok U := by
    by_contra e
    exact (card_lt_card h).not_ge (mn U ((mem U).mpr ⟨h.1.trans st,e⟩))
  refine ⟨T,ne,st,nt,minimal,?_⟩
  intro x hx
  have xout := (mem_sdiff.mp (st hx)).2
  obtain ⟨a,hcol,pre⟩ := minimal _ (erase_ssubset hx)
  let N := (G.nb x).filter (fun y => y ∈ T ∨ y ∈ F)
  have hN (y) : y ∈ N ↔ G.adj x y ∧ (y ∈ T ∨ y ∈ F) := by simp [N]
  have all : k ≤ (N.image a).card := by
    by_contra! h
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
      (show (N.image a).card < (univ : Finset (Fin k)).card by simpa)
    apply nt
    refine ⟨fun y => if y = x then d else a y,?_,?_⟩
    · rw [← insert_erase hx,insert_union]
      apply hcol.paint
      intro y hy e eq
      apply hd
      exact mem_image.mpr ⟨y,(hN y).mpr ⟨e,(mem_union.mp hy).imp_left (mem_of_mem_erase)⟩,eq⟩
    intro y hy
    have : y ≠ x := by rintro rfl; contradiction
    simp [this,pre _ hy]
  have l : (N.image a).card ≤ N.card := card_image_le
  have r := card_le_card (show N ⊆ G.nb x from filter_subset _ _)
  have := bd x
  have eq : N = G.nb x := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have incl (y) (h : G.adj x y) : y ∈ N := eq.symm ▸ (G.mem.mpr h)
  refine ⟨by omega,fun y h => ((hN _).mp (incl y h)).2,?_⟩
  intro y hy z hz e f
  exact card_image_iff.mp (show (N.image a).card = N.card by omega)
    (incl y e) (incl z f) ((pre _ hy).trans (pre _ hz).symm)

theorem minimal_closed (G : Graph V) (k : ℕ) [NeZero k] (bd : Bounded G k)
    (bad : ¬∃ a : V → Fin k, ColOn G univ a) :
    ∃ S : Finset V, S.Nonempty ∧ Closed G S ∧ (∀ x ∈ S, (G.nb x).card = k) ∧
      (¬∃ a : V → Fin k, ColOn G S a) ∧
      ∀ T : Finset V, T.Nonempty → T ⊆ S → Closed G T → S ⊆ T := by
  -- With no precoloured vertices the same argument gives a minimal
  -- non-colourable subgraph. Every vertex uses its full degree inside it.
  obtain ⟨S,ne,_,no,good,sat⟩ := critical G k bd ∅ univ (by simp) (by simp) bad
  simp only [ExtendsZero,union_empty,notMem_empty,IsEmpty.forall_iff,implies_true,
    and_true] at no good
  have closed : Closed G S := by
    intro x hx y h
    simpa using (sat x hx).2.1 y h
  refine ⟨S,ne,closed,fun x hx => (sat _ hx).1,no,?_⟩
  intro T nt sub cl
  by_contra e
  obtain ⟨a,ha⟩ := good T ⟨sub,e⟩
  obtain ⟨b,hb⟩ := good _ (sdiff_ssubset sub nt)
  apply no
  refine ⟨fun x => if x ∈ T then a x else b x,?_⟩
  intro x hx y hy g
  by_cases h : x ∈ T
  · have l := cl _ h _ g
    simpa [h,l] using ha _ h _ l g
  have l : y ∉ T := fun u => h (cl _ u _ (G.symm g))
  simpa [h,l] using hb _ (mem_sdiff.mpr ⟨hx,h⟩) _ (mem_sdiff.mpr ⟨hy,l⟩) g

end Stability

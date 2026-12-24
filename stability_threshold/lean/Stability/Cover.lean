import Stability.Core
import Mathlib.Combinatorics.Hall.Finite

/-! The bipartite cover step of Lemma 4, deduced from finite Hall. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Stability
variable {V : Type} [Fintype V] {G : Graph V} {S W : Finset V}

def Covers (G : Graph V) (S W : Finset V) :=
  W ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, G.adj x y → x ∈ W ∨ y ∈ W

def Hub (G : Graph V) (S : Finset V) (x : V) :=
  ∃ y ∈ S, ∃ z ∈ S, G.adj x y ∧ G.adj x z ∧ y ≠ z

/-- Among the minimum covers prefer one with the fewest leaves. -/
theorem cover_exists (G : Graph V) (S : Finset V)
    (hs : ∀ x ∈ S, Hub G S x ∨ ∃ y ∈ S, G.adj x y ∧ Hub G S y) :
    ∃ W, Covers G S W ∧ (∀ U, Covers G S U → W.card ≤ U.card) ∧
      (∀ x ∈ W, Hub G S x) ∧ ∀ x ∈ W, ∃ y ∈ S, y ∉ W ∧ G.adj x y := by
  let A := univ.filter (Covers G S)
  have hc : ∀ U, U ∈ A ↔ Covers G S U := by simp [A]
  obtain ⟨U,hu,hmin⟩ := exists_min_image A card
    ⟨S, (hc S).mpr ⟨Subset.refl _,fun _ hx _ _ _ => .inl hx⟩⟩
  let B := A.filter (fun T => T.card = U.card)
  let leaf (T : Finset V) := T.filter (fun x => ¬Hub G S x)
  obtain ⟨W,hw,hl⟩ := exists_min_image B (fun T => (leaf T).card)
    ⟨U, mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  have cov := (hc W).mp hw
  have minW : ∀ T, Covers G S T → W.card ≤ T.card :=
    fun T h => he.le.trans (hmin _ ((hc T).mpr h))
  -- Removing x keeps a cover if we keep every other cover vertex
  -- and all neighbours of x.
  have replace (x : V) {T : Finset V} (ht : T ⊆ S) (keep : W.erase x ⊆ T)
      (hit : ∀ y ∈ S, G.adj x y → y ∈ T) : Covers G S T := by
    refine ⟨ht,?_⟩
    intro u hu v hv e
    have stays (y) (hy : y ∈ W) (ne : y ≠ x) := keep (mem_erase.mpr ⟨ne,hy⟩)
    have := cov.2 u hu v hv e
    have := G.symm e
    grind
  refine ⟨W,cov,minW,?_,?_⟩
  · intro x hx
    by_contra hn
    obtain ⟨y,hy,hyx,hyh⟩ := (hs x (cov.1 hx)).resolve_left hn
    have c : Covers G S (W.erase x ∪ {y}) := replace x
      (union_subset ((erase_subset _ _).trans cov.1) (singleton_subset_iff.mpr hy))
      subset_union_left (by
        intro z hz h
        apply mem_union_right
        by_contra he'
        exact hn ⟨z,hz,y,hy,h,hyx,fun e => he' (by simp [e])⟩)
    have le := card_union_le (W.erase x) {y}
    rw [card_singleton,card_erase_of_mem hx] at le
    have hp := card_pos.mpr ⟨x,hx⟩
    have lo := minW _ c
    have hi := hl _ (mem_filter.mpr ⟨(hc _).mpr c,by omega⟩)
    have ss : leaf (W.erase x ∪ {y}) ⊆ (leaf W).erase x := by
      intro z hz
      simp only [leaf,mem_filter,mem_union,mem_singleton,mem_erase] at *
      grind
    exact (not_lt_of_ge hi) (lt_of_le_of_lt (card_le_card ss)
      (card_erase_lt_of_mem (mem_filter.mpr ⟨hx,hn⟩)))
  · intro x hx
    by_contra! h
    have cp : Covers G S (W.erase x) := by
      apply replace x ((erase_subset _ _).trans cov.1) (Subset.refl _)
      intro y hy e
      exact mem_erase.mpr ⟨(G.ne e).symm, by by_contra ny; exact h y hy ny e⟩
    exact (card_erase_lt_of_mem hx).not_ge (minW _ cp)

/-- Turn disjoint representatives into an involution. -/
theorem match_of_reps (hs : W ⊆ S) (f : W → V) (hi : Injective f)
    (hf : ∀ x : W, f x ∈ S ∧ f x ∉ W ∧ G.adj x (f x)) :
    ∃ M : Matching G S, M.supp.card = 2 * W.card := by
  let B := univ.image f
  have memB (y) : y ∈ B ↔ ∃ x, f x = y := by simp [B]
  obtain ⟨g,left,right,keep⟩ := Matching.pair_rows (Subtype.val : W → V) f
    Subtype.coe_injective hi (fun x y e => (hf y).2.1 (e ▸ x.property)) id
  have out (v) (h : v ∉ W) (e : v ∉ B) : g v = v :=
    keep v (by rintro ⟨x,rfl⟩; exact h x.property) (mt (memB v).mpr e)
  have aux (v) : g (g v) = v ∧ (g v ≠ v → G.adj v (g v) ∧ v ∈ S) ∧
      (g v ≠ v ↔ v ∈ W ∪ B) := by
    by_cases h : v ∈ W
    · let x : W := ⟨v,h⟩
      rw [show g v = f x from left x, right]
      exact ⟨rfl,fun _ => ⟨(hf x).2.2,hs h⟩,iff_of_true (G.ne (hf x).2.2).symm
        (mem_union_left _ h)⟩
    by_cases e : v ∈ B
    · obtain ⟨x,rfl⟩ := (memB v).mp e
      rw [right,left]
      exact ⟨rfl,fun _ => ⟨G.symm (hf x).2.2,(hf x).1⟩,iff_of_true (G.ne (hf x).2.2)
        (mem_union_right _ e)⟩
    simp [out v h e,h,e]
  let M : Matching G S := ⟨g,fun v => (aux v).1,fun v h => ((aux v).2.1 h).1,
    fun v h => ((aux v).2.1 h).2⟩
  have he : M.supp = W ∪ B := by ext v; exact M.mem.trans (aux v).2.2
  have hd : Disjoint W B := by
    refine disjoint_left.mpr ?_
    intro y hy hb
    obtain ⟨x,rfl⟩ := (memB y).mp hb
    exact (hf x).2.1 hy
  exact ⟨M, by rw [he,card_union_of_disjoint hd]; simp [B,card_image_of_injective _ hi,Nat.two_mul]⟩

theorem konig (cov : Covers G S W) (minimal : ∀ U, Covers G S U → W.card ≤ U.card)
    (side : V → Prop) (bip : ∀ x ∈ S, ∀ y ∈ S, G.adj x y → (side x ↔ ¬side y)) :
    ∃ M : Matching G S, M.supp.card = 2 * W.card := by
  let t (x : W) := (S \ W).filter (G.adj x)
  have hall (U : Finset W) (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.adj x y) :
      U.card ≤ (U.biUnion t).card := by
    let A := U.image (fun x => x.val)
    have sa : A ⊆ W := by
      intro v h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact x.property
    have hit (x y) (hx : x ∈ A) (hy : y ∈ S) (e : G.adj x y) :
        y ∈ (W \ A) ∪ U.biUnion t := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      by_cases hw : y ∈ W
      · refine mem_union_left _ (mem_sdiff.mpr ⟨hw,?_⟩)
        rintro h
        obtain ⟨w,hw1,rfl⟩ := mem_image.mp h
        exact ind _ hz _ hw1 e
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hw⟩,e⟩⟩)
    have c : Covers G S ((W \ A) ∪ U.biUnion t) := by
      constructor
      · intro x hx
        rcases mem_union.mp hx with h|h
        · exact cov.1 (mem_sdiff.mp h).1
        obtain ⟨z,_,hz⟩ := mem_biUnion.mp h
        exact (mem_sdiff.mp (mem_filter.mp hz).1).1
      intro x hx y hy e
      rcases cov.2 x hx y hy e with h|h
      · by_cases a : x ∈ A
        · exact .inr (hit _ _ a hy e)
        exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨h,a⟩))
      by_cases a : y ∈ A
      · exact .inl (hit _ _ a hx (G.symm e))
      exact .inr (mem_union_left _ (mem_sdiff.mpr ⟨h,a⟩))
    have h := (minimal _ c).trans (card_union_le _ _)
    have := card_le_card sa
    rw [card_sdiff_of_subset sa] at h
    have : A.card = U.card := card_image_of_injective _ Subtype.coe_injective
    omega
  have allU (U : Finset W) : U.card ≤ (U.biUnion t).card := by
    let A := U.filter (fun (x : W) => side x)
    let B := U \ A
    have ha (x) (hx : x ∈ A) := (mem_filter.mp hx).2
    have hb (x : W) (hx : x ∈ B) : ¬side x :=
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have bp (x y : W) := bip _ (cov.1 x.property) _ (cov.1 y.property)
    have la := hall A (fun x hx y hy e => ((bp x y e).mp (ha _ hx)) (ha _ hy))
    have lb := hall B (fun x hx y hy e => hb _ hx ((bp x y e).mpr (hb _ hy)))
    have hd : Disjoint (A.biUnion t) (B.biUnion t) := by
      refine disjoint_left.mpr ?_
      intro v h1 h2
      obtain ⟨x,hx,hxv⟩ := mem_biUnion.mp h1
      obtain ⟨y,hy,hyv⟩ := mem_biUnion.mp h2
      have hv := (mem_sdiff.mp (mem_filter.mp hxv).1).1
      exact hb y hy ((bip _ (cov.1 y.property) v hv (mem_filter.mp hyv).2).mpr
        ((bip _ (cov.1 x.property) v hv (mem_filter.mp hxv).2).mp (ha x hx)))
    have eq : U = A ∪ B := (union_sdiff_of_subset (filter_subset _ _)).symm
    calc U.card ≤ A.card + B.card := by rw [eq]; exact card_union_le _ _
         _ ≤ _ := by
           have e : U.biUnion t = A.biUnion t ∪ B.biUnion t := by
             rw [eq]; ext x; simp only [mem_biUnion,mem_union]; grind
           rw [e,card_union_of_disjoint hd]; omega
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp allU
  apply match_of_reps cov.1 f hi
  intro x
  exact ⟨(mem_sdiff.mp (mem_filter.mp (hf x)).1).1,
    (mem_sdiff.mp (mem_filter.mp (hf x)).1).2,(mem_filter.mp (hf x)).2⟩

end Stability

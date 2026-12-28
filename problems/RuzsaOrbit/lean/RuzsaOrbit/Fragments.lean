import RuzsaOrbit.MaskColour
import RuzsaOrbit.MaskBudget

/-! Encode a large residual by V and a subset of one predetermined
member inside V. Multiplicities are retained by indexing the sets. -/

noncomputable section
namespace RuzsaOrbit.Spread
open Finset
open scoped Classical

variable {α : Type*} {S : Finset α} {F : α → Mask}
  {R : Mask → α → Mask} {D : Mask → Mask} {U : Mask} {M C n : ℕ}

def SpreadAt (S : Finset α) (F : α → Mask) (C n : ℕ) : Prop :=
  ∀ E : Mask, (S.filter fun i => E ⊆ F i).card ^ 2 * weight E ≤ (C*n)^2

structure Cut (S : Finset α) (F : α → Mask) (R : Mask → α → Mask)
    (D : Mask → Mask) : Prop where
  sub : ∀ W, ∀ i ∈ S, R W i ⊆ F i
  off : ∀ W, ∀ i ∈ S, Disjoint W (R W i)
  recover : ∀ W, ∀ i ∈ S, ∃ j ∈ S, F j ⊆ W ∪ R W i
  witness : ∀ V, D V = ∅ ∨ ∃ i ∈ S, D V = F i
  key : ∀ W, ∀ i ∈ S, R W i ⊆ D (W ∪ R W i)

/-- Minimize the cardinality of the uncovered part, not the mass of its
preimages. The chosen representative in V is independent of W and i. -/
theorem cut_exists (S : Finset α) (F : α → Mask) :
    ∃ R D, Cut S F R D := by
  have pick (W : Mask) (i : α) (hi : i ∈ S) :
      ∃ E : Mask, (∃ j ∈ S, E = F j \ W ∧ F j ⊆ W ∪ F i) ∧
        ∀ k ∈ S, F k ⊆ W ∪ F i → E.card ≤ (F k \ W).card := by
    let A := S.filter fun j => F j ⊆ W ∪ F i
    have h : A.Nonempty := ⟨i,mem_filter.mpr ⟨hi,subset_union_right⟩⟩
    obtain ⟨j,hj,hm⟩ := A.exists_min_image (fun j => (F j \ W).card) h
    obtain ⟨hj',hf⟩ := mem_filter.mp hj
    exact ⟨F j \ W,⟨j,hj',rfl,hf⟩,fun k hk ht => hm k (mem_filter.mpr ⟨hk,ht⟩)⟩
  choose! R hr hm using pick
  have chooseD (V : Mask) : ∃ E : Mask, (E = ∅ ∨ ∃ i ∈ S, E = F i) ∧
      ((∃ i ∈ S, F i ⊆ V) → ∃ i ∈ S, E = F i ∧ F i ⊆ V) := by
    by_cases h : ∃ i ∈ S, F i ⊆ V
    · obtain ⟨i,hi,hf⟩ := h
      exact ⟨F i,Or.inr ⟨i,hi,rfl⟩,fun _ => ⟨i,hi,rfl,hf⟩⟩
    exact ⟨∅,Or.inl rfl,fun he => (h he).elim⟩
  choose D hd hv using chooseD
  have sub (W : Mask) (i) (hi : i ∈ S) : R W i ⊆ F i := by
    obtain ⟨j,_,he,hj⟩ := hr W i hi
    rw [he]
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    exact (mem_union.mp (hj ha)).resolve_left hb
  have recov (W : Mask) (i) (hi : i ∈ S) : ∃ j ∈ S, F j ⊆ W ∪ R W i := by
    obtain ⟨j,hj,he,_⟩ := hr W i hi
    rw [he]
    refine ⟨j,hj,?_⟩
    intro p hp
    by_cases h : p ∈ W
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  refine ⟨R,D,sub,?_,recov,hd,?_⟩
  · intro W i hi
    obtain ⟨j,_,he,_⟩ := hr W i hi
    rw [he]
    exact disjoint_left.mpr fun _ h hp => (mem_sdiff.mp hp).2 h
  intro W i hi
  obtain ⟨j,hj,he,hj'⟩ := hv _ (recov W i hi)
  have hsub : F j \ W ⊆ R W i := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    exact (mem_union.mp (hj' ha)).resolve_left hb
  have hc := hm W i hi j hj (hj'.trans (union_subset_union (Subset.refl _) (sub W i hi)))
  rw [he,← eq_of_subset_of_card_le hsub hc]
  exact sdiff_subset

def kept (S : Finset α) (R : Mask → α → Mask) (M : ℕ) (W : Mask) :=
  S.filter fun i => weight (R W i) ≤ M

def lost (S : Finset α) (R : Mask → α → Mask) (M : ℕ) (W : Mask) :=
  S.filter fun i => M < weight (R W i)

lemma Cut.next_spread (cut : Cut S F R D) (hs : SpreadAt S F C n) (M : ℕ) (W : Mask) :
    SpreadAt (kept S R M W) (R W) C n := by
  intro E
  apply le_trans _ (hs E)
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card ?_) _)
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  have hi' := (mem_filter.mp h).1
  exact mem_filter.mpr ⟨hi',h'.trans (cut.sub W i hi')⟩

lemma Cut.next_hit (cut : Cut S F R D) (M : ℕ) (W V : Mask) :
    hit (kept S R M W) (R W) V ≤ hit S F (W ∪ V) := by
  by_cases h : ∃ i ∈ kept S R M W, R W i ⊆ V
  · obtain ⟨i,hi,hsub⟩ := h
    obtain ⟨j,hj,hj'⟩ := cut.recover W i (mem_filter.mp hi).1
    have good : ∃ j ∈ S, F j ⊆ W ∪ V :=
      ⟨j,hj,hj'.trans (union_subset_union (Subset.refl _) hsub)⟩
    simpa only [hit,good,↓reduceIte] using hit_le_one (kept S R M W) (R W) V
  simpa only [hit,h,↓reduceIte] using hit_nonneg S F (W ∪ V)

lemma Cut.reconstruct (cut : Cut S F R D) {W : Mask} {i : α} (hi : i ∈ S) :
    (W ∪ R W i) \ R W i = W := by
  ext p
  have hd : p ∈ W → p ∉ R W i := fun hp => disjoint_left.mp (cut.off W i hi) hp
  simp only [mem_sdiff,mem_union]
  tauto

end RuzsaOrbit.Spread

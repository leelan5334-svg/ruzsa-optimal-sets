import RuzsaOrbit.Mask

/-! A conditional-expectation proof of the disjoint-colour-class argument.
No random variables on an infinite probability space are used. -/

noncomputable section
namespace RuzsaOrbit.Spread
open Finset
open scoped Classical

variable {α : Type*} {k : ℕ}

def Apart (S : Finset α) (F : α → Mask) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j)

def hit (S : Finset α) (F : α → Mask) (W : Mask) : ℝ :=
  if ∃ i ∈ S, F i ⊆ W then 1 else 0

lemma hit_le_one (S : Finset α) (F : α → Mask) (W : Mask) : hit S F W ≤ 1 := by
  unfold hit
  split <;> norm_num

lemma hit_nonneg (S : Finset α) (F : α → Mask) (W : Mask) : 0 ≤ hit S F W := by
  unfold hit
  split <;> norm_num

lemma hit_mono {U V : Mask} (S : Finset α) (F : α → Mask) (h : U ⊆ V) :
    hit S F U ≤ hit S F V := by
  by_cases he : ∃ i ∈ S, F i ⊆ U
  · obtain ⟨i,hi,hf⟩ := he
    have hv : ∃ i ∈ S, F i ⊆ V := ⟨i,hi,hf.trans h⟩
    simpa only [hit,ite_eq_left_iff,hv,↓reduceIte] using hit_le_one S F U
  simpa only [hit,he,↓reduceIte] using hit_nonneg S F V

/-- Add each new element to the class with the largest marginal gain. -/
theorem score (hk : 0 < k) (U : Mask) (f : Mask → ℝ) :
    ∃ W : Fin k → Mask, (∀ i, W i ⊆ U) ∧ Apart univ W ∧
      (k:ℝ) * mean U (k:ℝ)⁻¹ f ≤ ∑ i, f (W i) := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨fun _ => ∅,by simp,?_,?_⟩
    · simp [Apart]
    simp
  | @insert a U ha ih =>
    let g := fun V : Mask => f (insert a V) - f V
    obtain ⟨W,hw,hd,hs⟩ := ih (fun V => f V + (k:ℝ)⁻¹ * g V)
    obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => g (W j))
      ⟨⟨0,hk⟩,mem_univ _⟩
    let T := fun j : Fin k => if i = j then insert a (W j) else W j
    refine ⟨T,?_,?_,?_⟩
    · intro j
      unfold T
      split
      · exact insert_subset_insert _ (hw j)
      exact (hw j).trans (subset_insert _ _)
    · intro j hj l hl hne
      have hn (v : Fin k) : a ∉ W v := fun h => ha (hw v h)
      have hh := disjoint_left.mp (hd j hj l hl hne)
      apply disjoint_left.mpr
      intro x hx hy
      by_cases he : x = a
      · subst x
        by_cases hij : i = j
        · have hil : i ≠ l := hij ▸ hne
          simp [T,hil,hn] at hy
        simp [T,hij,hn] at hx
      have forget (v : Fin k) (h : x ∈ T v) : x ∈ W v := by
        unfold T at h
        split at h
        · exact (mem_insert.mp h).resolve_left he
        exact h
      exact hh (forget j hx) (forget l hy)
    · have hsum : (∑ j, g (W j)) ≤ (k:ℝ) * g (W i) := by
        simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
          sum_le_sum (s := univ) hi
      have hav : (k:ℝ)⁻¹ * (∑ j, g (W j)) ≤ g (W i) :=
        (inv_mul_le_iff₀ (by positivity : 0 < (k:ℝ))).mpr hsum
      have hid : mean (insert a U) (k:ℝ)⁻¹ f =
          mean U (k:ℝ)⁻¹ (fun V => f V + (k:ℝ)⁻¹ * g V) := by
        unfold g
        rw [mean_insert ha,mean_add,mean_mul,mean_sub]
        ring
      have ht : (∑ j, f (T j)) = (∑ j, f (W j)) + g (W i) := by
        calc
          _ = ∑ j, (f (W j) + if i = j then g (W j) else 0) := by
            refine sum_congr rfl fun j _ => ?_
            by_cases he : i = j <;> simp [T,g,he]
          _ = _ := by rw [sum_add_distrib,Fintype.sum_ite_eq]
      rw [ht,hid]
      rw [sum_add_distrib,← Finset.mul_sum] at hs
      exact hs.trans (add_le_add le_rfl hav)

/-- Sufficiently high hit probability yields k pairwise disjoint members
of the family. The indices are distinct because each original set is nonempty. -/
theorem pack {S : Finset α} {F : α → Mask} (hk : 0 < k) (U : Mask)
    (hne : ∀ i ∈ S, (F i).Nonempty)
    (h : (k:ℝ) - 1 < k * mean U (k:ℝ)⁻¹ (hit S F)) :
    ∃ T ⊆ S, T.card = k ∧ Apart T F := by
  obtain ⟨W,_,hd,hs⟩ := score hk U (hit S F)
  have good (i : Fin k) : ∃ a ∈ S, F a ⊆ W i := by
    by_contra hn
    have hz : hit S F (W i) = 0 := by simp [hit,hn]
    have hle : 1 - hit S F (W i) ≤ ∑ j, (1 - hit S F (W j)) :=
      single_le_sum (fun j _ => sub_nonneg.mpr (hit_le_one S F (W j))) (mem_univ i)
    rw [hz,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
    linarith
  choose a ha hsub using good
  have sep (i j) (hne : i ≠ j) : Disjoint (F (a i)) (F (a j)) :=
    (hd i (mem_univ _) j (mem_univ _) hne).mono (hsub i) (hsub j)
  have hin : Function.Injective a := by
    intro i j he
    by_contra hne'
    obtain ⟨x,hx⟩ := hne (a i) (ha i)
    exact disjoint_left.mp (sep i j hne') hx (he ▸ hx)
  refine ⟨univ.image a,?_,by rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin],?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ha i
  intro x hx y hy hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact sep i j (fun e => hn (congrArg a e))

end RuzsaOrbit.Spread

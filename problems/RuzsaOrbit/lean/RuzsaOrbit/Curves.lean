import RuzsaOrbit.Core
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! An elementary uniform bound, independent of the sharper literature
constant. Three parabolas in a prime field suffice for the vector model. -/

namespace RuzsaOrbit.Curves
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

/-- A nonsquare parameter avoiding the three exceptional coefficients. -/
theorem choose (hq : 10 ≤ Fintype.card K) (hchar : ringChar K ≠ 2) :
    ∃ t : K, ¬IsSquare t ∧ t ≠ -1 ∧ t ≠ -3 ∧ t ≠ (-3)⁻¹ := by
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare hchar
  have hv₀ : v ≠ 0 := by rintro rfl; exact hv IsSquare.zero
  let T := (univ : Finset K).erase 0
  let B : Finset K := {-1,-3,(-3)⁻¹}
  let f := fun x : K => v*x^2
  by_contra! hf
  have hm (x : K) (hx : x ∈ T) : f x ∈ B := by
    have hx₀ := (mem_erase.mp hx).1
    have hn : ¬IsSquare (f x) := by
      intro h
      have := h.div (show IsSquare (x^2) from ⟨x,pow_two _⟩)
      exact hv (by simpa [f,hx₀] using this)
    simp only [B,mem_insert,mem_singleton]
    specialize hf (f x) hn
    tauto
  have ht : T.card ≤ B.card*2 := by
    apply fibres f hm
    intro y _
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
    have neg {x z : K} (hx : f x = y) (hz : f z = y) (hne : x ≠ z) : x = -z := by
      have hs := mul_left_cancel₀ hv₀ (hx.trans hz.symm)
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left hne
    have h₁ := neg (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
    have h₂ := neg (mem_filter.mp ha).2 (mem_filter.mp hc).2 hac
    exact hbc (neg_injective (h₁.symm.trans h₂))
  have hb : B.card ≤ 3 := by
    unfold B
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  have he : T.card+1 = Fintype.card K :=
    (card_erase_add_one (mem_univ (0:K))).trans card_univ
  omega

theorem square_product {a b : K} (ha : ¬IsSquare a) (hb : ¬IsSquare b) :
    IsSquare (a*b) := by
  by_contra hn
  have h := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr ha,
    quadraticChar_neg_one_iff_not_isSquare.mpr hb] at h
  norm_num at h

def coeff (t : K) : Finset K := {2,1+t,1+t⁻¹}

omit [Fintype K] in
theorem coeff_add {t : K} (h₂ : (2:K) ≠ 0) (h₀ : t ≠ 0) (h₁ : t ≠ -1)
    (h₃ : t ≠ -3) (h₄ : t ≠ (-3)⁻¹) (a : K) (ha : a ∈ coeff t)
    (b : K) (hb : b ∈ coeff t) : a+b ≠ 0 := by
  have hi₁ : t⁻¹ ≠ -1 := by
    intro h
    exact h₁ (by simpa using congrArg Inv.inv h)
  have hi₃ : t⁻¹ ≠ -3 := by
    intro h
    exact h₄ (by simpa using congrArg Inv.inv h)
  have hleft : 1+t ≠ 0 := fun he => h₁ (by linear_combination he)
  have hright : 1+t⁻¹ ≠ 0 := fun he => hi₁ (by linear_combination he)
  have hsum : 1+t + (1+t⁻¹) ≠ 0 := by
    intro he
    apply pow_ne_zero 2 hleft
    field_simp at he
    linear_combination he
  simp only [coeff,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · rw [← two_mul]; exact mul_ne_zero h₂ h₂
  · intro h; exact h₃ (by linear_combination h)
  · intro h; exact hi₃ (by linear_combination h)
  · intro h; exact h₃ (by linear_combination h)
  · rw [← two_mul]; exact mul_ne_zero h₂ hleft
  · exact hsum
  · intro h; exact hi₃ (by linear_combination h)
  · rw [add_comm]; exact hsum
  · rw [← two_mul]; exact mul_ne_zero h₂ hright

def plane (T : Finset K) : Finset (K × K) :=
  univ.filter fun z => ∃ a ∈ T, z.2 = a*z.1^2

theorem plane_mem {T : Finset K} {z : K × K} :
    z ∈ plane T ↔ ∃ a ∈ T, z.2 = a*z.1^2 := by
  simp only [plane,mem_filter,mem_univ,true_and]

theorem solve {t : K} (ht : t ≠ 0) (ht' : 1+t ≠ 0) (s w r : K)
    (hr : r^2 = t*(w-s^2)) (T : Finset K) (hl : 1+t ∈ T) (hh : 1+t⁻¹ ∈ T) :
    ∃ x ∈ plane T, ∃ y ∈ plane T, x+y = (s,w) := by
  let a := (s+r)/(1+t)
  let b := (t*s-r)/(1+t)
  refine ⟨(a,(1+t)*a^2),plane_mem.mpr ⟨_,hl,rfl⟩,
    (b,(1+t⁻¹)*b^2),plane_mem.mpr ⟨_,hh,rfl⟩,Prod.ext ?_ ?_⟩
  · change a+b = s
    unfold a b
    field_simp
    ring
  · change (1+t)*a^2 + (1+t⁻¹)*b^2 = w
    unfold a b
    field_simp
    linear_combination (1+t)^2*hr

theorem plane_cover {t : K} (h₂ : (2:K) ≠ 0) (ht : ¬IsSquare t) (ht' : t ≠ -1)
    (s w : K) : ∃ x ∈ plane (coeff t), ∃ y ∈ plane (coeff t), x+y = (s,w) := by
  by_cases h : IsSquare (w-s^2)
  · obtain ⟨r,hr⟩ := h
    apply solve (t := 1) one_ne_zero (by simpa [one_add_one_eq_two] using h₂) _ _ r
    · rw [one_mul,hr,pow_two]
    · simp [coeff,one_add_one_eq_two]
    · simp [coeff,one_add_one_eq_two]
  · obtain ⟨r,hr⟩ := square_product ht h
    have hn : t ≠ 0 := by rintro rfl; exact ht IsSquare.zero
    have hp : 1+t ≠ 0 := fun he => ht' (by linear_combination he)
    exact solve hn hp s w r (by rw [hr,pow_two]) _ (by simp [coeff]) (by simp [coeff])

def possible (S : Finset (K × K)) (w : K × K) :=
  S.filter fun z => w - z ∈ S

omit [Fintype K] in
theorem possible_mem {S : Finset (K × K)} {w z : K × K} :
    z ∈ possible S w ↔ z ∈ S ∧ w-z ∈ S := mem_filter

def parts (a b : K) (w : K × K) :=
  univ.filter fun z : K × K => z.2 = a*z.1^2 ∧ w.2-z.2 = b*(w.1-z.1)^2

theorem parts_bound {a b : K} (h : a+b ≠ 0) (w : K × K) :
    (parts a b w).card ≤ 2 := by
  have eq {x y : K × K} (hx : x ∈ parts a b w) (hy : y ∈ parts a b w)
      (hd : x ≠ y) : (a+b)*(x.1+y.1) = 2*b*w.1 := by
    obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
    obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
    have hn : x.1 ≠ y.1 := by
      intro he
      exact hd (Prod.ext he (by rw [hx₁,hy₁,he]))
    have he : (x.1-y.1)*((a+b)*(x.1+y.1)-2*b*w.1) = 0 := by
      linear_combination -hx₁-hx₂+hy₁+hy₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn))
  by_contra! hh
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hh
  have he := add_left_cancel (mul_left_cancel₀ h ((eq hx hy hxy).trans (eq hx hz hxz).symm))
  exact hyz (Prod.ext he (by rw [(mem_filter.mp hy).2.1,(mem_filter.mp hz).2.1,he]))

theorem possible_bound {t : K} (hc : ∀ a ∈ coeff t, ∀ b ∈ coeff t, a+b ≠ 0)
    (w : K × K) : (possible (plane (coeff t)) w).card ≤ 18 := by
  let T := coeff t ×ˢ coeff t
  let f := fun q : K × K => parts q.1 q.2 w
  have ht : (coeff t).card ≤ 3 := by
    unfold coeff
    exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  have hT : T.card ≤ 9 := by rw [card_product]; exact Nat.mul_le_mul ht ht
  have sub : possible (plane (coeff t)) w ⊆ T.biUnion f := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
    obtain ⟨a,ha,he⟩ := plane_mem.mp hz₁
    obtain ⟨b,hb,he'⟩ := plane_mem.mp hz₂
    exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
      mem_filter.mpr ⟨mem_univ _,he,he'⟩⟩
  calc
    _ ≤ ∑ q ∈ T, (f q).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _q ∈ T, 2 := sum_le_sum (fun q hq =>
      parts_bound (hc _ (mem_product.mp hq).1 _ (mem_product.mp hq).2) _)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega

theorem vector_basis {p : ℕ} [Fact p.Prime] (hp : 10 ≤ p) :
    ∃ S : Finset (Z p × Z p), (∀ w, ∃ x ∈ S, ∃ y ∈ S, x+y = w) ∧
      ∀ w, (possible S w).card ≤ 18 := by
  have hc : ringChar (Z p) ≠ 2 := by rw [ringChar.eq (Z p) p]; omega
  have h₂ : (2 : Z p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr h
  obtain ⟨t,ht,h₁,h₃,h₄⟩ := choose (K := Z p) (by rw [ZMod.card]; exact hp) hc
  have h₀ : t ≠ 0 := by rintro rfl; exact ht IsSquare.zero
  exact ⟨plane (coeff t),fun w => plane_cover h₂ ht h₁ w.1 w.2,
    possible_bound (coeff_add h₂ h₀ h₁ h₃ h₄)⟩

end
end RuzsaOrbit.Curves

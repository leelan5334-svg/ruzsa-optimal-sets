import RuzsaOrbit.Counting
import RuzsaOrbit.Carry

/-! Explicit finite lower bounds, followed by elimination of the
subpolynomial term by splitting prime factors at a constant threshold. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section

theorem totient_lower (m : ℕ) : m ≤ 2^omegaCount m * m.totient := by
  have hp (p : ℕ) (h : p ∈ m.primeFactors) : 2 ≤ p := (Nat.mem_primeFactors.mp h).1.two_le
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    prod_pos fun p h => Nat.sub_pos_of_lt (hp p h)
  have he : (∏ p ∈ m.primeFactors, p) ≤ 2^omegaCount m * ∏ p ∈ m.primeFactors, (p-1) := by
    unfold omegaCount
    rw [← prod_const,← prod_mul_distrib]
    gcongr with p h
    have := hp p h
    omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors]
  exact (Nat.mul_le_mul_left m.totient he).trans_eq (by ring)

theorem finite_bound (m : ℕ) [NeZero m] :
    m^3 ≤ 16 * R m ^ 9 * 64^omegaCount m * count m ^ 2 := by
  calc
    _ = m*m^2 := by ring
    _ ≤ m*(2^omegaCount m * m.totient)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (totient_lower m) _)
    _ = (2^omegaCount m)^2*(m*m.totient^2) := by ring
    _ ≤ (2^omegaCount m)^2*(16 * R m ^ 9 * 16^omegaCount m * count m ^ 2) :=
      Nat.mul_le_mul_left _ (totient_bound m)
    _ = _ := by
      rw [show 64^omegaCount m = (2^omegaCount m)^2*16^omegaCount m by
        rw [← pow_mul,mul_comm (omegaCount m),pow_mul,← mul_pow]; norm_num]
      ring

theorem absolute_bound (m : ℕ) [NeZero m] :
    m^3 ≤ (16*4608^9) * 64^omegaCount m * count m ^ 2 := by
  apply le_trans (finite_bound m)
  have := Carry.uniform m
  gcongr

theorem small_factor (m b : ℕ) [NeZero m] (hb : 1 ≤ b) :
    b^omegaCount m ≤ b^b*m := by
  let S := m.primeFactors.filter (· < b)
  let T := m.primeFactors.filter (fun p => ¬ p < b)
  have hs : S.card ≤ b := by
    have h : S ⊆ range b := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    simpa using card_le_card h
  have ht : (∏ _p ∈ T, b) ≤ m := by
    apply le_trans _ (Nat.le_of_dvd (NeZero.pos m) (weight_dvd
      (show T ⊆ m.primeFactors from filter_subset _ _)))
    unfold weight
    gcongr with p h
    exact le_of_not_gt (mem_filter.mp h).2
  have he : S.card + T.card = omegaCount m := card_filter_add_card_filter_not (· < b)
  rw [prod_const] at ht
  rw [← he,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb hs) ht

/-- The constant can be held fixed once k is chosen. -/
def loss (k : ℕ) := (16*4608^9)^k * (64^k)^(64^k)

theorem power_bound (k m : ℕ) [NeZero m] (hk : 1 ≤ k) :
    m^(3*k-1) ≤ loss k * count m ^ (2*k) := by
  have hb := Nat.pow_le_pow_left (absolute_bound m) k
  have hw : (64^omegaCount m)^k ≤ (64^k)^(64^k) * m := by
    rw [← pow_mul,mul_comm (omegaCount m),pow_mul]
    exact small_factor _ _ (Nat.one_le_pow _ _ (by decide))
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos m)
  calc
    _ = (m^3)^k := by rw [← pow_succ,Nat.sub_add_cancel (by omega),pow_mul]
    _ ≤ _ := hb
    _ = (16*4608^9)^k * (64^omegaCount m)^k * (count m ^ 2)^k := by
      rw [mul_pow,mul_pow]
    _ ≤ (16*4608^9)^k * ((64^k)^(64^k)*m) * (count m ^ 2)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ = _ := by unfold loss; rw [pow_mul (count m)]; ring

end
end RuzsaOrbit

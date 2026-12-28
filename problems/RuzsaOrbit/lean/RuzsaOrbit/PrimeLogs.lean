import RuzsaOrbit.Support
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A finite first-moment estimate for prime divisors. Counting their
multiples simultaneously avoids any prime-distribution theorem. -/

noncomputable section
namespace RuzsaOrbit.Divisors
open Finset Real

variable {P : Finset ℕ} {m X : ℕ}

def primeSet (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

lemma weight_pos (h : primeSet P) : 0 < weight P :=
  prod_pos fun p hp => (h p hp).pos

lemma weight_log (h : primeSet P) : log (weight P) = ∑ p ∈ P, log p := by
  rw [weight,Nat.cast_prod]
  exact log_prod fun p hp => Nat.cast_ne_zero.mpr (h p hp).ne_zero

lemma prime_subset (h : primeSet P) {Q : Finset ℕ} (hs : Q ⊆ P) : primeSet Q :=
  fun p hp => h p (hs hp)

lemma weight_injective (h : primeSet P) : Set.InjOn weight ↑P.powerset := by
  have sub {T V : Finset ℕ} (ht : T ⊆ P) (hv : V ⊆ P) (he : weight T = weight V) :
      T ⊆ V := by
    intro p hp
    by_contra hn
    have hd : p ∣ weight V := he ▸ (show p ∣ weight T from dvd_prod_of_mem (fun x => x) hp)
    have hc : p.Coprime (weight V) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (h p (ht hp)) (h q (hv hq))).mpr (fun e => hn (e ▸ hq))
    exact (h p (ht hp)).coprime_iff_not_dvd.mp hc hd
  intro T ht V hv he
  exact Subset.antisymm (sub (mem_powerset.mp ht) (mem_powerset.mp hv) he)
    (sub (mem_powerset.mp hv) (mem_powerset.mp ht) he.symm)

lemma simultaneous (h : primeSet P) (X : ℕ) :
    (∑ p ∈ P, ((X/p:ℕ):ℝ)*log p) ≤ X * log X := by
  have each (n : ℕ) (hn : n ∈ Ioc 0 X) :
      (∑ p ∈ P, if p ∣ n then log (p:ℝ) else 0) ≤ log X := by
    let Q := P.filter fun p => p ∣ n
    obtain ⟨hn',hnx⟩ := mem_Ioc.mp hn
    have hq : Q ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hp',hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨h p hp',hd,hn'.ne'⟩
    have hq' := prime_subset h (show Q ⊆ P from filter_subset _ _)
    rw [← sum_filter,← weight_log hq']
    exact log_le_log (by exact_mod_cast weight_pos hq')
      (by exact_mod_cast (Nat.le_of_dvd hn' (weight_dvd hq)).trans hnx)
  calc
    _ = ∑ p ∈ P, ∑ n ∈ Ioc 0 X, if p ∣ n then log (p:ℝ) else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
    _ = ∑ n ∈ Ioc 0 X, ∑ p ∈ P, if p ∣ n then log (p:ℝ) else 0 := sum_comm
    _ ≤ ∑ _n ∈ Ioc 0 X, log X := sum_le_sum each
    _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

lemma log_cost (h : primeSet P) (X : ℕ) :
    X * (∑ p ∈ P, log (p:ℝ)/p) ≤ X * log X + log (weight P) := by
  rw [weight_log h,Finset.mul_sum]
  refine le_trans ?_ (add_le_add_left (simultaneous h X) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' := (h p hp).pos
  have he : (X:ℝ) ≤ (p:ℝ) * (((X/p:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ X hp').le
  rw [← add_one_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)).trans_eq (by ring)

lemma factors (m : ℕ) : primeSet m.primeFactors :=
  fun _ hp => (Nat.mem_primeFactors.mp hp).1

lemma cost (hm : 0 < m) (hx : 0 < X) (hl : log m ≤ X) (hx' : 1 ≤ log X) :
    (∑ p ∈ m.primeFactors, log (p:ℝ)/p) ≤ 2 * log X := by
  have hu : log (weight m.primeFactors) ≤ log m := by
    apply log_le_log (by exact_mod_cast weight_pos (factors m))
    exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hx0 : 0 < (X:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hx0).mp
  linarith only [log_cost (factors m) X,hu,hl,mul_le_mul_of_nonneg_left hx' hx0.le]

end RuzsaOrbit.Divisors

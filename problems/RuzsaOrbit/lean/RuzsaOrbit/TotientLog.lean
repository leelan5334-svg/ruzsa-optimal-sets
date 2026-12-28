import RuzsaOrbit.DivisorMass
import RuzsaOrbit.Linear

/-! An elementary logarithmic corollary with no external estimates on
primes or on Euler's totient. The numerical constant is deliberately coarse. -/

noncomputable section
namespace RuzsaOrbit.Divisors
open Finset Real

variable {n m X : ℕ}

def correction (p : ℕ) : ℝ := (p:ℝ)^2 / (((p:ℝ)-1)*(p+1))

lemma correction_ge {p : ℕ} (hp : 2 ≤ p) : 1 ≤ correction p := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  rw [correction,le_div_iff₀ (by have := sub_pos.mpr hp'; positivity)]
  nlinarith

lemma correction_interval (hn : 1 ≤ n) :
    (∏ i ∈ Icc 2 n, correction i) = 2*(n:ℝ)/(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = (∅ : Finset ℕ) by decide]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega),ih,correction,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp

lemma correction_bound (hm : 0 < m) : (∏ p ∈ m.primeFactors, correction p) ≤ 2 := by
  have sub : m.primeFactors ⊆ Icc 2 m := by
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨h.two_le,Nat.le_of_dvd hm hd⟩
  apply le_trans (prod_le_prod_of_subset_of_one_le₀ sub
    (fun i hi => zero_le_one.trans (correction_ge (mem_Icc.mp (sub hi)).1))
    (fun i hi _ => correction_ge (mem_Icc.mp hi).1))
  rw [correction_interval hm,div_le_iff₀ (by positivity)]
  linarith

lemma totient_factor (m : ℕ) :
    (m:ℝ) = m.totient * ((∏ p ∈ m.primeFactors, correction p) * mass m.primeFactors) := by
  have hc (p) (hp : p ∈ m.primeFactors) :
      correction p * (1+(p:ℝ)⁻¹) = (p:ℝ) / ((p-1:ℕ):ℝ) := by
    have h := (factors m p hp).two_le
    have hp' : 1 < (p:ℝ) := by exact_mod_cast h
    have hpos := sub_pos.mpr hp'
    have hn : 0 < (p:ℝ) := by linarith
    rw [correction,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    field_simp
  have hd : 0 < ∏ p ∈ m.primeFactors, ((p-1:ℕ):ℝ) := by
    apply prod_pos
    intro p hp
    exact_mod_cast Nat.sub_pos_of_lt (factors m p hp).one_lt
  rw [mass,← prod_mul_distrib,prod_congr rfl hc,prod_div_distrib,
    ← mul_div_assoc,eq_div_iff hd.ne']
  simpa only [Nat.cast_mul,Nat.cast_prod] using
    congrArg (fun z : ℕ => (z:ℝ)) (Nat.totient_mul_prod_primeFactors m).symm

lemma log_four : 1 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num at *
  linarith

/-- An explicit threshold and a coarse numerical constant. -/
theorem loglog_bound (hm : 0 < m) (hl : 5 ≤ log m) :
    (m:ℝ) ≤ 40 * m.totient * log (log m) := by
  let X := ⌈log m⌉₊ + 4
  have hx : 0 < X := by unfold X; omega
  have hlx : log m ≤ (X:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hx' : 1 ≤ log X :=
    log_four.trans (log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ X by unfold X; omega)))
  have hX : (X:ℝ) ≤ 2 * log m := by
    unfold X
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith [Nat.ceil_lt_add_one (log_natCast_nonneg m)]
  have hu : log X ≤ 2 * log (log m) := by
    have hp : 0 < log m := by linarith
    have hm' := log_le_log (show 0 < (X:ℝ) by positivity) hX
    rw [log_mul (by norm_num) hp.ne'] at hm'
    linarith only [hm',log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ log m by linarith)]
  calc
    (m:ℝ) = _ := totient_factor m
    _ ≤ m.totient * (2 * mass m.primeFactors) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (correction_bound hm) (mass_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ m.totient * (2 * (10 * (2 * log (log m)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((mass_bound hm hx hlx hx').trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
        (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring

end RuzsaOrbit.Divisors

namespace RuzsaOrbit
open Real

/-- The m^(3/2)/log log m bound, uniformly for log m ≥ 5. -/
theorem orbit_loglog :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ [NeZero m], 5 ≤ log m →
      c * m * √(m:ℝ) / log (log m) ≤ (count m:ℝ) := by
  obtain ⟨c,hc,h⟩ := uniform_totient
  refine ⟨c/40,by positivity,?_⟩
  intro m _ hm
  have hl : 0 < log (log m) := log_pos (by linarith)
  rw [div_le_iff₀ hl]
  calc
    _ ≤ c/40 * (40*m.totient*log (log m)) * √(m:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Divisors.loglog_bound (NeZero.pos m) hm) (by positivity))
        (by positivity)
    _ = (c*√(m:ℝ)*m.totient) * log (log m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h m) hl.le

end RuzsaOrbit

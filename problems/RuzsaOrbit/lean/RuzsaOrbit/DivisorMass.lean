import RuzsaOrbit.PrimeLogs

/-! The reciprocal weights of squarefree divisors. At least half of
their mass lies below a polynomial in the chosen cutoff X. -/

noncomputable section
namespace RuzsaOrbit.Divisors
open Finset Real

variable {P : Finset ℕ} {p X m : ℕ}

def mass (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1+(p:ℝ)⁻¹)
def moment (P : Finset ℕ) : ℝ :=
  ∑ T ∈ P.powerset, log (weight T) * (weight T:ℝ)⁻¹

lemma mass_eq (P : Finset ℕ) :
    mass P = ∑ T ∈ P.powerset, (weight T:ℝ)⁻¹ := by
  rw [mass,prod_one_add]
  simp only [weight,Nat.cast_prod,prod_inv_distrib]

lemma mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := by
  rw [mass_eq]
  exact sum_nonneg fun _ _ => by positivity

lemma moment_insert (h : primeSet P) (hp : p.Prime) (hn : p ∉ P) :
    moment (insert p P) = (1+(p:ℝ)⁻¹)*moment P + (log p / p)*mass P := by
  have each (T) (ht : T ∈ P.powerset) :
      log (weight (insert p T)) * (weight (insert p T):ℝ)⁻¹ =
      (p:ℝ)⁻¹ * (log (weight T) * (weight T:ℝ)⁻¹) +
        log p / p * (weight T:ℝ)⁻¹ := by
    have hs := mem_powerset.mp ht
    have he : weight (insert p T) = p*weight T := prod_insert (fun hh => hn (hs hh))
    have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (weight T:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (weight_pos (prime_subset h hs)).ne'
    rw [he,Nat.cast_mul,log_mul hp0 ht0,mul_inv,div_eq_mul_inv]
    ring
  rw [moment,sum_powerset_insert hn,sum_congr rfl each,sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← mass_eq]
  unfold moment
  ring

lemma moment_bound (h : primeSet P) :
    moment P ≤ mass P * (∑ p ∈ P, log (p:ℝ)/p) := by
  induction P using Finset.induction_on with
  | empty => simp [moment,weight]
  | @insert p P hn ih =>
    have hp := h p (mem_insert_self _ _)
    have hs := prime_subset h (subset_insert p P)
    have ha : 0 ≤ log (p:ℝ)/p := div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)
    have hmn := mass_nonneg P
    rw [moment_insert hs hp hn,show mass (insert p P) = (1+(p:ℝ)⁻¹)*mass P from prod_insert hn,
      sum_insert hn]
    have hh := mul_le_mul_of_nonneg_left (ih hs) (by positivity : 0 ≤ 1+(p:ℝ)⁻¹)
    linarith only [hh,show 0 ≤ (p:ℝ)⁻¹ * (log p / p) * mass P by positivity]

lemma small_divisors (h : primeSet P) (Y : ℕ) :
    (∑ T ∈ P.powerset with weight T ≤ Y, (weight T:ℝ)⁻¹) ≤ 1 + log Y := by
  have hs : (∑ i ∈ Icc 1 Y, (i:ℝ)⁻¹) ≤ 1 + log Y := by
    have := harmonic_le_one_add_log Y
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  apply le_trans _ hs
  apply sum_le_sum_of_injOn weight
  · exact (weight_injective h).mono (coe_subset.mpr (filter_subset _ _))
  · intro t ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hb⟩ := mem_filter.mp hT
    exact mem_Icc.mpr ⟨weight_pos (prime_subset h (mem_powerset.mp hp)),hb⟩
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => by positivity

lemma truncate_mass (h : primeSet P) (X : ℕ) :
    4 * log X * mass P ≤ 4 * log X * (1 + 4 * log X) + moment P := by
  have low := mul_le_mul_of_nonneg_left (small_divisors h (X^4))
    (show 0 ≤ 4*log X by have := log_natCast_nonneg X; positivity)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at low
  apply le_trans _ (add_le_add_left low (moment P))
  rw [mass_eq,moment,Finset.mul_sum,Finset.mul_sum,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (log_natCast_nonneg _) (by positivity))
  rw [zero_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hle : X^4 ≤ weight T := by omega
  by_cases hx : X = 0
  · rw [hx,Nat.cast_zero,log_zero,mul_zero]
    exact log_natCast_nonneg _
  have hl := log_le_log (show 0 < ((X^4:ℕ):ℝ) by positivity) (Nat.cast_le.mpr hle)
  rwa [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hl

theorem mass_bound (hm : 0 < m) (hx : 0 < X) (hl : log m ≤ X) (hx' : 1 ≤ log X) :
    mass m.primeFactors ≤ 10 * log X := by
  let P := m.primeFactors
  have hu : moment P ≤ mass P * (2*log X) := (moment_bound (factors m)).trans
    (mul_le_mul_of_nonneg_left (cost hm hx hl hx') (mass_nonneg _))
  have ht := truncate_mass (factors m) X
  have hp : 0 < log X := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  change _ * mass P ≤ _
  change 4 * log X * mass P ≤ _ + moment P at ht
  nlinarith only [ht,hu,mul_le_mul_of_nonneg_left hx' hp.le]

end RuzsaOrbit.Divisors

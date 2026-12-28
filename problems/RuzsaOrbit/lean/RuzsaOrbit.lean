import RuzsaOrbit.Growth
import RuzsaOrbit.Prime
import RuzsaOrbit.TotientLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The number of distinct optimal sets is at least m^(3/2-o(1)).
No assertion about the existence of a matching upper bound or monotonicity. -/

namespace RuzsaOrbit
open Finset Real Filter
open scoped Classical Topology
noncomputable section

/-- The value at zero is only a convention for limits over the naturals. -/
def N (m : ℕ) : ℕ := if h : m = 0 then 0 else @count m ⟨h⟩

theorem N_eq (m : ℕ) [NeZero m] : N m = count m := dite_eq_right (NeZero.ne _)

theorem N_pos (m : ℕ) [NeZero m] : 0 < N m := by
  obtain ⟨A,hA⟩ := optimum_spec m
  rw [N_eq]
  exact card_pos.mpr ⟨A,mem_optimal.mpr hA⟩

theorem log_bound (k m : ℕ) [NeZero m] (hk : 1 ≤ k) :
    (3*(k:ℝ)-1)*log m ≤ log (loss k)+2*k*log (N m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hn : (0:ℝ) < N m := by exact_mod_cast N_pos m
  have hl : (0:ℝ) < loss k := by
    have h : 0 < loss k := by unfold loss; positivity
    exact_mod_cast h
  have he : (m:ℝ)^(3*k-1) ≤ (loss k:ℝ)*(N m:ℝ)^(2*k) := by
    rw [N_eq]
    exact_mod_cast power_bound k m hk
  have hh := log_le_log (by positivity) he
  rw [log_mul hl.ne' (by positivity),log_pow,log_pow,Nat.cast_sub (by omega : 1 ≤ 3*k)] at hh
  push_cast at hh
  exact hh

/-- Equivalently, the lower limit of log N(m)/log m is at least 3/2. -/
theorem eventual_log {α : ℝ} (hα : α < 3/2) :
    ∀ᶠ m : ℕ in atTop, α < log (N m) / log (m:ℝ) := by
  have ha : 0 < 3-2*α := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(3-2*α))
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hk₀ : 1 ≤ k := by exact_mod_cast (show 0 < (k:ℝ) from hk')
  have hgap : 0 < (3*(k:ℝ)-1)-2*k*α := by
    have := (div_lt_iff₀ ha).mp hk
    linarith
  have hlog : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),hlog.eventually
    (eventually_gt_atTop (log (loss k) / ((3*(k:ℝ)-1)-2*k*α)))] with m hm hb
  let _ : NeZero m := ⟨by omega⟩
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  have hh := (div_lt_iff₀ hgap).mp hb
  have hu := log_bound k m hk₀
  apply (lt_div_iff₀ (log_pos hp)).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(k:ℝ) by positivity)
  nlinarith only [hh,hu]

/-- Every power strictly below three halves is eventually beaten for all moduli. -/
theorem main {α : ℝ} (hα : α < 3/2) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^α < N m := by
  filter_upwards [eventual_log hα,eventually_gt_atTop (1:ℕ)] with m h hm
  let _ : NeZero m := ⟨by omega⟩
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hp : (0:ℝ) < N m := by exact_mod_cast N_pos m
  have hl := zero_lt_one.trans hm'
  rw [← log_lt_log_iff (Real.rpow_pos_of_pos hl _) hp,Real.log_rpow hl]
  exact (lt_div_iff₀ (log_pos hm')).mp h

end
end RuzsaOrbit

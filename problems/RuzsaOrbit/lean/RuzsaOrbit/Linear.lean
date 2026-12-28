import RuzsaOrbit.Displacements
import RuzsaOrbit.Growth
import Mathlib.Analysis.Real.Sqrt

/-! The linear stabilizer theorem and the loss-free bound in terms of
Euler's totient. The constants below depend only on the representation cap. -/

noncomputable section
namespace RuzsaOrbit
open Finset Spread
open scoped Classical

variable {m B l r C : ℕ} [NeZero m] {A : Finset (Z m)} {U : Mask}

/-- One test triple suffices for all the subsets of a team. -/
theorem Good.team_bound (h : Good A C) (ht : Team A B l r U) : 2^r ≤ C^3 := by
  obtain ⟨L,hL,hd,hs⟩ := ht
  obtain ⟨a,ha⟩ := h.nonempty
  obtain ⟨x,hx,hy⟩ := h.cover (a+a+1)
  let y := a+a+1-x
  have he : x+y = a+a+1 := add_sub_cancel _ _
  let options := fun z => reps A (common L z)
  let f := fun T : Finset (UnitMask m) => (offset T x,offset T y,offset T a)
  have hr := fun i (hi : i ∈ L) => (hs i hi).1
  have hin : Set.InjOn f ↑L.powerset := by
    intro T ht V hv hvv
    obtain ⟨h₁,h₂'⟩ := Prod.mk.inj hvv
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂'
    have heq : slope_sum T = slope_sum V := by
      have hh := three_tests T he
      rw [h₁,h₂,h₃,three_tests V he] at hh
      exact (add_left_cancel hh).symm
    exact Subset.antisymm (slope_subset hd hr (mem_powerset.mp ht) (mem_powerset.mp hv) heq)
      (slope_subset hd hr (mem_powerset.mp hv) (mem_powerset.mp ht) heq.symm)
  calc
    2^r = L.powerset.card := by rw [card_powerset,hL]
    _ ≤ (options x ×ˢ options y ×ˢ options a).card := by
      apply card_le_card_of_injOn f _ hin
      intro T ht
      have ht' := mem_powerset.mp ht
      exact mem_product.mpr ⟨offset_rep hd hr ht' hx,mem_product.mpr
        ⟨offset_rep hd hr ht' hy,offset_rep hd hr ht' ha⟩⟩
    _ ≤ _ := by
      rw [card_product,card_product,show C^3 = C*(C*C) by ring]
      exact Nat.mul_le_mul (h.bound _) (Nat.mul_le_mul (h.bound _) (h.bound _))

def teamSize (C : ℕ) := Nat.log 2 (C^3)+1
def request (C : ℕ) := (2*teamSize C+1)*teamSize C
def cutoff (C : ℕ) := max 4 (cap C (request C) 0)
def linearConstant (C : ℕ) := threshold (cutoff C) C

/-- The stabilizer bound is linear in the size of the basis, with no
dependence on the number of prime factors of the modulus. -/
theorem Good.linear_stabilizer (h : Good A C) :
    (stab A).card ≤ A.card * linearConstant C := by
  by_contra! hbig
  have hk : 0 < request C := by unfold request teamSize; positivity
  obtain ⟨f,S,hS,hf,ha⟩ := h.many_fixes hk (le_max_left 4 _) (le_max_right _ _) hbig
  choose! e g hg using fun i (hi : i ∈ S) => (hf i hi).localize
  obtain ⟨l,V,ht⟩ := team_exists hg ha (show (2*teamSize C+1)*teamSize C ≤ S.card from hS.ge)
  have hu : C^3 < 2^teamSize C := Nat.lt_pow_succ_log_self (by decide) _
  exact hu.not_ge (h.team_bound ht)

/-- The same constant works for all moduli. -/
theorem linear_uniform (C : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (m : ℕ) [NeZero m] (A : Finset (Z m)), Good A C →
      (stab A).card ≤ A.card*K := by
  exact ⟨linearConstant C + 1,Nat.succ_pos _,fun _ _ _ h => h.linear_stabilizer.trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

/-- Removing the entire prime-support loss in the squared orbit count. -/
theorem uniform_totient_sq :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, ∀ [NeZero m],
      m*m.totient^2 ≤ D * count m ^ 2 := by
  obtain ⟨K,hK,h⟩ := linear_uniform 4608
  refine ⟨4608*K^2,by positivity,?_⟩
  intro m _
  obtain ⟨A,hA⟩ := optimum_spec m
  have hg : Good A 4608 := ⟨hA.cover,fun s => (hA.bound s).trans (Carry.uniform m)⟩
  have ho := (orbit_bound hA).trans (Nat.mul_le_mul_left (count m) (h m A hg))
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos m)
  calc
    _ = (m*m.totient)^2 := by ring
    _ ≤ (count m * (A.card*K))^2 := Nat.pow_le_pow_left ho 2
    _ = count m ^ 2 * K^2 * A.card^2 := by ring
    _ ≤ count m ^ 2 * K^2 * (m*4608) := Nat.mul_le_mul_left _ hg.upper
    _ = _ := by ring

/-- One absolute positive constant works for every m, including m=1. -/
theorem uniform_totient :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ [NeZero m],
      c * Real.sqrt m * (m.totient : ℝ) ≤ (count m : ℝ) := by
  obtain ⟨D,hD,h⟩ := uniform_totient_sq
  have hd : 0 < Real.sqrt D := by positivity
  refine ⟨(Real.sqrt D)⁻¹,by positivity,?_⟩
  intro m _
  have hl : (m:ℝ) * (m.totient:ℝ)^2 ≤ (D:ℝ)*(count m:ℝ)^2 := by exact_mod_cast h m
  rw [mul_assoc,inv_mul_le_iff₀ hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m),Real.sq_sqrt (Nat.cast_nonneg D)]
  exact hl

end RuzsaOrbit

import RuzsaOrbit.Affine
import Mathlib.NumberTheory.Multiplicity

/-! If a multiplier is one modulo every prime divisor, and one modulo
four whenever four divides the modulus, its powers contain its reflection
about one. The 2-adic condition is necessary. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section

variable {m d : ℕ}

def proj (h : d ∣ m) := ZMod.castHom h (Z d)

theorem pow_div {x r : ℕ}
    (hp : ∀ p ∈ m.primeFactors, p ∣ x) (h₄ : 4 ∣ m → 4 ∣ x) (hm : m ≠ 0)
    (he : m ∣ (x+1)^r - 1) : m ∣ x*r := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hq hd
  by_cases hz : e = 0
  · simp [hz]
  have hpm : p ∣ m := (dvd_pow_self _ hz).trans hd
  have hpx := hp p (Nat.mem_primeFactors.mpr ⟨hq,hpm,hm⟩)
  have hne : ¬p ∣ x+1 := by
    intro h
    have := Nat.dvd_sub h hpx
    simp [hq.not_dvd_one] at this
  have he' := hd.trans he
  have hpos : 1 ≤ (x+1)^r := Nat.one_le_pow _ _ (by omega)
  by_cases h₂ : p = 2
  · subst p
    by_cases he₁ : e = 1
    · rw [he₁,pow_one]
      exact dvd_mul_of_dvd_left hpx _
    have hfour : 4 ∣ x := h₄ ((show 2^2 ∣ 2^e from pow_dvd_pow _ (by omega)).trans hd)
    rw [← Int.natCast_dvd_natCast,Int.natCast_sub hpos] at he'
    rw [← Int.natCast_dvd_natCast]
    push_cast at he' ⊢
    have hx : (4:ℤ) ∣ (x:ℤ)+1-1 := by simpa using (show (4:ℤ) ∣ x by exact_mod_cast hfour)
    have hx' : ¬(2:ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast hne
    have hw := Int.two_pow_sub_pow' r hx hx'
    simp only [one_pow,add_sub_cancel_right] at hw
    rwa [pow_dvd_iff_le_emultiplicity,emultiplicity_mul Int.prime_two,← hw,
      ← pow_dvd_iff_le_emultiplicity]
  · have hw := Nat.emultiplicity_pow_sub_pow hq (hq.odd_of_ne_two h₂)
      (x := x+1) (y := 1) (by simpa using hpx) hne r
    simp only [one_pow,Nat.add_sub_cancel] at hw
    rwa [pow_dvd_iff_le_emultiplicity,emultiplicity_mul hq.prime,← hw,
      ← pow_dvd_iff_le_emultiplicity]

variable [NeZero m]

theorem proj_val (h : d ∣ m) (z : Z m) : proj h z = (z.val : Z d) := by
  calc
    _ = proj h (z.val : Z m) := by rw [ZMod.natCast_zmod_val]
    _ = _ := map_natCast _ _

theorem proj_one (h : d ∣ m) {z : Z m} :
    proj h z = 1 ↔ d ∣ (z-1).val := by
  rw [← ZMod.natCast_eq_zero_iff,← proj_val h,map_sub,map_one,sub_eq_zero]

def Principal (z : Z m) : Prop :=
  (∀ p, ∀ h : p ∣ m, p.Prime → proj h z = 1) ∧ ∀ h : 4 ∣ m, proj h z = 1

theorem principal_order (u : (Z m)ˣ) (hu : Principal u.val) :
    (orderOf u : Z m) * (u.val - 1) = 0 := by
  let x := (u.val-1).val
  have hx : (x : Z m) = u.val - 1 := ZMod.natCast_zmod_val _
  have hp : ∀ p ∈ m.primeFactors, p ∣ x := by
    intro p h
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact (proj_one hd).mp (hu.1 p hd hq)
  have h₄ : 4 ∣ m → 4 ∣ x := fun h => (proj_one h).mp (hu.2 h)
  have he : m ∣ (x+1)^orderOf u - 1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    rw [hx,sub_add_cancel,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]
    simp
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_div hp h₄ (NeZero.ne _) he)
  rw [Nat.cast_mul,hx,mul_comm] at hh
  exact hh

/-- The powers of u fill the whole additive coset 1+(u-1)ℤ/mℤ. -/
theorem fill_coset (u : (Z m)ˣ) (hu : Principal u.val) (z : Z m) :
    ∃ i : ℕ, u.val^i - 1 = z*(u.val-1) := by
  let r := orderOf u
  let F := fun i : ℕ => u.val^i - 1
  let H := fun i : ℕ => (i : Z m)*(u.val-1)
  have hi : Set.InjOn F ↑(range r) := by
    intro i hi j hj he
    have he' : u^i = u^j :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using sub_left_inj.mp he)
    exact pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj) he'
  have hm (w : Z m) : w*(u.val-1) ∈ (range r).image H := by
    refine mem_image.mpr ⟨w.val%r,mem_range.mpr (Nat.mod_lt _ (orderOf_pos u)),?_⟩
    have he := congrArg (fun k : ℕ => (k : Z m)*(u.val-1)) (Nat.mod_add_div w.val r)
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_comm (r : Z m),mul_assoc,
      show (r : Z m)*(u.val-1) = 0 from principal_order u hu,mul_zero,add_zero,
      ZMod.natCast_zmod_val] at he
    exact he
  have sub : (range r).image F ⊆ (range r).image H := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    unfold F
    rw [← geom_sum_mul]
    exact hm _
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_image_of_injOn hi]; exact card_image_le)
  obtain ⟨i,_,hi'⟩ := mem_image.mp (eq.symm ▸ hm z : z*(u.val-1) ∈ (range r).image F)
  exact ⟨i,hi'⟩

theorem reflection (u : (Z m)ˣ) (hu : Principal u.val) :
    ∃ i : ℕ, u.val^i = 2-u.val := by
  obtain ⟨i,hi⟩ := fill_coset u hu (-1)
  exact ⟨i,by linear_combination hi⟩

/-- Every image under a principal symmetry fixing a belongs to a set of
at most C possibilities, since it has a reflected partner of the same sum. -/
theorem reflected_mem {A : Finset (Z m)} {g : Aff m} {a x : Z m}
    (hg : g ∈ stab A) (ha : act g a = a) (hp : Principal (slope g)) (hx : x ∈ A) :
    act g x ∈ reps A (x+x) := by
  have hi (n : ℕ) : a + slope g ^ n * (x-a) ∈ A := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have := (stab_act hg).mpr ih
      rw [at_fixed ha,add_sub_cancel_left,← mul_assoc,← pow_succ'] at this
      exact this
  obtain ⟨n,hn⟩ := reflection g.1 hp
  have hm := hi n
  change slope g ^ n = 2-slope g at hn
  rw [hn] at hm
  refine mem_filter.mpr ⟨(stab_act hg).mpr hx,?_⟩
  rw [at_fixed ha,show x+x-(a+slope g*(x-a)) = a+(2-slope g)*(x-a) by ring]
  exact hm

end
end RuzsaOrbit

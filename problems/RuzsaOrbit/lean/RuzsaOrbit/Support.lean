import RuzsaOrbit.Reflection

/-! Group the points of A by primes at which their point stabilizers have
nontrivial slopes. A commutator confines each group to one residue class
after multiplication by the period count. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section

def omegaCount (m : ℕ) := m.primeFactors.card
def weight (S : Finset ℕ) := ∏ p ∈ S, p

theorem weight_dvd {m : ℕ} {S : Finset ℕ} (h : S ⊆ m.primeFactors) :
    weight S ∣ m :=
  (prod_dvd_prod_of_subset _ _ (fun x => x) h).trans (Nat.prod_primeFactors_dvd m)

variable {m C : ℕ} [NeZero m] {A B : Finset (Z m)} {S : Finset ℕ}

def active (A : Finset (Z m)) (a : Z m) (p : ℕ) : Prop :=
  ∃ hd : p ∣ m, ∃ g ∈ stab A, act g a = a ∧ proj hd (slope g) ≠ 1

def support (A : Finset (Z m)) (a : Z m) :=
  m.primeFactors.filter (active A a)

theorem support_sub (A : Finset (Z m)) (a : Z m) :
    support A a ⊆ m.primeFactors := filter_subset _ _

theorem shared_prime {p : ℕ} {a b : Z m} (hp : p.Prime) (hd : p ∣ m)
    (ha : active A a p) (hb : active A b p) :
    proj hd (((periods A).card : Z m)*(a-b)) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,g,hg,hga,h₁⟩ := ha
  obtain ⟨_,f,hf,hfb,h₂⟩ := hb
  have he := period_killed (commutator hg hf hga hfb)
  have hw : (slope g-1)*(slope f-1)*(((periods A).card : Z m)*(a-b)) = 0 := by
    linear_combination he
  have hx := congrArg (proj hd) hw
  rw [map_mul,map_mul,map_sub,map_sub,map_one,map_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))

theorem same_class {a b : Z m} (ha : S ⊆ support A a) (hb : S ⊆ support A b)
    (hd : weight S ∣ m) :
    proj hd (((periods A).card : Z m)*a) = proj hd (((periods A).card : Z m)*b) := by
  let z := ((periods A).card : Z m)*(a-b)
  have hz : weight S ∣ z.val := by
    by_cases he : z.val = 0
    · rw [he]; exact dvd_zero _
    apply weight_dvd
    intro p h
    have h₁ := mem_filter.mp (ha h)
    have h₂ := mem_filter.mp (hb h)
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp h₁.1
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,he⟩
    rw [← ZMod.natCast_eq_zero_iff,← proj_val hp']
    exact shared_prime hp hp' h₁.2 h₂.2
  rw [← sub_eq_zero,← map_sub,← mul_sub]
  change proj hd z = 0
  rw [proj_val,ZMod.natCast_eq_zero_iff]
  exact hz

theorem class_sum_card (hs : S ⊆ m.primeFactors) (hb : ∀ x ∈ B, S ⊆ support A x) :
    (sums B).card * weight S ≤ (periods A).card*m := by
  let t := (periods A).card
  let d := weight S
  have hd : d ∣ m := weight_dvd hs
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  have ht : 0 < t := period_pos _
  have hm : d ∣ t*m := dvd_mul_of_dvd_right hd _
  let f := fun z : Z m => (t*z.val)/d
  have hrem (x y : Z m) (hx : x ∈ sums B) (hy : y ∈ sums B) :
      t*x.val % d = t*y.val % d := by
    rw [← ZMod.natCast_eq_natCast_iff',Nat.cast_mul,Nat.cast_mul,
      ← proj_val hd,← proj_val hd,← map_natCast (proj hd) t,← map_mul,← map_mul]
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,e⟩,hce,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb'⟩ := mem_product.mp hab
    obtain ⟨hc,he⟩ := mem_product.mp hce
    simp only [mul_add,map_add]
    exact congrArg₂ (· + ·) (same_class (hb _ ha) (hb _ hc) hd)
      (same_class (hb _ hb') (hb _ he) hd)
  have hle : (sums B).card ≤ (range (t*m/d)).card := by
    apply card_le_card_of_injOn f
    · intro x _
      rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hpos,Nat.div_mul_cancel hm]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) ht
    · intro x hx y hy he
      have hh : t*x.val = t*y.val := by
        change t*x.val/d = t*y.val/d at he
        calc
          _ = t*x.val%d + d*(t*x.val/d) := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [he,hrem x y hx hy,Nat.mod_add_div]
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left ht hh)
  rw [card_range] at hle
  exact (Nat.mul_le_mul_right d hle).trans_eq (Nat.div_mul_cancel hm)

/-- There is a point whose active primes have small product. This is
the step that makes the estimate uniform in the exponents dividing m. -/
theorem Good.light (h : Good A C) :
    ∃ a ∈ A, weight (support A a) ≤ C^2 * 4^omegaCount m := by
  obtain ⟨S,hs,hsize,hne⟩ := large_fibre (T := m.primeFactors.powerset) (support A)
    (fun x _ => mem_powerset.mpr (support_sub A x)) h.nonempty
  let B := A.filter (fun x => support A x = S)
  obtain ⟨a,ha⟩ := hne
  obtain ⟨ha',he⟩ := mem_filter.mp ha
  refine ⟨a,ha',?_⟩
  rw [he]
  have hb : B ⊆ A := filter_subset _ _
  have hc : ∀ x ∈ B, support A x = S := fun _ hx => (mem_filter.mp hx).2
  have hu := class_sum_card (B := B) (mem_powerset.mp hs) (fun x hx => (hc x hx).symm.subset)
  have ht := h.period_bound
  rw [card_powerset] at hsize
  change A.card ≤ 2^omegaCount m * B.card at hsize
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos m)
  calc
    m * weight S ≤ A.card^2 * weight S := Nat.mul_le_mul_right _ h.lower
    _ ≤ (2^omegaCount m * B.card)^2 * weight S :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize 2)
    _ = 4^omegaCount m * (B.card^2 * weight S) := by
      rw [mul_pow,← pow_mul,mul_comm (omegaCount m),pow_mul]
      ring
    _ ≤ 4^omegaCount m * (((sums B).card*C)*weight S) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h.partial hb))
    _ = 4^omegaCount m*C*((sums B).card * weight S) := by ring
    _ ≤ 4^omegaCount m*C*(C*m) :=
      Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_right m ht))
    _ = _ := by ring

end
end RuzsaOrbit

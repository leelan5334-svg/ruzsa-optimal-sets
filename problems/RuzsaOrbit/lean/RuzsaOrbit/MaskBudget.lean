import RuzsaOrbit.Mask

/-! Integer budgets for the shrinking argument. If the product of the
elements of D is at most M², there are few enough elements to charge
all its subsets. Distinctness of the integer labels is essential. -/

noncomputable section
namespace RuzsaOrbit.Spread
open Finset

def budget (X : ℕ) : ℕ := 2^(8*X^9)

variable {X T C n b k : ℕ} {D : Mask}

theorem size_budget (hx : 0 < X) (hd : ∀ p ∈ D, 1 ≤ p)
    (hw : weight D ≤ budget X ^ 2) :
    X^(2*(D.card+1)) ≤ budget X := by
  by_cases hs : D.card + 1 ≤ 4*X^8
  · calc
      _ ≤ (2^X)^(2*(D.card+1)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(X*(2*(D.card+1))) := (pow_mul _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        calc
          _ ≤ X * (2*(4*X^8)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
          _ = 8*X^9 := by ring
  let E := D.filter fun p => ¬p < X^8
  have hsmall : (D.filter (fun p => p < X^8)).card ≤ X^8 := by
    exact (card_le_card (t := range (X^8)) (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq
      (card_range _)
  have hc : (D.filter (fun p => p < X^8)).card + E.card = D.card :=
    card_filter_add_card_filter_not _
  have hx8 : 0 < X^8 := by positivity
  have hl : 4*(D.card+1) ≤ 8*E.card := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = X^(4*(D.card+1)) := by rw [← pow_mul]; ring_nf
    _ ≤ X^(8*E.card) := Nat.pow_le_pow_right hx hl
    _ = ∏ _p ∈ E, X^8 := by rw [prod_const,pow_mul]
    _ ≤ ∏ p ∈ E, p := prod_le_prod fun p hp => le_of_not_gt (mem_filter.mp hp).2
    _ ≤ weight D := prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun p hp _ => hd p hp)
    _ ≤ _ := hw

/-- Includes one factor T for the allowed expected loss and T^|D| for
deleting selected positions from a Bernoulli mask. -/
theorem charge_budget (ht : 0 < T) (h₁ : 2*T ≤ X) (h₂ : T*C ≤ X)
    (hd : ∀ p ∈ D, 1 ≤ p) (hw : weight D ≤ budget X ^ 2)
    (hb : b^2 * budget X ≤ (C*n)^2) :
    (2^D.card * T^D.card) * T * b ≤ n := by
  have hx : 0 < X := by omega
  by_cases hc : C = 0
  · rw [hc,zero_mul,zero_pow (by decide : 2 ≠ 0)] at hb
    have hm : 0 < budget X := by unfold budget; positivity
    have hz : b = 0 := by
      by_contra hne
      have : 0 < b^2 * budget X := by positivity
      omega
    simp [hz]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hc)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = b^2 * ((2*T)^D.card * (T*C))^2 := by rw [mul_pow 2 T]; ring
    _ ≤ b^2 * (X^D.card * X)^2 := by gcongr
    _ = b^2 * X^(2*(D.card+1)) := by rw [← pow_succ,← pow_mul,Nat.mul_comm (D.card+1)]
    _ ≤ b^2 * budget X := Nat.mul_le_mul_left _ (size_budget hx hd hw)
    _ ≤ _ := hb

def denom (k j : ℕ) : ℕ := k*(j+100)*(j+101)
def scale (C k j : ℕ) : ℕ := (2*C+4)*k*(j+100)^2
def cap (C k j : ℕ) : ℕ := budget (scale C k j)

lemma denom_pos (hk : 0 < k) (j : ℕ) : 0 < denom k j := by unfold denom; positivity

lemma scale_bounds (C k j : ℕ) :
    2*denom k j ≤ scale C k j ∧ denom k j*C ≤ scale C k j := by
  have hj : j+101 ≤ 2*(j+100) := by omega
  have h : denom k j ≤ 2*k*(j+100)^2 := by
    unfold denom
    exact (Nat.mul_le_mul_left _ hj).trans_eq (by ring)
  constructor
  · exact (Nat.mul_le_mul_left 2 h).trans ((show 2*(2*k*(j+100)^2) =
      4*k*(j+100)^2 by ring).le.trans (by unfold scale; gcongr; omega))
  exact (Nat.mul_le_mul_right C h).trans ((show 2*k*(j+100)^2*C =
      (2*C)*k*(j+100)^2 by ring).le.trans (by unfold scale; gcongr; omega))

lemma cap_step (C k j : ℕ) : cap C k (j+1) ≤ cap C k j ^ 2 := by
  have h : 100*(j+1+100) ≤ 101*(j+100) := by omega
  have hr : (j+1+100)^18 ≤ 2*(j+100)^18 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 100^18)
    calc
      _ = (100*(j+1+100))^18 := (mul_pow _ _ _).symm
      _ ≤ (101*(j+100))^18 := Nat.pow_le_pow_left h _
      _ = 101^18 * (j+100)^18 := mul_pow _ _ _
      _ ≤ (100^18*2) * (j+100)^18 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  unfold cap budget scale
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_pow _ ((j+1+100)^2),← pow_mul,mul_pow _ ((j+100)^2),← pow_mul]
  exact (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hr)).trans_eq (by ring)

lemma cap_large (hk : 0 < k) (C j : ℕ) : j < cap C k j := by
  have h : j ≤ scale C k j := by
    unfold scale
    exact (Nat.le_add_right _ 100).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  apply lt_of_le_of_lt _ Nat.lt_two_pow_self
  exact h.trans ((Nat.le_self_pow (by decide : 9 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)))

end RuzsaOrbit.Spread

import RuzsaOrbit.Support

/-! Finite Bernoulli sums. Every expectation used below is a finite sum
over subsets, including the coupling of two independent masks. -/

noncomputable section
namespace RuzsaOrbit.Spread
open Finset

abbrev Mask := Finset ℕ

def prob (U : Mask) (p : ℝ) (W : Mask) : ℝ :=
  p^W.card * (1-p)^(U.card-W.card)

def mean (U : Mask) (p : ℝ) (f : Mask → ℝ) : ℝ :=
  ∑ W ∈ U.powerset, prob U p W * f W

variable {U V W : Mask} {p q : ℝ} {a : ℕ}

lemma prob_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (U W : Mask) : 0 ≤ prob U p W := by
  have : 0 ≤ 1-p := sub_nonneg.mpr hp'
  unfold prob
  positivity

lemma mean_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Mask → ℝ}
    (h : ∀ W ⊆ U, f W ≤ g W) : mean U p f ≤ mean U p g :=
  sum_le_sum fun W hw => mul_le_mul_of_nonneg_left
    (h W (mem_powerset.mp hw)) (prob_nonneg hp hp' U W)

lemma mean_insert (ha : a ∉ U) (p : ℝ) (f : Mask → ℝ) :
    mean (insert a U) p f =
      (1-p)*mean U p f + p*mean U p (fun W => f (insert a W)) := by
  unfold mean
  rw [sum_powerset_insert ha,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun W hw => ?_
    have hc := card_le_card (mem_powerset.mp hw)
    rw [prob,prob,card_insert_of_notMem ha,show U.card+1-W.card=U.card-W.card+1 by omega,
      pow_succ]
    ring
  · refine sum_congr rfl fun W hw => ?_
    have hn : a ∉ W := fun h => ha (mem_powerset.mp hw h)
    rw [prob,prob,card_insert_of_notMem ha,card_insert_of_notMem hn,
      Nat.add_sub_add_right,pow_succ]
    ring

@[simp] lemma mean_empty (p : ℝ) (f : Mask → ℝ) : mean ∅ p f = f ∅ := by
  simp [mean,prob]

@[simp] lemma mean_const (U : Mask) (p b : ℝ) : mean U p (fun _ => b) = b := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih => rw [mean_insert ha,ih]; ring

lemma mean_add (U : Mask) (p : ℝ) (f g : Mask → ℝ) :
    mean U p (fun W => f W + g W) = mean U p f + mean U p g := by
  simp only [mean,mul_add,sum_add_distrib]

lemma mean_sub (U : Mask) (p : ℝ) (f g : Mask → ℝ) :
    mean U p (fun W => f W - g W) = mean U p f - mean U p g := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma mean_mul (U : Mask) (p b : ℝ) (f : Mask → ℝ) :
    mean U p (fun W => b * f W) = b * mean U p f := by
  unfold mean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma mean_rate (U : Mask) (hp : 0 ≤ p) (hq : q ≤ 1) (hle : p ≤ q)
    {f : Mask → ℝ} (hf : ∀ S T : Mask, S ⊆ T → f S ≤ f T) :
    mean U p f ≤ mean U q f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    let g := fun W : Mask => f (insert a W)
    have hg (S T : Mask) (h : S ⊆ T) : g S ≤ g T := hf _ _ (insert_subset_insert a h)
    have hm : mean U q f ≤ mean U q g := mean_mono (hp.trans hle) hq
      (fun W _ => hf W _ (subset_insert _ _))
    rw [mean_insert ha,mean_insert ha]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr (hle.trans hq)))
      (mul_le_mul_of_nonneg_left (ih hg) hp))
    change (1-p)*mean U q f + p*mean U q g ≤ (1-q)*mean U q f + q*mean U q g
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hm)]

/-- The union of two independent masks again has independent coordinates. -/
theorem mean_union (U : Mask) (p q : ℝ) (f : Mask → ℝ) :
    mean U p (fun W => mean U q (fun V => f (W ∪ V))) =
      mean U (p+q-p*q) f := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    let g := fun S : Mask => f (insert a S)
    rw [mean_insert ha,mean_insert ha (p+q-p*q)]
    simp only [mean_insert ha q,union_insert,insert_union,insert_idem,mean_add,mean_mul]
    rw [ih f,ih g]
    unfold g
    ring

/-- Deleting r selected coordinates increases their joint mass by at most
the r-th power of the inverse inclusion probability. -/
lemma prob_remove {R : Mask} (hV : V ⊆ U) (hr : R ⊆ V) (hp : 0 < p) (hp' : p ≤ 1) :
    prob U p (V \ R) ≤ p⁻¹ ^ R.card * prob U p V := by
  have hv := card_le_card hV
  have hl := card_le_card hr
  have hn : 0 ≤ 1-p := sub_nonneg.mpr hp'
  rw [prob,prob,card_sdiff_of_subset hr,inv_pow,← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  calc
    _ = p ^ V.card * (1-p)^(U.card-V.card+R.card) := by
      rw [show U.card-(V.card-R.card)=U.card-V.card+R.card by omega,
        mul_right_comm,← pow_add,Nat.sub_add_cancel hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hn (by linarith) (Nat.le_add_right _ _)) (by positivity)

end RuzsaOrbit.Spread

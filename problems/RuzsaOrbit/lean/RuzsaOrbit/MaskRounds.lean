import RuzsaOrbit.FragmentCost

/-! Shrink in finitely many rounds. The inclusion rates telescope, so
the total error stays below 1/k independently of the number of rounds. -/

noncomputable section
namespace RuzsaOrbit.Spread
open Finset
open scoped Classical

variable {α : Type*} {S : Finset α} {F : α → Mask} {U : Mask} {C n k j : ℕ}

def rate (k j : ℕ) : ℝ := (1/100 - 1/((j:ℝ)+100)) / (k:ℝ)

lemma rate_zero (k : ℕ) : rate k 0 = 0 := by simp [rate]

lemma rate_nonneg (k j : ℕ) : 0 ≤ rate k j := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (by simp))

lemma rate_lt (hk : 0 < k) (j : ℕ) : rate k j < (k:ℝ)⁻¹ := by
  rw [rate,← one_div]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr
    (by linarith [show 0 < 1 / ((j:ℝ)+100) by positivity])

lemma rate_le_one (hk : 0 < k) (j : ℕ) : rate k j ≤ 1 :=
  (rate_lt hk j).le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hk))

lemma rate_step (hk : 0 < k) (j : ℕ) :
    rate k (j+1) = rate k j + (denom k j : ℝ)⁻¹ := by
  unfold rate denom
  push_cast
  rw [show (j:ℝ)+1+100=j+101 by ring]
  field_simp
  ring

lemma weight_ge {S : Mask} (hp : ∀ p ∈ S, 1 ≤ p) {p : ℕ} (h : p ∈ S) : p ≤ weight S := by
  have hs : ({p} : Mask) ⊆ S := singleton_subset_iff.mpr h
  have hw := prod_le_prod_of_subset_of_one_le (f := id) hs (fun i hi _ => hp i hi)
  simpa only [weight,prod_singleton,id_eq] using hw

lemma round_inequality {p δ : ℝ} {M : ℕ} {R : Mask → α → Mask} {D : Mask → Mask}
    (cut : Cut S F R D) (hp : 0 ≤ p) (hd : 0 ≤ δ) (h1 : p + δ ≤ 1)
    (hloss : mean U δ (fun W => ((lost S R M W).card : ℝ)) ≤ δ*n)
    (h : ∀ W ⊆ U, ((kept S R M W).card : ℝ) ≤
      n * (mean U p (hit (kept S R M W) (R W)) + p)) :
    (S.card : ℝ) ≤ n * (mean U (p+δ) (hit S F) + (p+δ)) := by
  have step (W : Mask) (hw : W ⊆ U) :
      (S.card : ℝ) ≤ n * (mean U p (fun V => hit S F (W ∪ V)) + p) +
        (lost S R M W).card := by
    have he : (kept S R M W).card + (lost S R M W).card = S.card := by
      simpa only [kept,lost,not_le] using
        (card_filter_add_card_filter_not (s := S) (fun i => weight (R W i) ≤ M))
    rw [← he,Nat.cast_add]
    apply add_le_add_left
    apply (h W hw).trans
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mean_mono hp (by linarith) (fun V _ => cut.next_hit M W V)) _) (Nat.cast_nonneg _)
  have hav := mean_mono hd (show δ ≤ 1 by linarith) step
  rw [mean_const,mean_add,mean_mul,mean_add,mean_const,mean_union] at hav
  have hq : 0 ≤ δ + p - δ*p := by
    nlinarith only [hd,hp,h1,mul_nonneg hd (show 0 ≤ 1-p by linarith)]
  have hq' : δ+p-δ*p ≤ p+δ := by nlinarith
  have hm := mean_rate U hq h1 hq' (f := hit S F) (fun _ _ => hit_mono S F)
  linarith only [hav,hloss,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

/-- The indices continue to have their original unit masses; hence losing
all surviving indices costs exactly the currently surviving mass. -/
theorem rounds (hk : 0 < k) (hu : ∀ p ∈ U, cap C k 0 < p)
    (hs : SpreadAt S F C n) (hn : S.card ≤ n) (hF : ∀ i ∈ S, F i ⊆ U)
    (hw : ∀ i ∈ S, weight (F i) ≤ cap C k j) :
    (S.card:ℝ) ≤ n * (mean U (rate k j) (hit S F) + rate k j) := by
  have hpos (p) (hp : p ∈ U) : 1 ≤ p := (Nat.zero_le _).trans_lt (hu p hp)
  induction j generalizing S F with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi⟩ := h
      have he : F i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact (hu p (hF _ hi hp)).not_ge
          ((weight_ge (fun q hq => hpos q (hF _ hi hq)) hp).trans (hw i hi))
      have hh : hit S F = fun _ => 1 := by
        funext W
        have hit' : ∃ i ∈ S, F i ⊆ W := ⟨i,hi,he ▸ empty_subset W⟩
        simp [hit,hit']
      rw [hh,mean_const,rate_zero,add_zero,mul_one]
      exact_mod_cast hn
    rw [not_nonempty_iff_eq_empty.mp h]
    have hh : hit (∅ : Finset α) F = fun _ => 0 := by funext; simp [hit]
    rw [hh,mean_const,rate_zero]
    simp
  | succ j ih =>
    obtain ⟨R,D,cut⟩ := cut_exists S F
    have hl := cut.expected_loss hs hpos hF (fun i hi => (hw i hi).trans (cap_step C k j))
      (denom_pos hk j) (scale_bounds C k j).1 (scale_bounds C k j).2
    rw [rate_step hk]
    have ht := denom_pos hk j
    apply round_inequality cut (rate_nonneg _ _) (by positivity)
      (by rw [← rate_step hk]; exact rate_le_one hk _) hl
    intro W _
    apply ih (cut.next_spread hs _ _) ((card_le_card (filter_subset _ _)).trans hn)
    · intro i hi
      have hi' := (mem_filter.mp hi).1
      exact (cut.sub W i hi').trans (hF i hi')
    exact fun i hi => (mem_filter.mp hi).2

/-- A weighted spread lemma with a concrete threshold, arbitrary set sizes,
and repeated members of the indexed family. -/
theorem disjoint_members (hk : 0 < k) (hu : ∀ p ∈ U, cap C k 0 < p)
    (hne : S.Nonempty) (hF : ∀ i ∈ S, F i ⊆ U)
    (hn : ∀ i ∈ S, (F i).Nonempty) (hs : SpreadAt S F C S.card) :
    ∃ T ⊆ S, T.card = k ∧ Apart T F := by
  let j := weight U
  have hw (i) (hi : i ∈ S) : weight (F i) ≤ cap C k j := by
    apply le_trans _ (cap_large hk C j).le
    exact prod_le_prod_of_subset_of_one_le (hF i hi) (fun p hp _ =>
      (Nat.zero_le _).trans_lt (hu p hp))
  have h := rounds hk hu hs le_rfl hF hw
  have hcard : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have h1 : (1:ℝ) ≤ mean U (rate k j) (hit S F) + rate k j :=
    (mul_le_mul_iff_right₀ hcard).mp (by simpa only [mul_one] using h)
  have h2 : (k:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hm := mean_rate U (rate_nonneg k j) h2 (rate_lt hk j).le
    (f := hit S F) (fun _ _ => hit_mono S F)
  apply pack hk U hn
  have hk' : 0 < (k:ℝ) := by positivity
  have ha : (1:ℝ) - (k:ℝ)⁻¹ < mean U (k:ℝ)⁻¹ (hit S F) := by linarith [rate_lt hk j]
  have hb := mul_lt_mul_of_pos_left ha hk'
  rwa [mul_sub,mul_one,mul_inv_cancel₀ hk'.ne'] at hb

end RuzsaOrbit.Spread

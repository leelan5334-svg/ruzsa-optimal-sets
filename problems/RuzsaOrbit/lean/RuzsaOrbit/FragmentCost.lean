import RuzsaOrbit.Fragments

/-! Charge all discarded pairs to codes (V,E). Once the code is known
the mask W is determined and only indices containing E can contribute. -/

noncomputable section
namespace RuzsaOrbit.Spread
open Finset
open scoped Classical

variable {α : Type*} {S : Finset α} {F : α → Mask}
  {R : Mask → α → Mask} {D : Mask → Mask} {U : Mask} {X T C n M : ℕ}

abbrev Tag := Σ _ : Mask, Mask

def rejected (U : Mask) (S : Finset α) (R : Mask → α → Mask) (M : ℕ) :=
  (U.powerset ×ˢ S).filter fun x => M < weight (R x.1 x.2)

def code (R : Mask → α → Mask) (x : Mask × α) : Tag :=
  ⟨x.1 ∪ R x.1 x.2,R x.1 x.2⟩

def tags (U : Mask) (D : Mask → Mask) : Finset Tag :=
  U.powerset.sigma fun V => (D V).powerset

lemma rejected_sum (U : Mask) (S : Finset α) (R : Mask → α → Mask) (M : ℕ) (p : ℝ) :
    mean U p (fun W => ((lost S R M W).card : ℝ)) =
      ∑ x ∈ rejected U S R M, prob U p x.1 := by
  rw [rejected,sum_filter,sum_product,mean]
  refine sum_congr rfl fun W _ => ?_
  rw [← sum_filter]
  change _ = ∑ _i ∈ lost S R M W, prob U p W
  rw [sum_const,nsmul_eq_mul,mul_comm]

lemma Cut.maps (cut : Cut S F R D) (hF : ∀ i ∈ S, F i ⊆ U) :
    ∀ x ∈ rejected U S R M, code R x ∈ tags U D := by
  rintro ⟨W,i⟩ hx
  obtain ⟨hw,hi⟩ := mem_product.mp (mem_filter.mp hx).1
  exact mem_sigma.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hw)
    ((cut.sub W i hi).trans (hF i hi))),mem_powerset.mpr (cut.key W i hi)⟩

def bin (U : Mask) (S : Finset α) (R : Mask → α → Mask) (M : ℕ) (V E : Mask) :=
  (rejected U S R M).filter fun x => code R x = ⟨V,E⟩

lemma Cut.decode (cut : Cut S F R D) {V E : Mask} {x : Mask × α}
    (h : x ∈ bin U S R M V E) :
    x.1 = V \ E ∧ x.2 ∈ S ∧ E ⊆ F x.2 ∧ E ⊆ V ∧ M < weight E := by
  obtain ⟨hx,he⟩ := mem_filter.mp h
  obtain ⟨hx',hw⟩ := mem_filter.mp hx
  have hi := (mem_product.mp hx').2
  have hv : x.1 ∪ R x.1 x.2 = V := congrArg Sigma.fst he
  have he' : R x.1 x.2 = E := congrArg (fun t : Tag => t.2) he
  rw [← hv,← he']
  exact ⟨(cut.reconstruct hi).symm,hi,cut.sub _ _ hi,subset_union_right,hw⟩

lemma Cut.bin_bound (cut : Cut S F R D) (hs : SpreadAt S F C n) (U V E : Mask) (M : ℕ) :
    (bin U S R M V E).card^2 * M ≤ (C*n)^2 := by
  by_cases h : (bin U S R M V E).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hm := (cut.decode hx).2.2.2.2
    have hle : (bin U S R M V E).card ≤ (S.filter fun i => E ⊆ F i).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro y hy
        have a := cut.decode hy
        exact mem_filter.mpr ⟨a.2.1,a.2.2.1⟩
      intro y hy z hz he
      exact Prod.ext ((cut.decode hy).1.trans (cut.decode hz).1.symm) he
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hle 2) hm.le).trans (hs E)
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

lemma Cut.bin_cost (cut : Cut S F R D) (hs : SpreadAt S F C n)
    (hD : ∀ V, ∀ p ∈ D V, 1 ≤ p) (hprod : ∀ V, weight (D V) ≤ budget X ^ 2)
    (ht : 0 < T) (h₁ : 2*T ≤ X) (h₂ : T*C ≤ X)
    {V E : Mask} (hv : V ⊆ U) (he : E ⊆ D V) :
    (∑ x ∈ bin U S R (budget X) V E, prob U (T:ℝ)⁻¹ x.1) ≤
      prob U (T:ℝ)⁻¹ V * ((T:ℝ)⁻¹*n / 2^(D V).card) := by
  let L := bin U S R (budget X) V E
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp : (T:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht'
  have hp0 : 0 < (T:ℝ)⁻¹ := by positivity
  have hv0 := prob_nonneg hp0.le hp U V
  by_cases hn : L.Nonempty
  · obtain ⟨z,hz⟩ := hn
    have hsub := (cut.decode hz).2.2.2.1
    have hb : (2^(D V).card * T^(D V).card) * T * L.card ≤ n :=
      charge_budget ht h₁ h₂ (hD V) (hprod V) (cut.bin_bound hs U V E (budget X))
    have hc : (L.card:ℝ) * (T:ℝ)^E.card ≤ (T:ℝ)⁻¹*n / 2^(D V).card := by
      rw [le_div_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
      norm_cast
      calc
        _ ≤ L.card * T^(D V).card * 2^(D V).card * T := by
          gcongr
        _ = (2^(D V).card * T^(D V).card) * T * L.card := by ring
        _ ≤ n := hb
    have hr := prob_remove hv hsub hp0 hp
    rw [inv_inv] at hr
    calc
      _ = ∑ _x ∈ L, prob U (T:ℝ)⁻¹ (V \ E) :=
        sum_congr rfl fun x hx => by rw [(cut.decode hx).1]
      _ = L.card * prob U (T:ℝ)⁻¹ (V \ E) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ L.card * ((T:ℝ)^E.card * prob U (T:ℝ)⁻¹ V) :=
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      _ = prob U (T:ℝ)⁻¹ V * (L.card * (T:ℝ)^E.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hv0
  change (∑ x ∈ L, prob U (T:ℝ)⁻¹ x.1) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  positivity

/-- Sum first over every residual E in the one chosen representative D(V).
The factor 2^|D(V)| cancels before summing the mass of V. -/
theorem Cut.expected_loss (cut : Cut S F R D) (hs : SpreadAt S F C n)
    (hu : ∀ p ∈ U, 1 ≤ p) (hF : ∀ i ∈ S, F i ⊆ U)
    (hw : ∀ i ∈ S, weight (F i) ≤ budget X ^ 2)
    (ht : 0 < T) (h₁ : 2*T ≤ X) (h₂ : T*C ≤ X) :
    mean U (T:ℝ)⁻¹ (fun W => ((lost S R (budget X) W).card:ℝ)) ≤ (T:ℝ)⁻¹*n := by
  have hD (V : Mask) : ∀ p ∈ D V, 1 ≤ p := by
    rcases cut.witness V with he | ⟨i,hi,he⟩
    · simp [he]
    rw [he]
    exact fun p hp => hu p (hF i hi hp)
  have hprod (V : Mask) : weight (D V) ≤ budget X ^ 2 := by
    rcases cut.witness V with he | ⟨i,hi,he⟩
    · rw [he,weight,prod_empty]
      exact (show 0 < budget X ^ 2 by unfold budget; positivity)
    rw [he]
    exact hw _ hi
  rw [rejected_sum,← sum_fiberwise_of_maps_to (cut.maps hF),tags,sum_sigma]
  apply le_trans _ (mean_const U (T:ℝ)⁻¹ ((T:ℝ)⁻¹*n)).le
  refine sum_le_sum fun V hv => ?_
  calc
    _ ≤ ∑ _E ∈ (D V).powerset, prob U (T:ℝ)⁻¹ V * ((T:ℝ)⁻¹*n / 2^(D V).card) :=
      sum_le_sum fun E he => cut.bin_cost hs hD hprod ht h₁ h₂
        (mem_powerset.mp hv) (mem_powerset.mp he)
    _ = _ := by
      rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp

end RuzsaOrbit.Spread

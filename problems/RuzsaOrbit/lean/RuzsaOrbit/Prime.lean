import RuzsaOrbit.Counting

/-! The prime case has a much sharper constant: we can eliminate every
nonidentity symmetry fixing a suitable point, without a divisor loss. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section

theorem proper (m : ℕ) [NeZero m] (hm : 3 ≤ m) : R m < m := by
  let A := (univ : Finset (Z m)).erase 0
  have hc : A.card+1 = m :=
    (card_erase_add_one (mem_univ _)).trans (by rw [card_univ,ZMod.card])
  have hg : Good A A.card := by
    refine ⟨fun s => ?_,fun s => card_le_card (filter_subset _ _)⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < A.card by omega)
    by_cases h : s = x
    · exact ⟨y,hy,mem_erase.mpr ⟨sub_ne_zero.mpr (h ▸ hxy),mem_univ _⟩⟩
    · exact ⟨x,hx,mem_erase.mpr ⟨sub_ne_zero.mpr h,mem_univ _⟩⟩
  exact (optimum_le hg).trans_lt (by omega)

variable {p C : ℕ} [Fact p.Prime] {A : Finset (Z p)}

theorem Good.stab_prime (h : Good A C) (hc : C < p) :
    (stab A).card ≤ A.card := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hall : ∃ a ∈ A, ∀ g ∈ stab A, act g a = a → slope g = 1 := by
    by_contra! hn
    have hs : 1 < A.card := by
      by_contra! hw
      have hw' := Nat.pow_le_pow_left hw 2
      have := h.lower
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
    obtain ⟨g,hg,hga,hu⟩ := hn a ha
    obtain ⟨f,hf,hfb,hv⟩ := hn b hb
    have he := period_killed (commutator hg hf hga hfb)
    have ht : ((periods A).card : Z p) ≠ 0 := by
      intro hzero
      have hle := Nat.le_of_dvd (period_pos A) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      exact (h.period_bound.trans_lt hc).not_ge hle
    exact mul_ne_zero ht (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)) (sub_ne_zero.mpr hab)) he
  obtain ⟨a,ha,hh⟩ := hall
  apply card_le_card_of_injOn (fun g => act g a)
  · exact fun _ hg => (stab_act hg).mpr ha
  · intro g hg f hf he
    have hs := relative_stab ((mem_stab.mp hg).trans (mem_stab.mp hf).symm)
    have ha' : act (relative g f) a = a :=
      act_inj g ((relative_act g f a).trans he.symm)
    have hi := hh _ hs ha'
    have hid (x : Z p) : act (relative g f) x = x := by
      rw [at_fixed ha',hi,one_mul,add_sub_cancel]
    have hact (x : Z p) : act g x = act f x := by rw [← relative_act g f x,hid]
    have ht : g.2 = f.2 := by simpa [act] using hact 0
    exact Prod.ext (Units.ext (by simpa [act,slope,ht] using hact 1)) ht

theorem prime_bound (hq : p.Prime) (hp : 3 ≤ p) :
    p*(p-1)^2 ≤ R p * count p ^ 2 := by
  obtain ⟨A,h⟩ := optimum_spec p
  have hb := (orbit_bound h).trans (Nat.mul_le_mul_left _ (h.stab_prime (proper p hp)))
  rw [Nat.totient_prime hq] at hb
  apply Nat.le_of_mul_le_mul_left _ hq.pos
  calc
    _ = (p*(p-1))^2 := by ring
    _ ≤ (count p * A.card)^2 := Nat.pow_le_pow_left hb 2
    _ = count p ^ 2 * A.card ^ 2 := mul_pow _ _ _
    _ ≤ count p ^ 2 * (p*R p) := Nat.mul_le_mul_left _ h.upper
    _ = _ := by ring

end
end RuzsaOrbit

import RuzsaOrbit.Reflection

/-! Work coordinatewise at the full prime powers dividing m. Congruence to
one modulo a prime alone rarely implies an identity on that component. -/

noncomputable section
namespace RuzsaOrbit
open Finset

abbrev part (m p : ℕ) := p ^ m.factorization p
def coord (m p : ℕ) := proj (Nat.ordProj_dvd m p)

variable {m p q d : ℕ} [NeZero m]

omit [NeZero m] in
lemma project_twice (hd : d ∣ m) (hp : p ∣ d) (x : Z m) :
    proj hp (proj hd x) = proj (hp.trans hd) x := by
  exact DFunLike.congr_fun (ZMod.castHom_comp hp hd) x

omit [NeZero m] in
lemma from_part (hd : d ∣ part m p) (x : Z m) :
    proj hd (coord m p x) = proj (hd.trans (Nat.ordProj_dvd m p)) x :=
  project_twice _ hd x

lemma prime_part (hp : p.Prime) (hd : p ∣ m) : p ∣ part m p := by
  have he : 1 ≤ m.factorization p :=
    (hp.pow_dvd_iff_le_factorization (NeZero.ne m)).mp (by rwa [pow_one])
  exact dvd_pow_self p (by omega : m.factorization p ≠ 0)

lemma parts_zero {x : Z m} (h : ∀ p ∈ m.primeFactors, coord m p x = 0) : x = 0 := by
  have hw : m ∣ x.val := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    by_cases hk : k = 0
    · simp [hk]
    have hd' := (dvd_pow_self p hk).trans hd
    have he := h p (Nat.mem_primeFactors.mpr ⟨hp,hd',NeZero.ne m⟩)
    rw [coord,proj_val,ZMod.natCast_eq_zero_iff] at he
    exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization (NeZero.ne m)).mp hd)).trans he
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff x.val m).mpr hw

lemma project_zero_factor (hd : d ∣ m) {x : Z m} (hx : proj hd x = 0) :
    ∃ y : Z m, x = (d:Z m)*y := by
  rw [proj_val,ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,?_⟩
  rw [← Nat.cast_mul,← hn,ZMod.natCast_zmod_val]

/-- Induction on e only uses the geometric sum of q powers. -/
lemma principal_power (hd : q ∣ m) {u : Z m} (hu : proj hd u = 1) (e : ℕ) :
    ∃ c : Z m, u^(q^e)-1 = (q:Z m)^e*c := by
  induction e with
  | zero => exact ⟨u-1,by simp⟩
  | succ e ih =>
    obtain ⟨c,hc⟩ := ih
    let v := u^(q^e)
    have hsum : proj hd (∑ i ∈ range q, v^i) = 0 := by
      have hv : proj hd v = 1 := by unfold v; rw [map_pow,hu,one_pow]
      simp only [map_sum,map_pow,hv,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    obtain ⟨b,hb⟩ := project_zero_factor hd hsum
    refine ⟨b*c,?_⟩
    rw [pow_succ q,pow_mul,← geom_sum_mul,hb,hc,pow_succ]
    ring

lemma kill_principal (hd : q ∣ m) {u : Z m} (hu : proj hd u = 1)
    {r : ℕ} (hr : part m q ∣ r) : coord m q (u^r) = 1 := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨c,hc⟩ := principal_power hd hu (m.factorization q)
  have h : coord m q (u^(part m q)) = 1 := by
    rw [← sub_eq_zero,← map_one (coord m q),← map_sub,hc,← Nat.cast_pow,
      map_mul,map_natCast]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),zero_mul]
  rw [ha,pow_mul,map_pow,h,one_pow]

def away (m l : ℕ) := ∏ q ∈ m.primeFactors.erase l, part m q

omit [NeZero m] in
lemma part_away (hq : q ∈ m.primeFactors) {l : ℕ} (hne : q ≠ l) :
    part m q ∣ away m l := dvd_prod_of_mem (part m) (mem_erase.mpr ⟨hne,hq⟩)

omit [NeZero m] in
lemma not_dvd_away (m : ℕ) (hp : p.Prime) : ¬ p ∣ away m p := by
  apply hp.coprime_iff_not_dvd.mp
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hne,he⟩ := mem_erase.mp hq
  exact ((Nat.coprime_primes hp (Nat.mem_primeFactors.mp he).1).mpr hne.symm).pow_right _

omit [NeZero m] in
theorem surviving_prime (hp : p.Prime) (hd : p ∣ m) (u : (Z m)ˣ)
    (hu : proj hd u.val ≠ 1) :
    ∃ l : ℕ, l.Prime ∧ l < p ∧ proj hd (u.val ^ away m l) ≠ 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let v := ZMod.unitsMap hd u
  have hv : v ≠ 1 := fun h => hu (congrArg Units.val h)
  obtain ⟨l,hl,hlo⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hv)
  have hdv : orderOf v ∣ p-1 := by
    rw [← Nat.totient_prime hp,← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  refine ⟨l,hl,?_,?_⟩
  · have hp2 := hp.two_le
    have hle : l ≤ p-1 := Nat.le_of_dvd (by omega) (hlo.trans hdv)
    omega
  intro he
  have hpw : v ^ away m l = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    rwa [map_pow] at he
  exact not_dvd_away m hl (hlo.trans (orderOf_dvd_iff_pow_eq_one.mpr hpw))

end RuzsaOrbit

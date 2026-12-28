import RuzsaOrbit.Active
import RuzsaOrbit.Component

/-! Localize a point symmetry at its nontrivial prime slopes and at most
one additional prime. That extra prime can always be taken smaller than
every member of the original support. -/

noncomputable section
namespace RuzsaOrbit
open Finset Spread
open scoped Classical

variable {m B p q l : ℕ} {g f : Aff m} {a : Z m}

def quiet (q : ℕ) (g : Aff m) : Prop :=
  coord m q (slope g) = 1 ∧ coord m q g.2 = 0

def lit (B : ℕ) (S : Mask) (g : Aff m) : Prop :=
  ∃ p ∈ S, B < p ∧ p ∈ roots g

def spin (g : Aff m) (a : Z m) (r : ℕ) : Aff m :=
  (g.1^r,a - slope g^r * a)

lemma spin_slope (g : Aff m) (a : Z m) (r : ℕ) : slope (spin g a r) = slope g^r :=
  Units.val_pow_eq_pow_val _ _

lemma spin_act (g : Aff m) (a x : Z m) (r : ℕ) :
    act (spin g a r) x = a + slope g^r * (x-a) := by
  rw [act,spin_slope]
  change slope g ^ r * x + (a - slope g ^ r * a) = _
  ring

lemma spin_quiet {r : ℕ} (h : coord m q (slope g ^ r) = 1) (a : Z m) :
    quiet q (spin g a r) := by
  refine ⟨by rw [spin_slope,h],?_⟩
  change coord m q (a - slope g^r * a) = 0
  rw [map_sub,map_mul,h,one_mul,sub_self]

lemma quiet_spin (h : quiet q g) (a : Z m) (n : ℕ) : quiet q (spin g a n) :=
  spin_quiet (by rw [map_pow,h.1,one_pow]) a

lemma quiet_reduction (h : quiet p g) (hp : p.Prime) (hd : p ∣ m) [NeZero m] :
    proj hd (slope g) = 1 ∧ proj hd g.2 = 0 := by
  have dv := prime_part hp hd
  rw [← from_part dv,← from_part dv,h.1,h.2,map_one,map_zero]
  exact ⟨rfl,rfl⟩

lemma relative_one {d : ℕ} (π : Z m →+* Z d) (h : π (slope g) = π (slope f)) :
    π (slope (relative g f)) = 1 := by
  change π ((g.1⁻¹).val * slope f) = 1
  rw [map_mul,← h,← map_mul,show (g.1⁻¹).val*slope g = 1 from g.1.inv_val,map_one]

lemma relative_lit {d : ℕ} (π : Z m →+* Z d)
    (h : π (slope g) = 1) (hn : π (slope f) ≠ 1) : π (slope (relative g f)) ≠ 1 := by
  have he : slope g * slope (relative g f) = slope f := by
    change slope g * ((g.1⁻¹).val * slope f) = _
    rw [← mul_assoc,show slope g * (g.1⁻¹).val = 1 from g.1.val_inv,one_mul]
  intro he'
  apply hn
  rw [← he,map_mul,h,he',one_mul]

lemma relative_quiet (hg : quiet q g) (hf : quiet q f) : quiet q (relative g f) := by
  refine ⟨relative_one _ (hg.1.trans hf.1.symm),?_⟩
  change coord m q ((g.1⁻¹).val * (f.2-g.2)) = 0
  rw [map_mul,map_sub,hg.2,hf.2,sub_self,mul_zero]

variable [NeZero m] {A : Finset (Z m)}

lemma spin_stable (hg : g ∈ stab A) (hfix : act g a = a) (n : ℕ) : spin g a n ∈ stab A := by
  have closed (x : Z m) (hx : x ∈ A) : act (spin g a n) x ∈ A := by
    rw [spin_act]
    induction n with
    | zero => simpa
    | succ n ih =>
      have hh := (stab_act hg).mpr ih
      rw [at_fixed hfix,add_sub_cancel_left,← mul_assoc,← pow_succ'] at hh
      exact hh
  apply mem_stab.mpr
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact closed y hy
  rw [moved,card_image_of_injective _ (act_inj _)]

lemma outside_roots {q : ℕ} (hq : q.Prime)
    (h : q ∉ roots g) (hd : q ∣ m) : proj hd (slope g) = 1 := by
  by_contra hn
  exact h (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,NeZero.ne _⟩,hd,hn⟩)

lemma LargeFix.principal (hg : LargeFix A B a g) (hl : l.Prime)
    (hout : l ∉ roots g) (r : ℕ) : Principal (coord m l (slope g ^ r)) := by
  constructor
  · intro p hd hp
    have he : p = l := (Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow hd)
    subst p
    rw [from_part,map_pow,outside_roots hl hout,one_pow]
  intro hd
  rw [from_part,map_pow,hg.four,one_pow]

structure Piece (A : Finset (Z m)) (B : ℕ) (S : Mask) (l : ℕ) (g : Aff m) : Prop where
  stable : g ∈ stab A
  fixed : ∃ a, act g a = a
  key : lit B S g
  prime : l.Prime
  low : ∀ p ∈ S, l < p
  principal : Principal (coord m l (slope g))
  outside : ∀ q ∈ m.primeFactors, q ∉ S → q ≠ l → quiet q g

theorem LargeFix.localize (hg : LargeFix A B a g) :
    ∃ (l : ℕ) (f : Aff m), Piece A B (roots g) l f := by
  let p := (roots g).min' hg.nonempty
  have hp : p ∈ roots g := min'_mem _ _
  obtain ⟨hp',hd,hu⟩ := roots_spec hp
  obtain ⟨l,hl,hlp,hv⟩ := surviving_prime hp' hd g.1 hu
  have low (q) (hq : q ∈ roots g) : l < q := hlp.trans_le (min'_le _ _ hq)
  have hout : l ∉ roots g := fun h => (low l h).false
  let r := away m l
  refine ⟨l,spin g a r,spin_stable hg.stable hg.fixed r,⟨a,by simp [spin_act]⟩,
    ⟨p,hp,hg.large p hp,?_⟩,hl,low,?_,?_⟩
  · refine mem_filter.mpr ⟨(mem_filter.mp hp).1,hd,?_⟩
    rw [spin_slope]
    exact hv
  · rw [spin_slope]
    exact hg.principal hl hout r
  intro q hq ho hn
  obtain ⟨hq',hqd,_⟩ := Nat.mem_primeFactors.mp hq
  exact spin_quiet (kill_principal hqd (outside_roots hq' ho hqd) (part_away hq hn)) a

end RuzsaOrbit

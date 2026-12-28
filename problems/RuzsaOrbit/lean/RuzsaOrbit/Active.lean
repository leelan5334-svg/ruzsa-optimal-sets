import RuzsaOrbit.Counting
import RuzsaOrbit.MaskRounds

/-! A large stabilizer supplies, at every point of A, an affine symmetry
whose nontrivial slopes occur only at large primes. Their support satisfies
the weighted spread inequality with all multiplicities included. -/

noncomputable section
namespace RuzsaOrbit
open Finset Spread
open scoped Classical

variable {m C B : ℕ} [NeZero m] {A : Finset (Z m)} {a : Z m} {g : Aff m}

def roots (g : Aff m) := m.primeFactors.filter fun p =>
  ∃ h : p ∣ m, proj h (slope g) ≠ 1

omit [NeZero m] in
theorem roots_spec {p : ℕ} (hp : p ∈ roots g) :
    p.Prime ∧ ∃ hd : p ∣ m, proj hd (slope g) ≠ 1 :=
  ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

theorem roots_sub (hg : g ∈ stab A) (ha : act g a = a) : roots g ⊆ support A a := by
  intro p hp
  obtain ⟨h,hd,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,hd,g,hg,ha,he⟩

theorem Good.spread (h : Good A C) {F : Z m → Mask}
    (hs : ∀ x ∈ A, F x ⊆ support A x) : SpreadAt A F C A.card := by
  intro E
  let S := A.filter fun i => E ⊆ F i
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have ha : S ⊆ A := filter_subset _ _
    have he (i) (hi : i ∈ S) : E ⊆ support A i := (mem_filter.mp hi).2.trans (hs i (ha hi))
    have hl := class_sum_card ((he x hx).trans (support_sub A x)) he
    have hb := h.partial ha
    calc
      S.card^2 * weight E ≤ ((sums S).card*C)*weight E := Nat.mul_le_mul_right _ hb
      _ = C * ((sums S).card * weight E) := by ring
      _ ≤ C * ((periods A).card * m) := Nat.mul_le_mul_left _ hl
      _ ≤ C * (C * A.card^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h.period_bound h.lower)
      _ = _ := by ring
  change S.card^2 * _ ≤ _
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp

def threshold (B C : ℕ) := B.factorial * C^2

structure LargeFix (A : Finset (Z m)) (B : ℕ) (a : Z m) (g : Aff m) : Prop where
  stable : g ∈ stab A
  fixed : act g a = a
  four : ∀ h : 4 ∣ m, proj h (slope g) = 1
  nonempty : (roots g).Nonempty
  large : ∀ p ∈ roots g, B < p

lemma Good.large_fix (h : Good A C) (hB : 4 ≤ B)
    (hbig : A.card * threshold B C < (stab A).card) (ha : a ∈ A) :
    ∃ g : Aff m, LargeFix A B a g := by
  let f := fun g : Aff m => (act g a,(slope g).val % B.factorial)
  let T := A ×ˢ range B.factorial
  have hf (g) (hg : g ∈ stab A) : f g ∈ T :=
    mem_product.mpr ⟨(stab_act hg).mpr ha,mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _))⟩
  by_contra hno
  apply hbig.not_ge
  rw [threshold,← Nat.mul_assoc]
  have ht : T.card = A.card * B.factorial := by simp [T]
  rw [← ht]
  refine fibres f hf _ ?_
  intro z _
  apply h.principal_family a
  intro g hg u hu
  obtain ⟨hgs,hgf⟩ := mem_filter.mp hg
  obtain ⟨hus,huf⟩ := mem_filter.mp hu
  obtain ⟨he,hr⟩ := Prod.mk.inj (hgf.trans huf.symm)
  have hst := relative_stab ((mem_stab.mp hgs).trans (mem_stab.mp hus).symm)
  have hfix : act (relative g u) a = a := act_inj g ((relative_act g u a).trans he.symm)
  have small (d : ℕ) (hd : d ∣ m) (hd' : 0 < d) (hdB : d ≤ B) :
      proj hd (slope (relative g u)) = 1 := by
    have hm : Nat.ModEq B.factorial (slope g).val (slope u).val := hr
    have heq : proj hd (slope g) = proj hd (slope u) := by
      rw [proj_val,proj_val,ZMod.natCast_eq_natCast_iff]
      exact hm.of_dvd (Nat.dvd_factorial hd' hdB)
    change proj hd ((g.1⁻¹).val * slope u) = 1
    rw [map_mul,← heq,← map_mul,show (g.1⁻¹).val * slope g = 1 from g.1.inv_val,map_one]
  have h4 := fun hd : 4 ∣ m => small 4 hd (by decide) hB
  refine ⟨hst,hfix,?_,h4⟩
  intro p hd hp
  by_contra hne
  apply hno
  refine ⟨relative g u,hst,hfix,h4,?_,?_⟩
  · exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩,hd,hne⟩⟩
  intro q hq
  obtain ⟨hq',hqd,hne'⟩ := roots_spec hq
  exact lt_of_not_ge (fun hle => hne' (small q hqd hq'.pos hle))

/-- If the desired linear bound fails, then there is an arbitrarily large
prescribed number of point symmetries with pairwise disjoint prime supports. -/
theorem Good.many_fixes (h : Good A C) {k : ℕ} (hk : 0 < k)
    (hB : 4 ≤ B) (hcap : cap C k 0 ≤ B)
    (hbig : A.card * threshold B C < (stab A).card) :
    ∃ (f : Z m → Aff m) (T : Finset (Z m)), T.card = k ∧
      (∀ i ∈ T, LargeFix A B i (f i)) ∧ Apart T (fun i => roots (f i)) := by
  choose! f hf using fun a (ha : a ∈ A) => h.large_fix hB hbig ha
  let U := m.primeFactors.filter fun p => B < p
  have hu (p) (hp : p ∈ U) := hcap.trans_lt (mem_filter.mp hp).2
  have sub (i) (hi : i ∈ A) : roots (f i) ⊆ U :=
    fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(hf i hi).large p hp⟩
  obtain ⟨T,ht,hk',hd⟩ := disjoint_members hk hu h.nonempty sub
    (fun i hi => (hf i hi).nonempty)
    (h.spread (fun i hi => roots_sub (hf i hi).stable (hf i hi).fixed))
  exact ⟨f,T,hk',fun i hi => hf i (ht hi),hd⟩

end RuzsaOrbit

import RuzsaOrbit.LocalPower

/-! Cancel slopes in pairs. At a common extra coordinate the remaining
translations add linearly, so canceling the translations is unnecessary. -/

noncomputable section
namespace RuzsaOrbit
open Finset Spread
open scoped Classical

variable {m B l p : ℕ} {S T : Mask}

lemma mul_factor_of_val [NeZero m] {x y : Z m}
    (h : x.val.gcd m ∣ y.val) : ∃ z : Z m, y = z*x := by
  obtain ⟨c,hc⟩ := h
  refine ⟨(c:Z m)*x⁻¹,?_⟩
  calc
    y = (y.val : Z m) := (ZMod.natCast_zmod_val y).symm
    _ = _ := by rw [hc,Nat.cast_mul,← ZMod.mul_inv_eq_gcd]; ring

theorem component_chain (hl : l.Prime) (x y : Z (part m l)) :
    (∃ z, y = z*x) ∨ ∃ z, x = z*y := by
  let _ : NeZero (part m l) := ⟨(Nat.ordProj_pos m l).ne'⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hl).mp (Nat.gcd_dvd_right x.val (part m l))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hl).mp (Nat.gcd_dvd_right y.val (part m l))
  rcases le_total i j with he|he
  · left
    apply mul_factor_of_val
    apply dvd_trans _ (Nat.gcd_dvd_left y.val (part m l))
    rw [hi,hj]
    exact pow_dvd_pow _ he
  right
  apply mul_factor_of_val
  apply dvd_trans _ (Nat.gcd_dvd_left x.val (part m l))
  rw [hi,hj]
  exact pow_dvd_pow _ he

lemma match_component {g f : Aff m} (hg : Principal (coord m l (slope g)))
    (hd : ∃ z, coord m l (slope f)-1 = z*(coord m l (slope g)-1)) :
    ∃ r : ℕ, coord m l (slope g ^ r) = coord m l (slope f) := by
  let _ : NeZero (part m l) := ⟨(Nat.ordProj_pos m l).ne'⟩
  let u := ZMod.unitsMap (Nat.ordProj_dvd m l) g.1
  obtain ⟨z,hz⟩ := hd
  obtain ⟨r,hr⟩ := fill_coset u hg z
  refine ⟨r,?_⟩
  rw [map_pow]
  exact sub_left_inj.mp (hr.trans hz.symm)

variable [NeZero m] {A : Finset (Z m)} {g f : Aff m}

/-- Outside S the slope is one. A translation may remain at l, but l lies
outside every selected mask. Setting l=0 represents the no-exception case. -/
structure Ready (A : Finset (Z m)) (B l : ℕ) (S : Mask) (g : Aff m) : Prop where
  stable : g ∈ stab A
  key : lit B S g
  absent : l ∉ S
  slope_one : ∀ q ∈ m.primeFactors, q ∉ S → coord m q (slope g) = 1
  outside : ∀ q ∈ m.primeFactors, q ∉ S → q ≠ l → quiet q g

lemma Piece.ready (hg : Piece A B S l g) : Ready A B 0 (insert l S) g := by
  obtain ⟨p,hp,hb,hr⟩ := hg.key
  have off (q) (hq : q ∈ m.primeFactors) (ho : q ∉ insert l S) : quiet q g := by
    rw [mem_insert,not_or] at ho
    exact hg.outside _ hq ho.2 ho.1
  refine ⟨hg.stable,⟨p,mem_insert_of_mem hp,hb,hr⟩,?_,fun q hq ho => (off q hq ho).1,
    fun q hq ho _ => off q hq ho⟩
  rw [mem_insert,not_or]
  exact ⟨hg.prime.ne_zero.symm,fun h => (Nat.not_lt_zero l) (hg.low 0 h)⟩

lemma Piece.combine (hg : Piece A B S l g) (hf : Piece A B T l f)
    (hd : Disjoint S T) (hm : ∃ r : ℕ, coord m l (slope g ^ r) = coord m l (slope f)) :
    ∃ u, Ready A B l (S ∪ T) u := by
  obtain ⟨r,hr⟩ := hm
  obtain ⟨a,ha⟩ := hg.fixed
  let w := spin g a r
  have hw : w ∈ stab A := spin_stable hg.stable ha r
  have off (q) (hq : q ∈ m.primeFactors) (ho : q ∉ S ∪ T) (hne : q ≠ l) :
      quiet q (relative w f) := by
    rw [mem_union,not_or] at ho
    exact relative_quiet (quiet_spin (hg.outside q hq ho.1 hne) a r)
      (hf.outside q hq ho.2 hne)
  refine ⟨relative w f,relative_stab ((mem_stab.mp hw).trans (mem_stab.mp hf.stable).symm),
    ?_,?_,?_,off⟩
  · obtain ⟨p,hp,hb,hp'⟩ := hf.key
    obtain ⟨hp0,hpd,hne⟩ := roots_spec hp'
    have notS := disjoint_left.mp hd.symm hp
    have hq := hg.outside p (mem_filter.mp hp').1 notS (hf.low _ hp).ne'
    have hs := (quiet_reduction (quiet_spin hq a r) hp0 hpd).1
    exact ⟨p,mem_union_right _ hp,hb,
      mem_filter.mpr ⟨(mem_filter.mp hp').1,hpd,relative_lit _ hs hne⟩⟩
  · rw [mem_union,not_or]
    exact ⟨fun h => (hg.low l h).false,fun h => (hf.low l h).false⟩
  intro q hq ho
  by_cases h : q = l
  · subst q
    exact relative_one _ (by unfold w; rw [spin_slope,hr])
  exact (off q hq ho h).1

theorem Piece.pair (hg : Piece A B S l g) (hf : Piece A B T l f) (hd : Disjoint S T) :
    ∃ u, Ready A B l (S ∪ T) u := by
  rcases component_chain (m := m) hg.prime (coord m l (slope g)-1)
    (coord m l (slope f)-1) with h|h
  · exact hg.combine hf hd (match_component hg.principal h)
  rw [union_comm]
  exact hf.combine hg hd.symm (match_component hf.principal h)

end RuzsaOrbit

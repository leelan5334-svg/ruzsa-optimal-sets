import RuzsaOrbit.Teams

/-! On disjoint masks all mixed displacement terms vanish. For each x
every subset of the selected actions yields a first summand of the same
element. Three test points distinguish all subsets simultaneously. -/

noncomputable section
namespace RuzsaOrbit
open Finset Spread
open scoped Classical

variable {m B l : ℕ} {g f : Aff m} {S T : Mask}

def delta (g : Aff m) (x : Z m) := act g x - x

lemma delta_add (g : Aff m) (x y : Z m) :
    act g (x+y) = x+y + delta g x + (slope g-1)*y := by
  unfold delta act
  ring

lemma quiet.delta_zero {q : ℕ} (h : quiet q g) (x : Z m) : coord m q (delta g x) = 0 := by
  rw [delta,act,map_sub,map_add,map_mul,h.1,h.2]
  ring

variable [NeZero m] {A : Finset (Z m)}

/-- At a shared translation coordinate the factor slope - 1 is zero. -/
lemma Ready.cross (hg : Ready A B l S g) (hf : Ready A B l T f)
    (hd : Disjoint S T) (x : Z m) : (slope g-1)*delta f x = 0 := by
  apply parts_zero
  intro p hp
  rw [map_mul,map_sub,map_one]
  by_cases h : p ∈ S
  · have hn : p ≠ l := fun he => hg.absent (he ▸ h)
    have ho := hf.outside p hp (disjoint_left.mp hd h) hn
    rw [ho.delta_zero,mul_zero]
  rw [hg.slope_one p hp h,sub_self,zero_mul]

abbrev UnitMask (m : ℕ) := Mask × Aff m

def offset (T : Finset (UnitMask m)) (x : Z m) := x + ∑ i ∈ T, delta i.2 x

variable {L : Finset (UnitMask m)}

lemma offset_mem (hd : Apart L Prod.fst) (hr : ∀ i ∈ L, Ready A B l i.1 i.2)
    {T : Finset (UnitMask m)} (ht : T ⊆ L) {x : Z m} (hx : x ∈ A) :
    offset T x ∈ A := by
  induction T using Finset.induction_on with
  | empty => simpa [offset]
  | @insert i T hi ih =>
    obtain ⟨hil,ht'⟩ := insert_subset_iff.mp ht
    have hcross : (slope i.2-1)*(∑ j ∈ T, delta j.2 x) = 0 := by
      rw [Finset.mul_sum]
      apply sum_eq_zero
      intro j hj
      have hne : i ≠ j := fun he => hi (he ▸ hj)
      exact (hr i hil).cross (hr j (ht' hj)) (hd i hil j (ht' hj) hne) x
    have h := (stab_act (hr i hil).stable).mpr (ih ht')
    unfold offset at h ⊢
    rw [delta_add,hcross,add_zero] at h
    rw [sum_insert hi,add_comm (delta i.2 x),← add_assoc]
    exact h

def common (L : Finset (UnitMask m)) (x : Z m) := x + offset L x

theorem offset_rep (hd : Apart L Prod.fst) (hr : ∀ i ∈ L, Ready A B l i.1 i.2)
    {T : Finset (UnitMask m)} (ht : T ⊆ L) {x : Z m} (hx : x ∈ A) :
    offset T x ∈ reps A (common L x) := by
  refine mem_filter.mpr ⟨offset_mem hd hr ht hx,?_⟩
  have he : common L x - offset T x = offset (L \ T) x := by
    have hs := sum_sdiff ht (f := fun i : UnitMask m => delta i.2 x)
    unfold common offset
    linear_combination -hs
  rw [he]
  exact offset_mem hd hr sdiff_subset hx

def slope_sum (T : Finset (UnitMask m)) : Z m := ∑ i ∈ T, (slope i.2 - 1)

omit [NeZero m] in
lemma three_tests (T : Finset (UnitMask m)) {a x y : Z m} (he : x+y = a+a+1) :
    offset T x + offset T y - 2*offset T a = 1 + slope_sum T := by
  have hh : (∑ i ∈ T, delta i.2 x) + (∑ i ∈ T, delta i.2 y) -
      2*(∑ i ∈ T, delta i.2 a) = slope_sum T := by
    rw [Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib,slope_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold delta act
    linear_combination (slope i.2 - 1) * he
  unfold offset
  linear_combination he + hh

lemma slope_subset (hd : Apart L Prod.fst) (hr : ∀ i ∈ L, Ready A B l i.1 i.2)
    {T V : Finset (UnitMask m)} (ht : T ⊆ L) (hv : V ⊆ L)
    (he : slope_sum T = slope_sum V) : T ⊆ V := by
  intro i hi
  by_contra hn
  obtain ⟨p,hp,_,hp'⟩ := (hr i (ht hi)).key
  obtain ⟨hprime,hpd,hne⟩ := roots_spec hp'
  have off (j) (hj : j ∈ L) (hij : j ≠ i) : proj hpd (slope j.2 - 1) = 0 := by
    have ho : p ∉ j.1 := disjoint_left.mp (hd i (ht hi) j hj hij.symm) hp
    have hl : p ≠ l := fun e => (hr i (ht hi)).absent (e ▸ hp)
    have hq := (hr j hj).outside _ (mem_filter.mp hp').1 ho hl
    rw [map_sub,map_one,(quiet_reduction hq hprime hpd).1,sub_self]
  have a : proj hpd (slope_sum T) = proj hpd (slope i.2-1) := by
    rw [slope_sum,map_sum]
    exact sum_eq_single_of_mem i hi (fun j hj hji => off j (ht hj) hji)
  have b : proj hpd (slope_sum V) = 0 := by
    rw [slope_sum,map_sum]
    exact sum_eq_zero fun j hj => off j (hv hj) (fun e => hn (e ▸ hj))
  rw [he,b,map_sub,map_one] at a
  exact hne (sub_eq_zero.mp a.symm)

end RuzsaOrbit

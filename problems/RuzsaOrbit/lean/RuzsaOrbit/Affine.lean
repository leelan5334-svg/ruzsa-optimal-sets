import RuzsaOrbit.Core

/-! Affine images, their fibres, and the translation subgroup. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section
variable {m C : ℕ} {A : Finset (Z m)}

abbrev Aff (m : ℕ) := (Z m)ˣ × Z m
def slope (g : Aff m) : Z m := g.1.val
def act (g : Aff m) (x : Z m) := slope g * x + g.2
def moved (g : Aff m) (A : Finset (Z m)) := A.image (act g)

theorem act_inj (g : Aff m) : Function.Injective (act g) := by
  intro x y he
  have h : g.1.val*x = g.1.val*y := add_right_cancel he
  exact g.1.isUnit.mul_right_inj.mp h

theorem act_mem {g : Aff m} {x : Z m} : act g x ∈ moved g A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact (act_inj g he) ▸ hy
  · exact mem_image_of_mem _

theorem slope_inv (g : Aff m) : g.1.val * (g.1⁻¹).val = 1 := g.1.val_inv

def relative (g h : Aff m) : Aff m :=
  (g.1⁻¹*h.1,(g.1⁻¹).val*(h.2-g.2))

theorem relative_act (g h : Aff m) (x : Z m) : act g (act (relative g h) x) = act h x := by
  simp only [act,relative,slope,Units.val_mul]
  rw [mul_add,← mul_assoc,← mul_assoc,slope_inv,one_mul,← mul_assoc,slope_inv,
    one_mul,add_assoc,sub_add_cancel]

theorem relative_inj (g : Aff m) : Function.Injective (relative g) := by
  intro h f he
  have hf (x : Z m) : act h x = act f x := by rw [← relative_act g h,he,relative_act]
  have ht : h.2 = f.2 := by simpa [act] using hf 0
  exact Prod.ext (Units.ext (by simpa [act,slope,ht] using hf 1)) ht

theorem Good.moved (h : Good A C) (g : Aff m) : Good (moved g A) C := by
  rw [good_iff] at h ⊢
  intro z
  let s := (g.1⁻¹).val*(z-2*g.2)
  have he : slope g * s = z - 2*g.2 := by
    dsimp [s,slope]
    rw [← mul_assoc,slope_inv,one_mul]
  have hex (x : Z m) : z - act g x = act g (s-x) := by
    unfold act
    rw [mul_sub,he]
    ring
  have hs : reps (RuzsaOrbit.moved g A) z = (reps A s).image (act g) := by
    ext y
    rw [reps,mem_filter,mem_image]
    constructor
    · rintro ⟨hy,hy'⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [hex,act_mem] at hy'
      exact ⟨x,mem_filter.mpr ⟨hx,hy'⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      rw [hex,act_mem,act_mem]
      exact mem_filter.mp hx
  rw [hs,card_image_of_injective _ (act_inj g)]
  exact h s

variable [NeZero m]

def stab (A : Finset (Z m)) : Finset (Aff m) := univ.filter fun g => moved g A = A

theorem mem_stab {g : Aff m} : g ∈ stab A ↔ moved g A = A := by simp [stab]

theorem stab_act {g : Aff m} (h : g ∈ stab A) {x : Z m} : act g x ∈ A ↔ x ∈ A := by
  have := act_mem (A := A) (x := x) (g := g)
  rwa [mem_stab.mp h] at this

theorem relative_stab {g h : Aff m} (he : moved g A = moved h A) :
    relative g h ∈ stab A := by
  rw [mem_stab]
  have hs : moved (relative g h) A ⊆ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [← act_mem (g := g),relative_act,he,act_mem]
    exact hx
  exact eq_of_subset_of_card_le hs (by rw [moved,card_image_of_injective _ (act_inj _)])

theorem orbit_bound (h : Good A (R m)) :
    m*m.totient ≤ count m * (stab A).card := by
  have hc : (univ : Finset (Aff m)).card = m*m.totient := by
    rw [card_univ,Fintype.card_prod,ZMod.card_units_eq_totient,ZMod.card,mul_comm]
  rw [← hc,count]
  refine fibres (S := univ) (T := optimal m) (fun g => moved g A)
    (fun g _ => mem_optimal.mpr (h.moved g)) _ ?_
  intro B _
  let S := univ.filter fun g : Aff m => moved g A = B
  by_cases hs : S.Nonempty
  · obtain ⟨g,hg⟩ := hs
    apply card_le_card_of_injOn (relative g) _ (relative_inj g).injOn
    intro f hf
    exact relative_stab ((mem_filter.mp hg).2.trans (mem_filter.mp hf).2.symm)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    exact Nat.zero_le _

def periods (A : Finset (Z m)) : Finset (Z m) :=
  univ.filter fun d => ∀ x, x ∈ A ↔ x+d ∈ A

theorem period_iff {d : Z m} : d ∈ periods A ↔ ∀ x, x ∈ A ↔ x+d ∈ A := by
  simp only [periods,mem_filter,mem_univ,true_and]

theorem period_pos (A : Finset (Z m)) : 0 < (periods A).card :=
  card_pos.mpr ⟨0,period_iff.mpr (by simp)⟩

theorem Good.period_bound (h : Good A C) : (periods A).card ≤ C := by
  obtain ⟨a,ha⟩ := h.nonempty
  apply le_trans _ (h.bound (a+a))
  apply card_le_card_of_injOn (fun d => a+d) _ (add_right_injective a).injOn
  intro d hd
  have hp := period_iff.mp hd
  refine mem_filter.mpr ⟨(hp a).mp ha,?_⟩
  rw [show a+a-(a+d) = a-d by ring]
  exact (hp _).mpr (by rwa [sub_add_cancel])

theorem period_killed {d : Z m} (hd : d ∈ periods A) :
    ((periods A).card : Z m) * d = 0 := by
  let T := periods A
  have hi : Function.Injective (fun x => x+d) := add_left_injective d
  have hs : T.image (fun x => x+d) ⊆ T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply period_iff.mpr
    intro a
    rw [← add_assoc]
    exact (period_iff.mp hy a).trans (period_iff.mp hd (a+y))
  have he : T.image (fun x => x+d) = T :=
    eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ hi])
  have hsum : ∑ x ∈ T, (x+d) = ∑ x ∈ T, x := by
    conv_rhs => rw [← he,sum_image hi.injOn]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  exact add_eq_left.mp hsum

omit [NeZero m] in
theorem act_surj (g : Aff m) : Function.Surjective (act g) := by
  intro x
  refine ⟨(g.1⁻¹).val*(x-g.2),?_⟩
  rw [act,slope,← mul_assoc,slope_inv,one_mul,sub_add_cancel]

omit [NeZero m] in
theorem at_fixed {a : Z m} {g : Aff m} (hg : act g a = a) (x : Z m) :
    act g x = a + slope g * (x-a) := by
  unfold act at *
  linear_combination hg

/-- Two affine symmetries fixing a and b in either order differ by
a translation. Its displacement is controlled by the common period count. -/
theorem commutator {a b : Z m} {g f : Aff m} (hg : g ∈ stab A) (hf : f ∈ stab A)
    (hga : act g a = a) (hfb : act f b = b) :
    (slope g-1)*(slope f-1)*(a-b) ∈ periods A := by
  apply period_iff.mpr
  intro x
  obtain ⟨y,rfl⟩ := act_surj f x
  obtain ⟨z,rfl⟩ := act_surj g y
  have he : act f (act g z) + (slope g-1)*(slope f-1)*(a-b) = act g (act f z) := by
    rw [at_fixed hfb,at_fixed hga,at_fixed hga,at_fixed hfb]
    ring
  rw [he,stab_act hf,stab_act hg,stab_act hg,stab_act hf]

end
end RuzsaOrbit

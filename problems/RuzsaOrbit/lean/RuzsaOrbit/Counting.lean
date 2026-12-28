import RuzsaOrbit.Support

/-! The image of a carefully chosen point and a single small residue of
the slope leave at most C² choices for an affine symmetry. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section

variable {m C : ℕ} [NeZero m] {A : Finset (Z m)} {a : Z m} {g f : Aff m}

def label (A : Finset (Z m)) (a : Z m) (g : Aff m) :=
  (act g a, (slope g).val % (4*weight (support A a)))

theorem principal_of_label (hg : g ∈ stab A) (hf : f ∈ stab A)
    (he : label A a g = label A a f) :
    relative g f ∈ stab A ∧ act (relative g f) a = a ∧ Principal (slope (relative g f)) := by
  have hs := relative_stab ((mem_stab.mp hg).trans (mem_stab.mp hf).symm)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have ha : act (relative g f) a = a :=
    act_inj g ((relative_act g f a).trans h₁.symm)
  have hh (d : ℕ) (hd : d ∣ m) (h : d ∣ 4*weight (support A a)) :
      proj hd (slope (relative g f)) = 1 := by
    have hm : Nat.ModEq (4*weight (support A a)) (slope g).val (slope f).val := h₂
    have heq : proj hd (slope g) = proj hd (slope f) := by
      rw [proj_val,proj_val,ZMod.natCast_eq_natCast_iff]
      exact hm.of_dvd h
    have hu : slope (relative g f) = (g.1⁻¹).val * slope f := rfl
    rw [hu,map_mul,← heq,← map_mul]
    have hi : (g.1⁻¹).val * slope g = 1 := g.1.inv_val
    rw [hi,map_one]
  refine ⟨hs,ha,fun p hd hprime => ?_,fun hd => hh 4 hd (dvd_mul_right _ _)⟩
  by_contra hne
  have hpm : p ∈ support A a := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hprime,hd,NeZero.ne _⟩,hd,relative g f,hs,ha,hne⟩
  exact hne (hh p hd (dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun x => x) hpm) _))

omit [NeZero m] in
theorem determine {x y : Z m} (hxy : x+y = a+a+1)
    (ha : act g a = act f a) (hx : act g x = act f x) (hy : act g y = act f y) :
    g = f := by
  have hs (k : Aff m) : act k x + act k y - 2*act k a = slope k := by
    unfold act
    linear_combination slope k * hxy
  have he : slope g = slope f := by rw [← hs g,hx,hy,ha,hs]
  rw [act,act,he] at ha
  exact Prod.ext (Units.ext he) (add_left_cancel ha)

theorem Good.principal_family (h : Good A C) (a : Z m) (T : Finset (Aff m))
    (hp : ∀ g ∈ T, ∀ f ∈ T, relative g f ∈ stab A ∧ act (relative g f) a = a ∧
      Principal (slope (relative g f))) : T.card ≤ C^2 := by
  by_cases ht : T.Nonempty
  · obtain ⟨g,hg⟩ := ht
    have data {f : Aff m} (hf : f ∈ T) := hp g hg f hf
    obtain ⟨x,hx,hy⟩ := h.cover (a+a+1)
    let y := a+a+1-x
    have he : x+y = a+a+1 := add_sub_cancel _ _
    let F := fun f => (act (relative g f) x,act (relative g f) y)
    have hi : Set.InjOn F ↑T := by
      intro f hf k hk e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact relative_inj g (determine he ((data hf).2.1.trans (data hk).2.1.symm) e₁ e₂)
    calc
      _ ≤ (reps A (x+x) ×ˢ reps A (y+y)).card := by
        apply card_le_card_of_injOn F _ hi
        intro f hf
        obtain ⟨hf',ha,hp⟩ := data hf
        exact mem_product.mpr ⟨reflected_mem hf' ha hp hx,reflected_mem hf' ha hp hy⟩
      _ ≤ _ := by rw [card_product,pow_two]; exact Nat.mul_le_mul (h.bound _) (h.bound _)
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
    exact Nat.zero_le _

theorem Good.label_bound (h : Good A C) (a : Z m) (z : Z m × ℕ) :
    ((stab A).filter fun g => label A a g = z).card ≤ C^2 := by
  apply h.principal_family a
  intro g hg f hf
  obtain ⟨hgs,hge⟩ := mem_filter.mp hg
  exact principal_of_label hgs (mem_filter.mp hf).1 (hge.trans (mem_filter.mp hf).2.symm)

theorem Good.stab_at (h : Good A C) (ha : a ∈ A) :
    (stab A).card ≤ A.card * (4*weight (support A a)) * C^2 := by
  have hd := weight_dvd (support_sub A a)
  have hpos : 0 < weight (support A a) := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  let T := A ×ˢ range (4*weight (support A a))
  have hT : T.card = A.card * (4*weight (support A a)) := by simp [T]
  rw [← hT]
  refine fibres (label A a) ?_ _ (fun z _ => h.label_bound a z)
  intro g hg
  exact mem_product.mpr ⟨(stab_act hg).mpr ha,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩

theorem Good.stabilizer (h : Good A C) :
    (stab A).card ≤ 4*C^4*4^omegaCount m*A.card := by
  obtain ⟨a,ha,hw⟩ := h.light
  calc
    _ ≤ _ := h.stab_at ha
    _ ≤ A.card*(4*(C^2*4^omegaCount m))*C^2 := by gcongr
    _ = _ := by ring

/-- A bound stated directly with Euler's totient. -/
theorem totient_bound (m : ℕ) [NeZero m] :
    m*m.totient^2 ≤ 16 * R m ^ 9 * 16^omegaCount m * count m ^ 2 := by
  obtain ⟨A,h⟩ := optimum_spec m
  have h₁ := (orbit_bound h).trans (Nat.mul_le_mul_left _ h.stabilizer)
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos m)
  calc
    _ = (m*m.totient)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h₁ 2
    _ = count m ^ 2 * 16 * R m ^ 8 * 16^omegaCount m * A.card^2 := by
      rw [show 16^omegaCount m = (4^omegaCount m)^2 by
        rw [← pow_mul,mul_comm,pow_mul]; norm_num]
      ring
    _ ≤ count m ^ 2 * 16 * R m ^ 8 * 16^omegaCount m * (m * R m) :=
      Nat.mul_le_mul_left _ h.upper
    _ = _ := by ring

end
end RuzsaOrbit

import RuzsaOrbit.Curves
import Mathlib.NumberTheory.Bertrand

/-! Two base-p digits and four shifts lift a vector basis to an arbitrary
cyclic group. Ordering of pairs and both sources of carry are explicit. -/

namespace RuzsaOrbit.Carry
open Finset Curves
open scoped Classical
noncomputable section
variable {m p : ℕ}

def shifts (p : ℕ) : Finset ℕ := {0,p,p*p,p+p*p}

theorem shifts_card (p : ℕ) : (shifts p).card ≤ 4 := by
  unfold shifts
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)) _)

def pack (x : Z p × Z p) := x.1.val + p*x.2.val

variable [NeZero p]

theorem pack_lt (x : Z p × Z p) : pack x < p^2 := by
  have := ZMod.val_lt x.1
  have hi := Nat.mul_le_mul_left p (ZMod.val_lt x.2)
  rw [Nat.mul_succ] at hi
  rw [pack,pow_two]
  omega

theorem pack_inj : Function.Injective (pack (p := p)) := by
  intro x y he
  have hx := ZMod.val_lt x.1
  have hy := ZMod.val_lt y.1
  unfold pack at he
  have h₂ : x.2.val = y.2.val := by
    rcases lt_trichotomy x.2.val y.2.val with hl|hl|hl
    · have := Nat.mul_le_mul_left p hl
      rw [Nat.mul_succ] at this
      omega
    · exact hl
    · have := Nat.mul_le_mul_left p hl
      rw [Nat.mul_succ] at this
      omega
  rw [h₂] at he
  exact Prod.ext (ZMod.val_injective _ (Nat.add_right_cancel he)) (ZMod.val_injective _ h₂)

theorem unpack {n : ℕ} (h : n < p^2) : ∃ z : Z p × Z p, pack z = n := by
  have hp : 0 < p := NeZero.pos _
  have hl : n/p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_two])
  refine ⟨((n:Z p),((n/p:ℕ):Z p)),?_⟩
  simp only [pack,ZMod.val_natCast,Nat.mod_eq_of_lt hl,Nat.mod_add_div]

theorem carry (x y : Z p × Z p) :
    ∃ c ∈ shifts p, pack x + pack y = pack (x+y) + c := by
  have digit (a b : Z p) :
      a.val + b.val = (a+b).val ∨ a.val + b.val = (a+b).val+p := by
    rcases lt_or_ge (a.val+b.val) p with h|h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  simp only [pack,Prod.fst_add,Prod.snd_add]
  rw [show x.1.val + p*x.2.val + (y.1.val+p*y.2.val) =
    x.1.val+y.1.val + p*(x.2.val+y.2.val) by ring]
  rcases digit x.1 y.1 with h|h <;> rcases digit x.2 y.2 with g|g <;> rw [h,g]
  · exact ⟨0,by simp [shifts],by ring⟩
  · exact ⟨p*p,by simp [shifts],by ring⟩
  · exact ⟨p,by simp [shifts],by ring⟩
  · exact ⟨p+p*p,by simp [shifts],by ring⟩

def out (m : ℕ) (i : ℕ) (x : Z p × Z p) : Z m := (pack x : Z m) - i
def lift (m : ℕ) (S : Finset (Z p × Z p)) : Finset (Z m) :=
  (shifts p ×ˢ S).image fun t => out m t.1 t.2

variable [NeZero m]

def wraps (p : ℕ) [NeZero p] (s : Z m) :=
  univ.filter fun w : Z p × Z p => (pack w : Z m) = s

theorem wraps_card (hp : p^2 ≤ 4*m) (s : Z m) : (wraps p s).card ≤ 4 := by
  have hm : 0 < m := NeZero.pos _
  have hu : (wraps p s).card ≤ (range 4).card := by
    apply card_le_card_of_injOn (fun w => pack w / m)
    · intro x _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ((pack_lt x).trans_le hp))
    · intro x hx y hy he
      change pack x/m = pack y/m at he
      have hmod : pack x % m = pack y % m :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp
          ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      apply pack_inj
      calc
        _ = pack x % m + m*(pack x/m) := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [he,hmod,Nat.mod_add_div]
  rwa [card_range] at hu

theorem lift_cover (hm : m ≤ p^2) {S : Finset (Z p × Z p)}
    (hc : ∀ w, ∃ x ∈ S, ∃ y ∈ S, x+y = w) (s : Z m) :
    ∃ a ∈ lift m S, s-a ∈ lift m S := by
  obtain ⟨z,hz⟩ := unpack ((ZMod.val_lt s).trans_le hm)
  obtain ⟨x,hx,y,hy,rfl⟩ := hc z
  obtain ⟨c,hc',he⟩ := carry x y
  rw [hz] at he
  have hsum : out m c x + out m 0 y = s := by
    have he' := congrArg (fun a : ℕ => (a:Z m)) he
    simp only [Nat.cast_add,ZMod.natCast_zmod_val] at he'
    simp only [out,Nat.cast_zero,sub_zero]
    linear_combination he'
  refine ⟨out m c x,mem_image.mpr ⟨(c,x),mem_product.mpr ⟨hc',hx⟩,rfl⟩,?_⟩
  rw [← hsum,add_sub_cancel_left]
  exact mem_image.mpr ⟨(0,y),mem_product.mpr ⟨by simp [shifts],hy⟩,rfl⟩

theorem union_le {X Y : Type} [DecidableEq Y] (T : Finset X) (f : X → Finset Y)
    {b k : ℕ} (ht : T.card ≤ b) (hf : ∀ x ∈ T, (f x).card ≤ k) :
    (T.biUnion f).card ≤ b*k := by
  calc
    _ ≤ ∑ x ∈ T, (f x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, k := sum_le_sum hf
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ht

theorem lift_bound [Fact p.Prime] (hp : p^2 ≤ 4*m) {S : Finset (Z p × Z p)}
    (hb : ∀ w, (possible S w).card ≤ 18) (s : Z m) :
    (reps (lift m S) s).card ≤ 4608 := by
  let T := shifts p ×ˢ shifts p ×ˢ shifts p
  let W := fun q : ℕ × ℕ × ℕ => wraps p (s+(q.1 : Z m)+(q.2.1 : Z m)-(q.2.2 : Z m))
  let f := fun (q : ℕ × ℕ × ℕ) w => (possible S w).image (out m q.1)
  have ht : T.card ≤ 64 := by
    simp only [T,card_product]
    exact Nat.mul_le_mul (shifts_card p) (Nat.mul_le_mul (shifts_card p) (shifts_card p))
  have sub : reps (lift m S) s ⊆ T.biUnion (fun q => (W q).biUnion (f q)) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    obtain ⟨⟨i,x⟩,hix,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,y⟩,hjy,hz⟩ := mem_image.mp hy
    obtain ⟨hi,hx⟩ := mem_product.mp hix
    obtain ⟨hj,hy⟩ := mem_product.mp hjy
    obtain ⟨c,hc,he⟩ := carry x y
    have he' := congrArg (fun a : ℕ => (a:Z m)) he
    simp only [Nat.cast_add] at he'
    change out m j y = s - out m i x at hz
    unfold out at hz
    have hw : x+y ∈ W (i,j,c) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change (pack (x+y) : Z m) = s+(i:Z m)+(j:Z m)-(c:Z m)
      linear_combination hz-he'
    refine mem_biUnion.mpr ⟨(i,j,c),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hc⟩⟩,
      mem_biUnion.mpr ⟨x+y,hw,mem_image.mpr ⟨x,?_,rfl⟩⟩⟩
    exact possible_mem.mpr ⟨hx,by rwa [add_sub_cancel_left]⟩
  apply le_trans (card_le_card sub)
  exact union_le T _ (k := 4*18) ht fun q _ =>
    union_le (W q) (f q) (k := 18) (wraps_card hp _) fun w _ => card_image_le.trans (hb w)

theorem cyclic_basis {p : ℕ} [Fact p.Prime] (hp : 10 ≤ p)
    (hl : m ≤ p^2) (hu : p^2 ≤ 4*m) : ∃ A : Finset (Z m), Good A 4608 := by
  obtain ⟨S,hc,hb⟩ := vector_basis hp
  exact ⟨lift m S,lift_cover hl hc,lift_bound hu hb⟩

/-- This deliberately loose absolute constant is enough for the growth
theorem. No unformalized bound for R is used. -/
theorem uniform (m : ℕ) [NeZero m] : R m ≤ 4608 := by
  by_cases h : m ≤ 4608
  · have hg : Good (univ : Finset (Z m)) m :=
      ⟨fun _ => ⟨0,mem_univ _,mem_univ _⟩,fun s =>
       (card_le_univ (reps _ s)).trans_eq (ZMod.card _)⟩
    exact (optimum_le hg).trans h
  have hl : 10 ≤ m.sqrt := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨q,hq,hq₁,hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul m.sqrt (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  have hq₃ := Nat.pow_le_pow_left hq₂ 2
  rw [mul_pow] at hq₃
  have hm := Nat.sqrt_le' m
  obtain ⟨A,hA⟩ := cyclic_basis (show 10 ≤ q by omega)
    (Nat.sqrt_lt'.mp hq₁).le (by omega)
  exact optimum_le hA

end
end RuzsaOrbit.Carry

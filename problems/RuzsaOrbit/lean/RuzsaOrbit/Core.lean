import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Combinatorics.Pigeonhole

/-! Additive bases of a cyclic group. A first summand a represents exactly
one ordered pair (a,s-a), also when a=s-a. -/

namespace RuzsaOrbit
open Finset
open scoped Classical
noncomputable section

variable {m C : ℕ} [NeZero m]
abbrev Z (m : ℕ) := ZMod m

def reps (A : Finset (Z m)) (s : Z m) := A.filter fun x => s-x ∈ A

structure Good (A : Finset (Z m)) (C : ℕ) : Prop where
  cover : ∀ s, ∃ x ∈ A, s-x ∈ A
  bound : ∀ s, (reps A s).card ≤ C

variable {A B : Finset (Z m)}

omit [NeZero m] in
theorem Good.nonempty (h : Good A C) : A.Nonempty := by
  obtain ⟨x,hx,_⟩ := h.cover 0
  exact ⟨x,hx⟩

omit [NeZero m] in
theorem good_iff : Good A C ↔ ∀ s, 1 ≤ (reps A s).card ∧ (reps A s).card ≤ C := by
  constructor
  · intro h s
    obtain ⟨x,hx,hy⟩ := h.cover s
    exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩⟩,h.bound s⟩
  · intro h
    refine ⟨fun s => ?_,fun s => (h s).2⟩
    obtain ⟨x,hx⟩ := card_pos.mp (h s).1
    exact ⟨x,mem_filter.mp hx⟩

theorem exists_good (m : ℕ) [NeZero m] : ∃ C, ∃ A : Finset (Z m), Good A C :=
  ⟨m,univ,fun _ => ⟨0,mem_univ _,mem_univ _⟩,fun s =>
    (card_le_univ (reps _ s)).trans_eq (ZMod.card _)⟩

def R (m : ℕ) [NeZero m] := Nat.find (exists_good m)
def optimal (m : ℕ) [NeZero m] : Finset (Finset (Z m)) :=
  univ.filter fun A => Good A (R m)
def count (m : ℕ) [NeZero m] := (optimal m).card

theorem optimum_spec (m : ℕ) [NeZero m] : ∃ A : Finset (Z m), Good A (R m) :=
  Nat.find_spec (exists_good m)

theorem optimum_le (h : Good A C) : R m ≤ C := Nat.find_min' (exists_good m) ⟨A,h⟩

theorem mem_optimal : A ∈ optimal m ↔ Good A (R m) := by simp [optimal]

/-- A finite map whose fibres have a common bound. -/
theorem fibres {X Y : Type} [DecidableEq Y] {S : Finset X} {T : Finset Y}
    (f : X → Y) (hf : ∀ x ∈ S, f x ∈ T) (k : ℕ)
    (h : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ k) :
    S.card ≤ T.card*k := by
  by_contra! hn
  obtain ⟨y,hy,hlt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hn
  exact hlt.not_ge (h y hy)

/-- Pick a largest fibre, without introducing a rounding convention. -/
theorem large_fibre {X Y : Type} [DecidableEq Y] {S : Finset X} {T : Finset Y}
    (f : X → Y) (hf : ∀ x ∈ S, f x ∈ T) (hs : S.Nonempty) :
    ∃ y ∈ T, S.card ≤ T.card*(S.filter fun x => f x = y).card ∧
      (S.filter fun x => f x = y).Nonempty := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨y,hy,hy'⟩ := T.exists_max_image
    (fun y => (S.filter fun x => f x = y).card) ⟨f a,hf a ha⟩
  refine ⟨y,hy,fibres f hf _ hy',?_⟩
  apply card_pos.mp
  apply lt_of_lt_of_le _ (hy' _ (hf a ha))
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩

def sums (A : Finset (Z m)) := (A ×ˢ A).image fun z => z.1+z.2

theorem Good.full (h : Good A C) : sums A = univ := by
  apply eq_univ_of_forall
  intro s
  obtain ⟨x,hx,hy⟩ := h.cover s
  exact mem_image.mpr ⟨(x,s-x),mem_product.mpr ⟨hx,hy⟩,add_sub_cancel _ _⟩

theorem Good.lower (h : Good A C) : m ≤ A.card^2 := by
  have he : (sums A).card ≤ (A ×ˢ A).card := card_image_le
  rwa [h.full,card_univ,ZMod.card,card_product,← pow_two] at he

omit [NeZero m] in
theorem Good.partial (h : Good A C) (sub : B ⊆ A) :
    B.card^2 ≤ (sums B).card*C := by
  rw [pow_two,← card_product]
  refine fibres (S := B ×ˢ B) (T := sums B) (fun z => z.1+z.2)
    (fun _ hx => mem_image_of_mem _ hx) C ?_
  intro s _
  apply le_trans _ (h.bound s)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hz
    obtain ⟨hw,rfl⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    exact mem_filter.mpr ⟨sub hx,by simpa using sub hy⟩
  · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
    have h₁ : x+y = s := (mem_filter.mp hx).2
    have h₂ : z+w = s := (mem_filter.mp hz).2
    change x = z at he
    subst z
    exact Prod.ext rfl (add_left_cancel (h₁.trans h₂.symm))

theorem Good.upper (h : Good A C) : A.card^2 ≤ m*C := by
  have hi := h.partial (Subset.refl A)
  rwa [h.full,card_univ,ZMod.card] at hi

end
end RuzsaOrbit

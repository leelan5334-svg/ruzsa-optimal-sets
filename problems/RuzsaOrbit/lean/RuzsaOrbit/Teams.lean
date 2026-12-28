import RuzsaOrbit.Cancellation

/-! Select independent affine actions. A common extra prime is handled
by pairing. Otherwise take a largest extra prime first. -/

noncomputable section
namespace RuzsaOrbit
open Finset Spread
open scoped Classical

variable {ι : Type} {m B l r t : ℕ} [NeZero m] {A : Finset (Z m)}
  {P : ι → Mask} {e : ι → ℕ} {g : ι → Aff m} {S : Finset ι}

/-- All action masks lie in U. The exceptional translation coordinate l
is common to the team and outside each mask. -/
def Team (A : Finset (Z m)) (B l r : ℕ) (U : Mask) : Prop :=
  ∃ L : Finset (Mask × Aff m), L.card = r ∧ Apart L Prod.fst ∧
    ∀ x ∈ L, Ready A B l x.1 x.2 ∧ x.1 ⊆ U

lemma empty_team (A : Finset (Z m)) (B l : ℕ) (U : Mask) : Team A B l 0 U :=
  ⟨∅,by simp,by simp [Apart],by simp⟩

lemma Team.add {U V W : Mask} {f : Aff m} (ht : Team A B l r U)
    (hf : Ready A B l V f) (hd : Disjoint V U) (hu : U ⊆ W) (hv : V ⊆ W) :
    Team A B l (r+1) W := by
  obtain ⟨L,hL,ha,hs⟩ := ht
  have hdis (x) (hx : x ∈ L) : Disjoint V x.1 := hd.mono_right (hs x hx).2
  have hn : (V,f) ∉ L := by
    intro h
    obtain ⟨p,hp,_⟩ := hf.key
    exact disjoint_left.mp (hdis _ h) hp hp
  refine ⟨insert (V,f) L,by rw [card_insert_of_notMem hn,hL],?_,?_⟩
  · intro x hx y hy hne
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact (hne rfl).elim
    · exact hdis _ hy
    · exact (hdis _ hx).symm
    exact ha _ hx _ hy hne
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨hf,hv⟩
  exact ⟨(hs _ hx).1,(hs _ hx).2.trans hu⟩

/-- Remove one or two indices and bound the size of the remainder. -/
lemma paired_team (hp : ∀ i ∈ S, Piece A B (P i) l (g i)) (ha : Apart S P)
    (hr : 2*r ≤ S.card) : Team A B l r (S.biUnion P) := by
  induction r generalizing S with
  | zero => exact empty_team _ _ _ _
  | succ r ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have h1 := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
    have h2 := card_erase_of_mem hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    let T := (S.erase i).erase j
    have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have ht : 2*r ≤ T.card := by unfold T; omega
    have recu := ih (S := T) (fun k hk => hp k (hsub hk))
      (fun x hx y hy => ha x (hsub hx) y (hsub hy)) ht
    obtain ⟨f,hf⟩ := (hp i hi).pair (hp j hj') (ha i hi j hj' hne.symm)
    apply recu.add hf
    · refine disjoint_left.mpr ?_
      intro p hv hu
      obtain ⟨k,hk,hkp⟩ := mem_biUnion.mp hu
      obtain ⟨hkj,hki⟩ := mem_erase.mp hk
      rcases mem_union.mp hv with h|h
      · exact disjoint_left.mp (ha k (hsub hk) i hi (mem_erase.mp hki).1) hkp h
      exact disjoint_left.mp (ha k (hsub hk) j hj' hkj) hkp h
    · intro p hp'
      obtain ⟨k,hk,hp''⟩ := mem_biUnion.mp hp'
      exact mem_biUnion.mpr ⟨k,hsub hk,hp''⟩
    exact union_subset (subset_biUnion_of_mem P hi) (subset_biUnion_of_mem P hj')

lemma apart_single (ha : Apart S P) (p : ℕ) : (S.filter fun i => p ∈ P i).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  obtain ⟨hj',hj''⟩ := mem_filter.mp hj
  by_contra hne
  exact disjoint_left.mp (ha i hi' j hj' hne) hi'' hj''

/-- At the maximum e i, no remaining e j can belong to P i. Only the
equal-e class and at most one other index have to be discarded. -/
lemma separate_team (hp : ∀ i ∈ S, Piece A B (P i) (e i) (g i)) (ha : Apart S P)
    (he : ∀ l, (S.filter fun i => e i = l).card ≤ t) (hr : (t+1)*r ≤ S.card) :
    Team A B 0 r (S.biUnion fun i => insert (e i) (P i)) := by
  induction r generalizing S with
  | zero => exact empty_team _ _ _ _
  | succ r ih =>
    rw [Nat.mul_succ] at hr
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image e (card_pos.mp (by omega))
    let D := (S.filter fun j => e j = e i) ∪ (S.filter fun j => e i ∈ P j)
    let T := S \ D
    have hD : D.card ≤ t+1 :=
      (card_union_le _ _).trans (Nat.add_le_add (he (e i)) (apart_single ha (e i)))
    have hsub : T ⊆ S := sdiff_subset
    have ht : (t+1)*r ≤ T.card := by
      have hc := card_le_card (show S ⊆ T ∪ D from fun j hj => by
        by_cases h : j ∈ D
        · exact mem_union_right _ h
        exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩))
      have := card_union_le T D
      omega
    have recu := ih (S := T) (fun k hk => hp k (hsub hk))
      (fun x hx y hy => ha x (hsub hx) y (hsub hy))
      (fun l => (card_le_card (filter_subset_filter _ hsub)).trans (he l)) ht
    apply recu.add (hp i hi).ready
    · apply disjoint_left.mpr
      intro p hv hu
      obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hu
      obtain ⟨hj',ho⟩ := mem_sdiff.mp hj
      have hne : e j ≠ e i := fun h => ho (mem_union_left _ (mem_filter.mpr ⟨hj',h⟩))
      have hno : e i ∉ P j := fun h => ho (mem_union_right _ (mem_filter.mpr ⟨hj',h⟩))
      rcases mem_insert.mp hv with rfl|hv
      · exact (mem_insert.mp hjp).elim hne.symm hno
      rcases mem_insert.mp hjp with rfl|hjp
      · exact (hmax j hj').not_gt ((hp i hi).low _ hv)
      exact disjoint_left.mp (ha i hi j hj' (fun h => hne (congrArg e h.symm))) hv hjp
    · intro p hp'
      obtain ⟨k,hk,hp''⟩ := mem_biUnion.mp hp'
      exact mem_biUnion.mpr ⟨k,hsub hk,hp''⟩
    exact subset_biUnion_of_mem (fun j => insert (e j) (P j)) hi

theorem team_exists (hp : ∀ i ∈ S, Piece A B (P i) (e i) (g i))
    (ha : Apart S P) (hr : (2*r+1)*r ≤ S.card) :
    ∃ l U, Team A B l r U := by
  by_cases h : ∀ l, (S.filter fun i => e i = l).card ≤ 2*r
  · exact ⟨0,_,separate_team hp ha h hr⟩
  push Not at h
  obtain ⟨l,hl⟩ := h
  let T := S.filter fun i => e i = l
  have hf (i) (hi : i ∈ T) : Piece A B (P i) l (g i) := by
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    rw [← he]
    exact hp _ hi'
  exact ⟨l,_,paired_team hf
    (fun i hi j hj => ha i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) hl.le⟩

end RuzsaOrbit

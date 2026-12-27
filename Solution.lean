/-
Copyright 2026 Hirofumi Nakano.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FinCases

/-!
# Nonexistence of a Pair of Orthogonal Latin Squares of Order 6 (Stinson 1984)
and the Sporadic Exception `(x, y, m) = (6, 3, 3)` of the Equipartite Oberwolfach Theorem

Self-contained formalization under Lean 4.36.0 + Mathlib (pure kernel-checked combinatorial proof).
-/

@[expose] public section

open scoped Finset BigOperators Matrix

namespace Stinson1984

/-- A transversal design `TD(4, 6)`: 36 blocks of size 4 across 4 groups of size 6 such that
every pair of points from distinct groups lies in a unique block. -/
structure TD46 where
  blk : Fin 36 → Fin 4 → Fin 6
  unique_pair : ∀ (g₁ g₂ : Fin 4), g₁ ≠ g₂ → ∀ (x₁ x₂ : Fin 6),
    ∃! b : Fin 36, blk b g₁ = x₁ ∧ blk b g₂ = x₂

abbrev Pt := Fin 4 × Fin 6
abbrev Blk := Fin 4 ⊕ Fin 36

namespace TD46

variable (T : TD46)

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hx : p x <;> simp [hx]
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- Incidence between a point `p : Pt` and a block `B : Blk` of the PBD `P`
(4 group-blocks of size 6 plus 36 transversal blocks of size 4). -/
def mem (p : Pt) : Blk → Prop
  | Sum.inl g => p.1 = g
  | Sum.inr b => T.blk b p.1 = p.2

instance (p : Pt) (B : Blk) : Decidable (T.mem p B) := by
  cases B with
  | inl g => exact inferInstanceAs (Decidable (p.1 = g))
  | inr b => exact inferInstanceAs (Decidable (T.blk b p.1 = p.2))

@[simp] lemma filter_mem_inl (s : Finset Pt) (g : Fin 4) :
    (s.filter fun p => T.mem p (Sum.inl g)) = s.filter (fun p => p.1 = g) := by
  ext p; rw [Finset.mem_filter, Finset.mem_filter]; rfl

@[simp] lemma filter_mem_inr (s : Finset Pt) (b : Fin 36) :
    (s.filter fun p => T.mem p (Sum.inr b)) = s.filter (fun p => T.blk b p.1 = p.2) := by
  ext p; rw [Finset.mem_filter, Finset.mem_filter]; rfl

/-- Every point lies in exactly 6 transversal blocks. -/
lemma card_transBlocks_through (p : Pt) :
    (Finset.univ.filter fun b : Fin 36 => T.blk b p.1 = p.2).card = 6 := by
  classical
  -- Pick another group `g' ≠ p.1`
  obtain ⟨g', hg'⟩ : ∃ g' : Fin 4, p.1 ≠ g' := by
    by_cases h : p.1 = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, h⟩
  let S := Finset.univ.filter fun b : Fin 36 => T.blk b p.1 = p.2
  have hbij : S.card = (Finset.univ : Finset (Fin 6)).card := by
    refine Finset.card_bij (fun b _ => T.blk b g') (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : T.blk b₁ p.1 = p.2 := (Finset.mem_filter.mp hb₁).2
      have h2 : T.blk b₂ p.1 = p.2 := (Finset.mem_filter.mp hb₂).2
      obtain ⟨b, -, huniq⟩ := T.unique_pair p.1 g' hg' p.2 (T.blk b₁ g')
      exact (huniq b₁ ⟨h1, rfl⟩).trans (huniq b₂ ⟨h2, heq.symm⟩).symm
    · intro x _
      obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := T.unique_pair p.1 g' hg' p.2 x
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1⟩, hb2⟩
  simpa using hbij

/-- Every point lies in exactly 7 blocks of the PBD `P`. -/
lemma card_blocks_through (p : Pt) :
    (Finset.univ.filter fun B : Blk => T.mem p B).card = 7 := by
  classical
  have hdisj : Disjoint
      ((Finset.univ.filter fun g : Fin 4 => p.1 = g).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun b : Fin 36 => T.blk b p.1 = p.2).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨g, -, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, -, h⟩
    exact Sum.inl_ne_inr h.symm
  have hunion : (Finset.univ.filter fun B : Blk => T.mem p B) =
      ((Finset.univ.filter fun g : Fin 4 => p.1 = g).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      ((Finset.univ.filter fun b : Fin 36 => T.blk b p.1 = p.2).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext B
    cases B with
    | inl g =>
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      simp [TD46.mem]
    | inr b =>
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      simp [TD46.mem]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    T.card_transBlocks_through p]
  have h1 : (Finset.univ.filter fun g : Fin 4 => p.1 = g) = {p.1} := by
    ext g; simp [eq_comm]
  rw [h1, Finset.card_singleton]

/-- Every pair of distinct points lies in a unique block of `P`. -/
lemma unique_block_pair {p q : Pt} (hpq : p ≠ q) :
    ∃! B : Blk, T.mem p B ∧ T.mem q B := by
  by_cases hg : p.1 = q.1
  · refine ⟨Sum.inl p.1, ⟨rfl, hg.symm⟩, ?_⟩
    rintro (g | b) ⟨hp, hq⟩
    · exact congrArg Sum.inl hp.symm
    · exfalso
      apply hpq
      exact Prod.ext hg (hp.symm.trans (by rw [hg]; exact hq))
  · obtain ⟨b, ⟨hb1, hb2⟩, huniq⟩ := T.unique_pair p.1 q.1 hg p.2 q.2
    refine ⟨Sum.inr b, ⟨hb1, hb2⟩, ?_⟩
    rintro (g | b') ⟨hp, hq⟩
    · exact absurd (hp.trans hq.symm) hg
    · exact congrArg Sum.inr (huniq b' ⟨hp, hq⟩)

/-- Every block of `P` has size 6 (group) or 4 (transversal block). -/
lemma card_block (B : Blk) :
    (Finset.univ.filter fun p : Pt => T.mem p B).card = match B with | Sum.inl _ => 6 | Sum.inr _ => 4 := by
  cases B with
  | inl g =>
    have h : (Finset.univ.filter fun p : Pt => p.1 = g).card = (Finset.univ : Finset (Fin 6)).card := by
      refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      · intro x _
        exact ⟨(g, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [filter_mem_inl]; exact h.trans (by simp)
  | inr b =>
    have h : (Finset.univ.filter fun p : Pt => T.blk b p.1 = p.2).card = (Finset.univ : Finset (Fin 4)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : T.blk b p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : T.blk b p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (h1.symm.trans (by rw [heq]; exact h2))
      · intro g _
        exact ⟨(g, T.blk b g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [filter_mem_inr]; exact h.trans (by simp)

/-- The 24 × 40 incidence matrix of `P` over `ZMod 2`. -/
def incMat : Matrix Pt Blk (ZMod 2) :=
  fun p B => if T.mem p B then 1 else 0

/-- Dot product of any two rows of `incMat` over `ZMod 2` is `1`. -/
lemma incMat_row_dot (p q : Pt) :
    ∑ B : Blk, T.incMat p B * T.incMat q B = 1 := by
  by_cases hpq : p = q
  · subst hpq
    have h : ∑ B : Blk, T.incMat p B * T.incMat p B =
        ((Finset.univ.filter fun B : Blk => T.mem p B).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hm : T.mem p B <;> simp [incMat, hm]
    rw [h, T.card_blocks_through p]
    decide
  · obtain ⟨B₀, hB₀, huniq⟩ := T.unique_block_pair hpq
    rw [Finset.sum_eq_single B₀]
    · simp [incMat, hB₀.1, hB₀.2]
    · intro B _ hne
      by_cases hp : T.mem p B
      · by_cases hq : T.mem q B
        · exact absurd (huniq B ⟨hp, hq⟩) hne
        · simp [incMat, hp, hq]
      · simp [incMat, hp]
    · intro h; exact absurd (Finset.mem_univ B₀) h

/-- An even subset `Y ⊆ Pt`: every block of `P` meets `Y` in an even number of points. -/
def IsEvenSubset (Y : Finset Pt) : Prop :=
  ∀ B : Blk, Even (Y.filter fun p => T.mem p B).card

/-- A subset `Y ⊆ Pt` is a union of an even number of groups (`∅`, union of 2 groups, or `univ`). -/
def IsEvenGroupUnion (Y : Finset Pt) : Prop :=
  ∃ S : Finset (Fin 4), Even S.card ∧ Y = Finset.univ.filter fun p : Pt => p.1 ∈ S

/-- **Stinson Lemma 1**: Every `TD(4, 6)` has an even subset `Y` that is not a union of an even
number of groups. -/
lemma exists_evenSubset_not_evenGroupUnion :
    ∃ Y : Finset Pt, T.IsEvenSubset Y ∧ ¬ IsEvenGroupUnion Y := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L : (Pt → ZMod 2) →ₗ[ZMod 2] (Blk → ZMod 2) := T.incMatᵀ.mulVecLin
  let Φ : (Blk → ZMod 2) →ₗ[ZMod 2] (Pt → ZMod 2) := T.incMat.mulVecLin
  -- `M.rank ≤ 20`:
  have hrank_le : T.incMat.rank ≤ 20 := by
    let p₀ : Pt := (0, 0)
    -- Functional `f : range L →ₗ ZMod 2` given by `u ↦ (Φ u) p₀`
    let f : LinearMap.range L →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj p₀).comp (Φ.comp (LinearMap.range L).subtype)
    -- Every element of `ker f` lies in `ker Φ`
    have hsub : (LinearMap.ker f).map (LinearMap.range L).subtype ≤ LinearMap.ker Φ := by
      rintro u ⟨⟨u', ⟨v, rfl⟩⟩, hf0, rfl⟩
      rw [LinearMap.mem_ker]
      ext q
      have hdot : ∀ r : Pt, Φ (L v) r = ∑ p : Pt, v p := by
        intro r
        change (T.incMat.mulVec (T.incMatᵀ.mulVec v)) r = ∑ p : Pt, v p
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ B : Blk, T.incMat r B * ∑ p : Pt, T.incMat p B * v p
            = ∑ B : Blk, ∑ p : Pt, v p * (T.incMat r B * T.incMat p B) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ p : Pt, v p * ∑ B : Blk, T.incMat r B * T.incMat p B := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
          _ = ∑ p : Pt, v p := by
              refine Finset.sum_congr rfl fun p _ => by rw [T.incMat_row_dot r p, mul_one]
      have h0 : Φ (L v) p₀ = 0 := by simpa [f] using hf0
      change Φ (L v) q = 0
      rw [hdot q, ← hdot p₀, h0]
    have hkerf_le : Module.finrank (ZMod 2) (LinearMap.ker f) ≤
        Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
      rw [← Submodule.finrank_map_subtype_eq]
      exact Submodule.finrank_mono hsub
    have hf_rn := LinearMap.finrank_range_add_finrank_ker f
    have hfr_le : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range f)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    have hΦ_rn := LinearMap.finrank_range_add_finrank_ker Φ
    have hBlk : Module.finrank (ZMod 2) (Blk → ZMod 2) = 40 := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one]
      decide
    have hL_rank : Module.finrank (ZMod 2) (LinearMap.range L) = T.incMat.rank := by
      exact Matrix.rank_transpose T.incMat
    have hΦ_rank : Module.finrank (ZMod 2) (LinearMap.range Φ) = T.incMat.rank := rfl
    omega
  -- Hence `finrank (ker L) ≥ 4`, so `|ker L| ≥ 16 > 8`
  have hkerL_ge : 4 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have hL_rn := LinearMap.finrank_range_add_finrank_ker L
    have hPt : Module.finrank (ZMod 2) (Pt → ZMod 2) = 24 := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one]
      decide
    have hL_rank : Module.finrank (ZMod 2) (LinearMap.range L) = T.incMat.rank := by
      exact Matrix.rank_transpose T.incMat
    omega
  have hcard_ker : 16 ≤ Fintype.card (LinearMap.ker L) := by
    let e := (Module.finBasis (ZMod 2) (LinearMap.ker L)).equivFun
    have hcard : Fintype.card (LinearMap.ker L) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hkerL_ge
  -- The set of indicator vectors of even group unions has cardinality ≤ 8
  let evenGroupVecs : Finset (Pt → ZMod 2) :=
    ((Finset.univ : Finset (Finset (Fin 4))).filter fun S => Even S.card).image
      (fun S p => if p.1 ∈ S then 1 else 0)
  have hcard_egv : evenGroupVecs.card ≤ 8 := by
    refine (Finset.card_image_le).trans ?_
    have h8 : ((Finset.univ : Finset (Finset (Fin 4))).filter fun S => Even S.card).card = 8 := by
      decide
    omega
  -- So there exists `v ∈ ker L` not in `evenGroupVecs`
  let kerFinset : Finset (Pt → ZMod 2) := Finset.univ.filter fun v => v ∈ LinearMap.ker L
  have hcard_kf : 16 ≤ kerFinset.card := by
    have heq : kerFinset.card = Fintype.card (LinearMap.ker L) := by
      rw [Fintype.card_subtype]
    omega
  have hnot_sub : ¬ kerFinset ⊆ evenGroupVecs := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv_ker, hv_not⟩ := Finset.not_subset.mp hnot_sub
  have hv_mem : v ∈ LinearMap.ker L := (Finset.mem_filter.mp hv_ker).2
  let Y : Finset Pt := Finset.univ.filter fun p => v p = 1
  refine ⟨Y, ?_, ?_⟩
  · intro B
    have hzero : (L v) B = 0 := congrFun hv_mem B
    have hsum : ((Y.filter fun p => T.mem p B).card : ZMod 2) = 0 := by
      rw [← hzero]
      change ((Y.filter fun p => T.mem p B).card : ZMod 2) = ∑ p : Pt, T.incMat p B * v p
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hvp : v p = 0 ∨ v p = 1 := by
        generalize v p = x; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hvp with h0 | h1
      · by_cases hm : T.mem p B <;> simp [incMat, h0, hm]
      · by_cases hm : T.mem p B <;> simp [incMat, h1, hm]
    have hdvd : 2 ∣ (Y.filter fun p => T.mem p B).card :=
      (ZMod.natCast_eq_zero_iff _ 2).mp hsum
    exact even_iff_two_dvd.mpr hdvd
  · rintro ⟨S, hSev, hYS⟩
    apply hv_not
    rw [Finset.mem_image]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSev⟩, ?_⟩
    funext p
    have hvp : v p = 0 ∨ v p = 1 := by
      generalize v p = x; fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    have hmem : p ∈ Y ↔ p.1 ∈ S := by
      rw [hYS]; simp
    have hmem' : v p = 1 ↔ p.1 ∈ S := by
      simpa [Y] using hmem
    by_cases hpS : p.1 ∈ S
    · simp [hpS, hmem'.mpr hpS]
    · rcases hvp with h0 | h1
      · simp [hpS, h0]
      · exact absurd (hmem'.mp h1) hpS

/-- The complement of an even subset is an even subset. -/
lemma isEvenSubset_compl {Y : Finset Pt} (hY : T.IsEvenSubset Y) :
    T.IsEvenSubset Yᶜ := by
  intro B
  have htot : (Y.filter fun p => T.mem p B).card + (Yᶜ.filter fun p => T.mem p B).card =
      (Finset.univ.filter fun p : Pt => T.mem p B).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; by_cases hp : p ∈ Y <;> simp [hp]
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hp2).1) (Finset.mem_filter.mp hp1).1
  have hB : Even (Finset.univ.filter fun p : Pt => T.mem p B).card := by
    rw [T.card_block B]
    cases B <;> [exact ⟨3, rfl⟩; exact ⟨2, rfl⟩]
  rcases hY B with ⟨a, ha⟩
  rcases hB with ⟨c, hc⟩
  exact ⟨c - a, by omega⟩

/-- The symmetric difference of two even subsets is an even subset. -/
lemma isEvenSubset_symmDiff {Y₁ Y₂ : Finset Pt}
    (h₁ : T.IsEvenSubset Y₁) (h₂ : T.IsEvenSubset Y₂) :
    T.IsEvenSubset (symmDiff Y₁ Y₂) := by
  intro B
  let A := Y₁.filter fun p => T.mem p B
  let C := Y₂.filter fun p => T.mem p B
  have hfilter : (symmDiff Y₁ Y₂).filter (fun p => T.mem p B) = symmDiff A C := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_symmDiff, A, C]
    tauto
  rw [hfilter]
  have hcard : (symmDiff A C).card + 2 * (A ∩ C).card = A.card + C.card := by
    have h1 : symmDiff A C = (A \ C) ∪ (C \ A) := rfl
    have hdisj : Disjoint (A \ C) (C \ A) := disjoint_sdiff_sdiff
    rw [h1, Finset.card_union_of_disjoint hdisj]
    have ha := Finset.card_sdiff_add_card_inter A C
    have hc := Finset.card_sdiff_add_card_inter C A
    rw [Finset.inter_comm] at hc
    omega
  have hleA : (A ∩ C).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hleC : (A ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
  rcases h₁ B with ⟨a, ha⟩
  rcases h₂ B with ⟨c, hc⟩
  change A.card = a + a at ha
  change C.card = c + c at hc
  exact ⟨a + c - (A ∩ C).card, by omega⟩

/-- Every union of two distinct groups is an even subset. -/
lemma isEvenSubset_twoGroups {g₁ g₂ : Fin 4} (hne : g₁ ≠ g₂) :
    T.IsEvenSubset (Finset.univ.filter fun p : Pt => p.1 = g₁ ∨ p.1 = g₂) := by
  intro B
  cases B with
  | inl g =>
    by_cases h1 : g = g₁ ∨ g = g₂
    · have heq : ((Finset.univ.filter fun p : Pt => p.1 = g₁ ∨ p.1 = g₂).filter
          fun p => T.mem p (Sum.inl g)) = Finset.univ.filter (fun p : Pt => T.mem p (Sum.inl g)) := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, TD46.mem]
        exact ⟨And.right, fun hp => ⟨hp.symm ▸ h1, hp⟩⟩
      rw [heq, T.card_block (Sum.inl g)]; exact ⟨3, rfl⟩
    · have heq : ((Finset.univ.filter fun p : Pt => p.1 = g₁ ∨ p.1 = g₂).filter
          fun p => T.mem p (Sum.inl g)) = ∅ := by
        ext p
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, TD46.mem, Finset.notMem_empty, iff_false, not_and]
        intro hor hp; exact h1 (hp ▸ hor)
      rw [heq]; decide
  | inr b =>
    have heq : ((Finset.univ.filter fun p : Pt => p.1 = g₁ ∨ p.1 = g₂).filter
        fun p => T.mem p (Sum.inr b)) = {(g₁, T.blk b g₁), (g₂, T.blk b g₂)} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, TD46.mem]
      constructor
      · rintro ⟨h1 | h2, hb⟩
        · left; exact Prod.ext h1 (hb.symm.trans (by rw [h1]))
        · right; exact Prod.ext h2 (hb.symm.trans (by rw [h2]))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr rfl, rfl⟩
    rw [heq, Finset.card_pair]
    · decide
    · intro h; exact hne (congrArg Prod.fst h)

/-- **Stinson Lemma 2 (Double Counting)**: for any even subset `Y` of cardinality `m`:
- `m` is even,
- `8 * (b₄ + 3 * b₆) + 8 * m = m * m`,
where `b₄, b₆` are the numbers of blocks of `P` meeting `Y` in `4` and `6` points. -/
lemma evenSubset_double_counting {Y : Finset Pt} (hY : T.IsEvenSubset Y) :
    Even Y.card ∧
    8 * ((Finset.univ.filter fun B : Blk => (Y.filter fun p => T.mem p B).card = 4).card +
      3 * (Finset.univ.filter fun B : Blk => (Y.filter fun p => T.mem p B).card = 6).card) +
      8 * Y.card = Y.card * Y.card := by
  classical
  -- First, `Y.card` is the sum of the 4 even group intersections.
  have hY_even : Even Y.card := by
    have hsum : Y.card = ∑ g : Fin 4, (Y.filter fun p => T.mem p (Sum.inl g)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; rw [Finset.mem_biUnion]
        exact ⟨fun hp => ⟨p.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩,
          fun ⟨_, _, hp⟩ => (Finset.mem_filter.mp hp).1⟩
      · intro g₁ _ g₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hsum]
    exact Finset.even_sum _ fun g _ => hY (Sum.inl g)
  -- For every block `B`, `k(B) = |Y ∩ B| ∈ {0, 2, 4, 6}`.
  let k : Blk → ℕ := fun B => (Y.filter fun p => T.mem p B).card
  have hk_vals : ∀ B : Blk, k B = 0 ∨ k B = 2 ∨ k B = 4 ∨ k B = 6 := by
    intro B
    have hle : k B ≤ 6 := by
      have hsub : Y.filter (fun p => T.mem p B) ⊆ Finset.univ.filter (fun p => T.mem p B) :=
        Finset.filter_subset_filter _ (Finset.subset_univ Y)
      have hc := Finset.card_le_card hsub
      rw [T.card_block B] at hc
      change k B ≤ _ at hc
      cases B <;> dsimp at hc <;> omega
    rcases hY B with ⟨r, hr⟩
    change k B = r + r at hr
    omega
  -- Sum 1: `∑ B, k B = 7 * Y.card`
  have hsum1 : ∑ B : Blk, k B = 7 * Y.card := by
    calc ∑ B : Blk, k B
        = ∑ B : Blk, ∑ p ∈ Y, if T.mem p B then 1 else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          simp only [k]; rw [Finset.card_filter]
      _ = ∑ p ∈ Y, ∑ B : Blk, if T.mem p B then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ Y, (Finset.univ.filter fun B : Blk => T.mem p B).card := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ _p ∈ Y, 7 := Finset.sum_congr rfl fun p _ => T.card_blocks_through p
      _ = 7 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Sum 2: `∑ B, k B * (k B - 1) = Y.card * (Y.card - 1)`
  have hsum2 : ∑ B : Blk, k B * (k B - 1) = Y.card * (Y.card - 1) := by
    have hleft : ∑ B : Blk, k B * (k B - 1) =
        ∑ B : Blk, (Y.offDiag.filter fun pq => T.mem pq.1 B ∧ T.mem pq.2 B).card := by
      refine Finset.sum_congr rfl fun B _ => ?_
      have heq : Y.offDiag.filter (fun pq => T.mem pq.1 B ∧ T.mem pq.2 B) =
          (Y.filter fun p => T.mem p B).offDiag := by
        ext ⟨p, q⟩
        rw [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_offDiag,
          Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun ⟨⟨hp, hq, hne⟩, h1, h2⟩ => ⟨⟨hp, h1⟩, ⟨hq, h2⟩, hne⟩,
          fun ⟨⟨hp, h1⟩, ⟨hq, h2⟩, hne⟩ => ⟨⟨hp, hq, hne⟩, h1, h2⟩⟩
      rw [heq, Finset.offDiag_card]
      exact Nat.mul_sub_one (k B) (k B)
    rw [hleft]
    calc ∑ B : Blk, (Y.offDiag.filter fun pq => T.mem pq.1 B ∧ T.mem pq.2 B).card
        = ∑ B : Blk, ∑ pq ∈ Y.offDiag, if T.mem pq.1 B ∧ T.mem pq.2 B then 1 else 0 := by
          refine Finset.sum_congr rfl fun B _ => by rw [Finset.card_filter]
      _ = ∑ pq ∈ Y.offDiag, ∑ B : Blk, if T.mem pq.1 B ∧ T.mem pq.2 B then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ _pq ∈ Y.offDiag, 1 := by
          refine Finset.sum_congr rfl fun pq hpq => ?_
          have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
          obtain ⟨B₀, hB₀, huniq⟩ := T.unique_block_pair hne
          rw [Finset.sum_eq_single B₀]
          · simp [hB₀]
          · intro B _ hBne
            by_cases h : T.mem pq.1 B ∧ T.mem pq.2 B
            · exact absurd (huniq B h) hBne
            · simp [h]
          · intro h; exact absurd (Finset.mem_univ B₀) h
      _ = Y.offDiag.card := by simp
      _ = Y.card * (Y.card - 1) := by
          rw [Finset.offDiag_card]
          exact (Nat.mul_sub_one Y.card Y.card).symm
  -- Pointwise identity: `k B * (k B - 1) = k B + 8 * (if k B = 4 then 1 else 0) + 24 * (if k B = 6 then 1 else 0)`
  have hpt : ∀ B : Blk,
      k B * (k B - 1) =
        k B + 8 * (if k B = 4 then 1 else 0) + 24 * (if k B = 6 then 1 else 0) := by
    intro B
    rcases hk_vals B with h | h | h | h <;> simp [h]
  have hsum_pt : ∑ B : Blk, k B * (k B - 1) =
      ∑ B : Blk, k B +
      8 * (Finset.univ.filter fun B : Blk => k B = 4).card +
      24 * (Finset.univ.filter fun B : Blk => k B = 6).card := by
    calc ∑ B : Blk, k B * (k B - 1)
        = ∑ B : Blk, (k B + 8 * (if k B = 4 then 1 else 0) + 24 * (if k B = 6 then 1 else 0)) :=
          Finset.sum_congr rfl fun B _ => hpt B
      _ = ∑ B : Blk, k B + ∑ B : Blk, 8 * (if k B = 4 then 1 else 0) +
          ∑ B : Blk, 24 * (if k B = 6 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ∑ B : Blk, k B +
          8 * (Finset.univ.filter fun B : Blk => k B = 4).card +
          24 * (Finset.univ.filter fun B : Blk => k B = 6).card := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.card_filter, Finset.card_filter]
  rw [hsum1, hsum2] at hsum_pt
  refine ⟨hY_even, ?_⟩
  have hsq : Y.card * (Y.card - 1) + Y.card = Y.card * Y.card := by
    cases h : Y.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  dsimp only [k] at hsum_pt
  omega

/-- Any nonempty even subset of size ≤ 12 has size 8 or 12. -/
lemma evenSubset_card_eq_eight_or_twelve {Y : Finset Pt} (hY : T.IsEvenSubset Y)
    (hne : Y.Nonempty) (hle : Y.card ≤ 12) : Y.card = 8 ∨ Y.card = 12 := by
  obtain ⟨⟨r, hr⟩, heq⟩ := T.evenSubset_double_counting hY
  have hpos : 0 < Y.card := hne.card_pos
  have hle8 : 8 * Y.card ≤ Y.card * Y.card := by omega
  have hge8 : 8 ≤ Y.card := by
    by_contra hlt
    push Not at hlt
    have : Y.card * Y.card < 8 * Y.card := Nat.mul_lt_mul_of_pos_right hlt hpos
    omega
  have h10 : Y.card ≠ 10 := fun h => by rw [h] at heq; omega
  omega

/-- Every block meets an even subset of size 8 in at most 2 points (so in 0 or 2 points). -/
lemma evenSubset_eight_inter_le_two {Y : Finset Pt} (hY : T.IsEvenSubset Y)
    (h8 : Y.card = 8) (B : Blk) : (Y.filter fun p => T.mem p B).card ≤ 2 := by
  obtain ⟨_, heq⟩ := T.evenSubset_double_counting hY
  rw [h8] at heq
  have hb4 : (Finset.univ.filter fun B' : Blk => (Y.filter fun p => T.mem p B').card = 4).card = 0 := by
    omega
  have hb6 : (Finset.univ.filter fun B' : Blk => (Y.filter fun p => T.mem p B').card = 6).card = 0 := by
    omega
  have hne4 : (Y.filter fun p => T.mem p B).card ≠ 4 := fun h => by
    have : B ∈ Finset.univ.filter fun B' : Blk => (Y.filter fun p => T.mem p B').card = 4 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ B, h⟩
    have := Finset.card_pos.mpr ⟨B, this⟩
    omega
  have hne6 : (Y.filter fun p => T.mem p B).card ≠ 6 := fun h => by
    have : B ∈ Finset.univ.filter fun B' : Blk => (Y.filter fun p => T.mem p B').card = 6 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ B, h⟩
    have := Finset.card_pos.mpr ⟨B, this⟩
    omega
  have hle6 : (Y.filter fun p => T.mem p B).card ≤ 6 := by
    have hsub := Finset.filter_subset_filter (fun p => T.mem p B) (Finset.subset_univ Y)
    have hc := Finset.card_le_card hsub
    rw [T.card_block B] at hc
    cases B <;> dsimp at hc <;> omega
  rcases hY B with ⟨r, hr⟩
  omega

/-- In an even subset of size 8, every group meets `Y` in exactly 2 points. -/
lemma evenSubset_eight_group_card {Y : Finset Pt} (hY : T.IsEvenSubset Y)
    (h8 : Y.card = 8) (g : Fin 4) : (Y.filter fun p => p.1 = g).card = 2 := by
  have hle : ∀ g' : Fin 4, (Y.filter fun p => p.1 = g').card ≤ 2 :=
    fun g' => by simpa only [filter_mem_inl] using T.evenSubset_eight_inter_le_two hY h8 (Sum.inl g')
  have hsum : ∑ g' : Fin 4, (Y.filter fun p => p.1 = g').card = 8 := by
    rw [← h8, ← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  rw [Fin.sum_univ_four] at hsum
  have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases hg with rfl | rfl | rfl | rfl <;> omega

/-! ### Stinson Lemmas 3 & 4: No Even Subset of Size 8 -/

section NoSizeEight

/-- The unique transversal block containing two points from distinct groups. -/
noncomputable def blockOf (p q : Pt) (h : p.1 ≠ q.1) : Fin 36 :=
  (T.unique_pair p.1 q.1 h p.2 q.2).choose

lemma blockOf_mem_left (p q : Pt) (h : p.1 ≠ q.1) :
    T.blk (T.blockOf p q h) p.1 = p.2 :=
  (T.unique_pair p.1 q.1 h p.2 q.2).choose_spec.1.1

lemma blockOf_mem_right (p q : Pt) (h : p.1 ≠ q.1) :
    T.blk (T.blockOf p q h) q.1 = q.2 :=
  (T.unique_pair p.1 q.1 h p.2 q.2).choose_spec.1.2

lemma blockOf_unique {p q : Pt} (h : p.1 ≠ q.1) {b : Fin 36}
    (hp : T.blk b p.1 = p.2) (hq : T.blk b q.1 = q.2) :
    b = T.blockOf p q h :=
  (T.unique_pair p.1 q.1 h p.2 q.2).choose_spec.2 b ⟨hp, hq⟩

/-- Two points `p, q ∉ Y` from distinct groups are adjacent in Stinson's graph `H` iff the unique
transversal block containing them meets `Y` (necessarily in 2 points). -/
def hAdj (Y : Finset Pt) (p q : Pt) : Prop :=
  p ∉ Y ∧ q ∉ Y ∧ ∃ b : Fin 36,
    T.blk b p.1 = p.2 ∧ T.blk b q.1 = q.2 ∧ p.1 ≠ q.1 ∧
    (Y.filter fun r => T.mem r (Sum.inr b)).card = 2

lemma hAdj_symm {Y : Finset Pt} {p q : Pt} (h : T.hAdj Y p q) : T.hAdj Y q p := by
  rcases h with ⟨hp, hq, b, hbp, hbq, hne, hc⟩
  exact ⟨hq, hp, b, hbq, hbp, hne.symm, hc⟩

/-- **Stinson Lemma 3(2)**: Given an even subset `Y` of size 8, every `p ∉ Y` and every group
`g ≠ p.1` has a unique `H`-neighbor `q ∉ Y` with `q.1 = g`. -/
lemma existsUnique_hAdj_in_group {Y : Finset Pt} (hY : T.IsEvenSubset Y) (h8 : Y.card = 8)
    {p : Pt} (hp : p ∉ Y) {g : Fin 4} (hg : g ≠ p.1) :
    ∃! x : Fin 6, T.hAdj Y p (g, x) := by
  classical
  -- For any `b` through `p`, the subset `Y_b = {g' | (g', T.blk b g') ∈ Y}` has size 0 or 2,
  -- and cannot contain `p.1` (since `p ∉ Y`).
  let B_p : Finset (Fin 36) := Finset.univ.filter fun b => T.blk b p.1 = p.2
  let Yb (b : Fin 36) : Finset (Fin 4) := Finset.univ.filter fun g' => (g', T.blk b g') ∈ Y
  have hYb_card : ∀ b ∈ B_p, (Yb b).card = (Y.filter fun r => T.mem r (Sum.inr b)).card := by
    intro b _
    refine Finset.card_bij (fun g' _ => (g', T.blk b g')) ?_ ?_ ?_
    · intro g' hg'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg').2, rfl⟩
    · intro g₁ _ g₂ _ heq; exact congrArg Prod.fst heq
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrY, hrb⟩
      refine ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl hrb⟩
      exact (Prod.ext rfl hrb.symm : r = (r.1, T.blk b r.1)) ▸ hrY
  have hYb_02 : ∀ b ∈ B_p, (Yb b).card = 0 ∨ (Yb b).card = 2 := by
    intro b hb
    rw [hYb_card b hb]
    have hle := T.evenSubset_eight_inter_le_two hY h8 (Sum.inr b)
    rcases hY (Sum.inr b) with ⟨r, hr⟩
    omega
  have hp1_notMem : ∀ b ∈ B_p, p.1 ∉ Yb b := by
    intro b hb hmem
    have hbp : T.blk b p.1 = p.2 := (Finset.mem_filter.mp hb).2
    have hYmem : (p.1, T.blk b p.1) ∈ Y := (Finset.mem_filter.mp hmem).2
    rw [hbp] at hYmem
    exact hp hYmem
  -- For each `g' ≠ p.1`, exactly 2 blocks in `B_p` have `g' ∈ Yb b`.
  have hcount_g' : ∀ g' : Fin 4, g' ≠ p.1 →
      (B_p.filter fun b => g' ∈ Yb b).card = 2 := by
    intro g' hg'
    have hbij : (B_p.filter fun b => g' ∈ Yb b).card = (Y.filter fun r => r.1 = g').card := by
      refine Finset.card_bij (fun b _ => (g', T.blk b g')) ?_ ?_ ?_
      · intro b hb
        have hmem := (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).2, rfl⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 : T.blk b₁ p.1 = p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
        have h2 : T.blk b₂ p.1 = p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).2
        have hg_eq : T.blk b₁ g' = T.blk b₂ g' := congrArg Prod.snd heq
        obtain ⟨b, -, huniq⟩ := T.unique_pair p.1 g' hg'.symm p.2 (T.blk b₁ g')
        exact (huniq b₁ ⟨h1, rfl⟩).trans (huniq b₂ ⟨h2, hg_eq.symm⟩).symm
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrY, hrg'⟩
        obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := T.unique_pair p.1 g' hg'.symm p.2 r.2
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Prod.ext hrg'.symm hb2⟩
        rw [hb2]; exact (Prod.ext hrg'.symm rfl : (g', r.2) = r) ▸ hrY
    rw [hbij, T.evenSubset_eight_group_card hY h8 g']
  -- Total incidences `∑ b ∈ B_p, (Yb b).card = 6`, so exactly 3 blocks in `B_p` have `(Yb b).card = 2`.
  let B2 : Finset (Fin 36) := B_p.filter fun b => (Yb b).card = 2
  have hsum_Yb : ∑ b ∈ B_p, (Yb b).card = 6 := by
    calc ∑ b ∈ B_p, (Yb b).card
        = ∑ b ∈ B_p, ∑ g' : Fin 4, if g' ∈ Yb b then 1 else 0 := by
          refine Finset.sum_congr rfl fun b _ => by simp
      _ = ∑ g' : Fin 4, ∑ b ∈ B_p, if g' ∈ Yb b then 1 else 0 := Finset.sum_comm
      _ = ∑ g' : Fin 4, (B_p.filter fun b => g' ∈ Yb b).card := by
          refine Finset.sum_congr rfl fun g' _ => by rw [Finset.card_filter]
      _ = ∑ g' ∈ Finset.univ.erase p.1, (B_p.filter fun b => g' ∈ Yb b).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
          have h0 : (B_p.filter fun b => p.1 ∈ Yb b).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun b hb => hp1_notMem b hb
          omega
      _ = ∑ _g' ∈ Finset.univ.erase p.1, 2 := by
          refine Finset.sum_congr rfl fun g' hg' => hcount_g' g' (Finset.ne_of_mem_erase hg')
      _ = 6 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p.1),
            Finset.card_univ, Fintype.card_fin]
          decide
  have hB2_card : B2.card = 3 := by
    have h2 : ∑ b ∈ B_p, (Yb b).card = 2 * B2.card := by
      calc ∑ b ∈ B_p, (Yb b).card
          = ∑ b ∈ B_p, if (Yb b).card = 2 then 2 else 0 := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rcases hYb_02 b hb with h0 | h2
            · simp [h0]
            · simp [h2]
        _ = 2 * B2.card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_comm]
    omega
  -- Among the 3 blocks in `B2`, exactly 2 have `g ∈ Yb b`, so exactly 1 has `g ∉ Yb b`!
  have hB2_g : (B2.filter fun b => g ∈ Yb b).card = 2 := by
    have heq : B2.filter (fun b => g ∈ Yb b) = B_p.filter (fun b => g ∈ Yb b) := by
      ext b
      simp only [Finset.mem_filter, B2]
      constructor
      · rintro ⟨⟨hb, _⟩, hg'⟩; exact ⟨hb, hg'⟩
      · rintro ⟨hb, hg'⟩
        refine ⟨⟨hb, ?_⟩, hg'⟩
        rcases hYb_02 b hb with h0 | h2
        · exfalso; exact Finset.card_ne_zero_of_mem hg' h0
        · exact h2
    rw [heq, hcount_g' g hg]
  have hB2_notg : (B2.filter fun b => g ∉ Yb b).card = 1 := by
    have h := card_filter_add_not (s := B2) (p := fun b => g ∈ Yb b)
    omega
  obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hB2_notg
  have hb₀_mem : b₀ ∈ B2.filter (fun b => g ∉ Yb b) := by rw [hb₀_eq]; simp
  rcases Finset.mem_filter.mp hb₀_mem with ⟨hb₀_B2, hb₀_notg⟩
  rcases Finset.mem_filter.mp hb₀_B2 with ⟨hb₀_Bp, hb₀_c2⟩
  have hb₀_p : T.blk b₀ p.1 = p.2 := (Finset.mem_filter.mp hb₀_Bp).2
  have hnotY : (g, T.blk b₀ g) ∉ Y := fun h =>
    hb₀_notg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, h⟩)
  refine ⟨T.blk b₀ g, ⟨hp, hnotY, b₀, hb₀_p, rfl, hg.symm, (hYb_card b₀ hb₀_Bp).symm.trans hb₀_c2⟩, ?_⟩
  intro x ⟨_, hxnotY, b, hbp, hbx, _, hbc2⟩
  have hb_Bp : b ∈ B_p := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbp⟩
  have hb_B2 : b ∈ B2 := Finset.mem_filter.mpr ⟨hb_Bp, (hYb_card b hb_Bp).trans hbc2⟩
  have hb_notg : g ∉ Yb b := fun h => by
    have hYmem : (g, T.blk b g) ∈ Y := (Finset.mem_filter.mp h).2
    rw [hbx] at hYmem
    exact hxnotY hYmem
  have hb_mem : b ∈ B2.filter (fun b => g ∉ Yb b) := Finset.mem_filter.mpr ⟨hb_B2, hb_notg⟩
  rw [hb₀_eq, Finset.mem_singleton] at hb_mem
  exact hbx.symm.trans (by rw [hb_mem])

/-- **Stinson Lemma 3(1)**: The graph `H` on `Pt \ Y` is triangle-free. -/
lemma hAdj_triangle_free {Y : Finset Pt} (hY : T.IsEvenSubset Y) (h8 : Y.card = 8)
    {p q r : Pt} (hpq : T.hAdj Y p q) (hpr : T.hAdj Y p r) (hqr : T.hAdj Y q r) : False := by
  rcases hpq with ⟨hp, hq, b₁, hb1p, hb1q, hpq_g, hb1c⟩
  rcases hpr with ⟨_, hr, b₂, hb2p, hb2r, hpr_g, hb2c⟩
  rcases hqr with ⟨_, _, b₃, hb3q, hb3r, hqr_g, hb3c⟩
  -- Pick the unique 4th group `g₄ ∉ {p.1, q.1, r.1}`
  obtain ⟨g₄, hgp, hgq, hgr⟩ : ∃ g₄ : Fin 4, g₄ ≠ p.1 ∧ g₄ ≠ q.1 ∧ g₄ ≠ r.1 := by
    generalize hp1 : p.1 = a, hq1 : q.1 = b, hr1 : r.1 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  -- Helper: if `b` has `|Y ∩ b| = 2` and two distinct groups `g₁, g₂` are NOT in `Y`,
  -- then the remaining two groups (in particular `g₄`) MUST be in `Y`!
  have hmem_g4 : ∀ (b : Fin 36) (u v : Pt),
      u ∉ Y → v ∉ Y → T.blk b u.1 = u.2 → T.blk b v.1 = v.2 →
      u.1 ≠ v.1 → g₄ ≠ u.1 → g₄ ≠ v.1 →
      (Y.filter fun z => T.mem z (Sum.inr b)).card = 2 → (g₄, T.blk b g₄) ∈ Y := by
    intro b u v hu hv hbu hbv huv hgu hgv hc
    by_contra hnot
    let S := (Finset.univ : Finset (Fin 4)).filter fun g' => (g', T.blk b g') ∈ Y
    have hScard : S.card = 2 := by
      have hbij : S.card = (Y.filter fun z => T.mem z (Sum.inr b)).card := by
        refine Finset.card_bij (fun g' _ => (g', T.blk b g')) ?_ ?_ ?_
        · intro g' hg'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg').2, rfl⟩
        · intro a _ c _ h; exact congrArg Prod.fst h
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzY, hzb⟩
          exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY⟩,
            Prod.ext rfl hzb⟩
      omega
    have hsub : S ⊆ Finset.univ \ {u.1, v.1, g₄} := by
      intro g' hg'
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hY' : (g', T.blk b g') ∈ Y := (Finset.mem_filter.mp hg').2
      rintro (rfl | rfl | rfl)
      · rw [hbu] at hY'; exact hu hY'
      · rw [hbv] at hY'; exact hv hY'
      · exact hnot hY'
    have h3 : ({u.1, v.1, g₄} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hgv.symm]
      simp [huv, hgu.symm]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3] at hle
    omega
  have hy1 : (g₄, T.blk b₁ g₄) ∈ Y := hmem_g4 b₁ p q hp hq hb1p hb1q hpq_g hgp hgq hb1c
  have hy2 : (g₄, T.blk b₂ g₄) ∈ Y := hmem_g4 b₂ p r hp hr hb2p hb2r hpr_g hgp hgr hb2c
  have hy3 : (g₄, T.blk b₃ g₄) ∈ Y := hmem_g4 b₃ q r hq hr hb3q hb3r hqr_g hgq hgr hb3c
  -- `b₁ ≠ b₂`, `b₁ ≠ b₃`, `b₂ ≠ b₃` since `p, q, r ∉ Y` and each block has 2 points in `Y`.
  have hb12 : T.blk b₁ g₄ ≠ T.blk b₂ g₄ := by
    intro heq
    have hb_eq : b₁ = b₂ := by
      obtain ⟨b, -, huniq⟩ := T.unique_pair p.1 g₄ hgp.symm p.2 (T.blk b₁ g₄)
      exact (huniq b₁ ⟨hb1p, rfl⟩).trans (huniq b₂ ⟨hb2p, heq.symm⟩).symm
    subst hb_eq
    -- Then `p, q, r` are 3 distinct points of `b₁` outside `Y`, contradicting `|Y ∩ b₁| = 2`!
    have hle := hmem_g4 b₁ p q hp hq hb1p hb1q hpq_g hgp hgq hb1c
    -- Actually, `b₁` has 4 points: `p, q, r` are 3 of them (all ∉ Y), so at most 1 in `Y`!
    let S := (Finset.univ : Finset (Fin 4)).filter fun g' => (g', T.blk b₁ g') ∈ Y
    have hsub : S ⊆ {g₄} := by
      intro g' hg'
      rw [Finset.mem_singleton]
      have hY' : (g', T.blk b₁ g') ∈ Y := (Finset.mem_filter.mp hg').2
      have hne_p : g' ≠ p.1 := fun h => hp (by convert hY' using 1; exact Prod.ext h.symm (by rw [h, hb1p]))
      have hne_q : g' ≠ q.1 := fun h => hq (by convert hY' using 1; exact Prod.ext h.symm (by rw [h, hb1q]))
      have hne_r : g' ≠ r.1 := fun h => hr (by convert hY' using 1; exact Prod.ext h.symm (by rw [h, hb2r]))
      omega
    have hScard : S.card = 2 := by
      have hbij : S.card = (Y.filter fun z => T.mem z (Sum.inr b₁)).card := by
        refine Finset.card_bij (fun g' _ => (g', T.blk b₁ g')) ?_ ?_ ?_
        · intro g' hg'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg').2, rfl⟩
        · intro a _ c _ h; exact congrArg Prod.fst h
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzY, hzb⟩
          exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY⟩,
            Prod.ext rfl hzb⟩
      omega
    have := Finset.card_le_card hsub
    simp at this
    omega
  -- Since `|Y ∩ G_{g₄}| = 2`, `(g₄, T.blk b₃ g₄)` must equal `(g₄, T.blk b₁ g₄)` or `(g₄, T.blk b₂ g₄)`.
  have hY4_card : (Y.filter fun z => z.1 = g₄).card = 2 :=
    T.evenSubset_eight_group_card hY h8 g₄
  have hpair_sub : ({(g₄, T.blk b₁ g₄), (g₄, T.blk b₂ g₄)} : Finset Pt) =
      Y.filter fun z => z.1 = g₄ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨hy1, rfl⟩
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨hy2, rfl⟩
    · rw [hY4_card, Finset.card_pair]
      intro h; exact hb12 (congrArg Prod.snd h)
  have hy3_mem : (g₄, T.blk b₃ g₄) ∈ ({(g₄, T.blk b₁ g₄), (g₄, T.blk b₂ g₄)} : Finset Pt) := by
    rw [hpair_sub]; exact Finset.mem_filter.mpr ⟨hy3, rfl⟩
  have hdisjoint_block : ∀ (b : Fin 36),
      T.blk b p.1 = p.2 → T.blk b q.1 = q.2 → T.blk b r.1 = r.2 →
      (Y.filter fun z => T.mem z (Sum.inr b)).card = 2 → False := by
    intro b hbp hbq hbr hbc
    let S := (Finset.univ : Finset (Fin 4)).filter fun g' => (g', T.blk b g') ∈ Y
    have hsub : S ⊆ {g₄} := by
      intro g' hg'
      rw [Finset.mem_singleton]
      have hY' : (g', T.blk b g') ∈ Y := (Finset.mem_filter.mp hg').2
      have hne_p : g' ≠ p.1 := fun h => hp (by convert hY' using 1; exact Prod.ext h.symm (by rw [h, hbp]))
      have hne_q : g' ≠ q.1 := fun h => hq (by convert hY' using 1; exact Prod.ext h.symm (by rw [h, hbq]))
      have hne_r : g' ≠ r.1 := fun h => hr (by convert hY' using 1; exact Prod.ext h.symm (by rw [h, hbr]))
      omega
    have hScard : S.card = 2 := by
      have hbij : S.card = (Y.filter fun z => T.mem z (Sum.inr b)).card := by
        refine Finset.card_bij (fun g' _ => (g', T.blk b g')) ?_ ?_ ?_
        · intro g' hg'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg').2, rfl⟩
        · intro a _ c _ h; exact congrArg Prod.fst h
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzY, hzb⟩
          exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY⟩,
            Prod.ext rfl hzb⟩
      omega
    have := Finset.card_le_card hsub
    simp at this
    omega
  rcases Finset.mem_insert.mp hy3_mem with h31 | h32
  · have heq : T.blk b₃ g₄ = T.blk b₁ g₄ := congrArg Prod.snd h31
    have hb_eq : b₃ = b₁ := by
      obtain ⟨b, -, huniq⟩ := T.unique_pair q.1 g₄ hgq.symm q.2 (T.blk b₁ g₄)
      exact (huniq b₃ ⟨hb3q, heq⟩).trans (huniq b₁ ⟨hb1q, rfl⟩).symm
    subst hb_eq
    exact hdisjoint_block b₃ hb1p hb3q hb3r hb3c
  · have heq : T.blk b₃ g₄ = T.blk b₂ g₄ := congrArg Prod.snd (Finset.mem_singleton.mp h32)
    have hb_eq : b₃ = b₂ := by
      obtain ⟨b, -, huniq⟩ := T.unique_pair r.1 g₄ hgr.symm r.2 (T.blk b₂ g₄)
      exact (huniq b₃ ⟨hb3r, heq⟩).trans (huniq b₂ ⟨hb2r, rfl⟩).symm
    subst hb_eq
    exact hdisjoint_block b₃ hb2p hb3q hb3r hb3c

/-- Helper: if `p, q ∉ Y` from distinct groups are NOT adjacent in `H`, then the unique block
`b` containing `p, q` is completely disjoint from `Y` (`|Y ∩ b| = 0`). -/
lemma block_disjoint_Y_of_not_hAdj {Y : Finset Pt} (hY : T.IsEvenSubset Y) (h8 : Y.card = 8)
    {p q : Pt} (hp : p ∉ Y) (hq : q ∉ Y) (hg : p.1 ≠ q.1) (hnot : ¬ T.hAdj Y p q)
    {b : Fin 36} (hbp : T.blk b p.1 = p.2) (hbq : T.blk b q.1 = q.2) (g' : Fin 4) :
    (g', T.blk b g') ∉ Y := by
  have hc0 : (Y.filter fun z => T.mem z (Sum.inr b)).card = 0 := by
    have hle := T.evenSubset_eight_inter_le_two hY h8 (Sum.inr b)
    rcases hY (Sum.inr b) with ⟨r, hr⟩
    have hne2 : (Y.filter fun z => T.mem z (Sum.inr b)).card ≠ 2 := fun h2 =>
      hnot ⟨hp, hq, b, hbp, hbq, hg, h2⟩
    omega
  intro hmem
  have : (g', T.blk b g') ∈ Y.filter fun z => T.mem z (Sum.inr b) :=
    Finset.mem_filter.mpr ⟨hmem, rfl⟩
  have := Finset.card_pos.mpr ⟨_, this⟩
  omega

/-- **Stinson Property (A)**: For any `p₀ ∉ Y` in group `0`, its three `H`-neighbors
`q₁ ∈ G₁, q₂ ∈ G₂, q₃ ∈ G₃` cannot all lie in a single transversal block `b`. -/
lemma property_A {Y : Finset Pt} (hY : T.IsEvenSubset Y) (h8 : Y.card = 8)
    {x₀ : Fin 6} (hx₀ : ((0 : Fin 4), x₀) ∉ Y)
    {q₁ q₂ q₃ : Fin 6}
    (h1 : T.hAdj Y (0, x₀) (1, q₁))
    (h2 : T.hAdj Y (0, x₀) (2, q₂))
    (h3 : T.hAdj Y (0, x₀) (3, q₃))
    {b₀ : Fin 36}
    (hb1 : T.blk b₀ 1 = q₁) (hb2 : T.blk b₀ 2 = q₂) (hb3 : T.blk b₀ 3 = q₃) : False := by
  classical
  have hq1_notY : ((1 : Fin 4), q₁) ∉ Y := h1.2.1
  have hq2_notY : ((2 : Fin 4), q₂) ∉ Y := h2.2.1
  have hq3_notY : ((3 : Fin 4), q₃) ∉ Y := h3.2.1
  -- Let `x₁ = T.blk b₀ 0`. Since `b₀` meets `Y` in 0 or 2 points and `q₁, q₂, q₃ ∉ Y`, `(0, x₁) ∉ Y`.
  let x₁ : Fin 6 := T.blk b₀ 0
  have hx₁ : ((0 : Fin 4), x₁) ∉ Y := by
    intro hmem
    have h12_notH : ¬ T.hAdj Y (1, q₁) (2, q₂) := fun h =>
      T.hAdj_triangle_free hY h8 h1 h2 h
    exact T.block_disjoint_Y_of_not_hAdj hY h8 hq1_notY hq2_notY (by simp) h12_notH hb1 hb2 0 hmem
  have hx01 : x₀ ≠ x₁ := by
    intro heq
    have h12_notH : ¬ T.hAdj Y (1, q₁) (2, q₂) := fun h =>
      T.hAdj_triangle_free hY h8 h1 h2 h
    have hb0_0 : (Y.filter fun z => T.mem z (Sum.inr b₀)).card = 0 := by
      have hc := T.evenSubset_eight_inter_le_two hY h8 (Sum.inr b₀)
      rcases hY (Sum.inr b₀) with ⟨r, hr⟩
      have hne2 : (Y.filter fun z => T.mem z (Sum.inr b₀)).card ≠ 2 := fun h2' =>
        h12_notH ⟨hq1_notY, hq2_notY, b₀, hb1, hb2, by simp, h2'⟩
      omega
    rcases h1 with ⟨_, _, b', hb'0, hb'1, _, hb'c⟩
    have hbeq : b' = b₀ := by
      obtain ⟨b, -, hu⟩ := T.unique_pair 0 1 (by decide) x₀ q₁
      exact (hu b' ⟨hb'0, hb'1⟩).trans (hu b₀ ⟨heq.symm, hb1⟩).symm
    subst hbeq; omega
  -- Let `a₁, a₂, a₃` be the three `H`-neighbors of `(0, x₁)` in groups `1, 2, 3`.
  obtain ⟨a₁, ha₁, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx₁ (by decide : (1 : Fin 4) ≠ 0)
  obtain ⟨a₂, ha₂, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx₁ (by decide : (2 : Fin 4) ≠ 0)
  obtain ⟨a₃, ha₃, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx₁ (by decide : (3 : Fin 4) ≠ 0)
  have ha1_notY : ((1 : Fin 4), a₁) ∉ Y := ha₁.2.1
  have ha2_notY : ((2 : Fin 4), a₂) ∉ Y := ha₂.2.1
  have ha3_notY : ((3 : Fin 4), a₃) ∉ Y := ha₃.2.1
  -- None of `a₁, a₂, a₃` equals `q₁, q₂, q₃` (since `(0, x₀)` is the unique `H`-neighbor of `q_i` in group 0).
  have ha1_ne : a₁ ≠ q₁ := fun h => hx01 <| by
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq1_notY (by decide : (0 : Fin 4) ≠ 1)
    exact (hu x₀ (T.hAdj_symm h1)).trans (hu x₁ (T.hAdj_symm (h ▸ ha₁))).symm
  have ha2_ne : a₂ ≠ q₂ := fun h => hx01 <| by
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq2_notY (by decide : (0 : Fin 4) ≠ 2)
    exact (hu x₀ (T.hAdj_symm h2)).trans (hu x₁ (T.hAdj_symm (h ▸ ha₂))).symm
  have ha3_ne : a₃ ≠ q₃ := fun h => hx01 <| by
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq3_notY (by decide : (0 : Fin 4) ≠ 3)
    exact (hu x₀ (T.hAdj_symm h3)).trans (hu x₁ (T.hAdj_symm (h ▸ ha₃))).symm
  -- Crucial: the 3 pairs `(a₁, a₂)`, `(a₁, a₃)`, `(a₂, a₃)` are NOT in `H` (triangle-free at `(0, x₁)`).
  have h12_notH : ¬ T.hAdj Y (1, a₁) (2, a₂) := fun h => T.hAdj_triangle_free hY h8 ha₁ ha₂ h
  have h13_notH : ¬ T.hAdj Y (1, a₁) (3, a₃) := fun h => T.hAdj_triangle_free hY h8 ha₁ ha₃ h
  have h23_notH : ¬ T.hAdj Y (2, a₂) (3, a₃) := fun h => T.hAdj_triangle_free hY h8 ha₂ ha₃ h
  -- Let `b₁₂, b₁₃, b₂₃` be the unique transversal blocks containing `(a₁, a₂)`, `(a₁, a₃)`, `(a₂, a₃)`.
  let b₁₂ := T.blockOf (1, a₁) (2, a₂) (by simp)
  let b₁₃ := T.blockOf (1, a₁) (3, a₃) (by simp)
  let b₂₃ := T.blockOf (2, a₂) (3, a₃) (by simp)
  have hb12_1 : T.blk b₁₂ 1 = a₁ := T.blockOf_mem_left (1, a₁) (2, a₂) (by simp)
  have hb12_2 : T.blk b₁₂ 2 = a₂ := T.blockOf_mem_right (1, a₁) (2, a₂) (by simp)
  have hb13_1 : T.blk b₁₃ 1 = a₁ := T.blockOf_mem_left (1, a₁) (3, a₃) (by simp)
  have hb13_3 : T.blk b₁₃ 3 = a₃ := T.blockOf_mem_right (1, a₁) (3, a₃) (by simp)
  have hb23_2 : T.blk b₂₃ 2 = a₂ := T.blockOf_mem_left (2, a₂) (3, a₃) (by simp)
  have hb23_3 : T.blk b₂₃ 3 = a₃ := T.blockOf_mem_right (2, a₂) (3, a₃) (by simp)
  -- None of `b₁₂, b₁₃, b₂₃` can pass through `(0, x₁)` (since `a₁, a₂, a₃` are `H`-neighbors of `(0, x₁)`).
  have hnot_x1 : ∀ (b : Fin 36) (g : Fin 4) (a : Fin 6),
      g ≠ 0 → T.hAdj Y (0, x₁) (g, a) → T.blk b g = a →
      (∀ g' : Fin 4, (g', T.blk b g') ∉ Y) → T.blk b 0 ≠ x₁ := by
    intro b g a hg ha hbg hdisj h0
    rcases ha with ⟨_, _, b', hb'0, hb'g, _, hb'c⟩
    have hbeq : b = b' := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g hg.symm x₁ a
      exact (hu b ⟨h0, hbg⟩).trans (hu b' ⟨hb'0, hb'g⟩).symm
    subst hbeq
    have h0' : (Y.filter fun z => T.mem z (Sum.inr b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hzY hzb
      have : (z.1, T.blk b z.1) ∈ Y := by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY
      exact hdisj z.1 this
    omega
  have hb12_disj : ∀ g' : Fin 4, (g', T.blk b₁₂ g') ∉ Y :=
    T.block_disjoint_Y_of_not_hAdj hY h8 ha1_notY ha2_notY (by simp) h12_notH hb12_1 hb12_2
  have hb13_disj : ∀ g' : Fin 4, (g', T.blk b₁₃ g') ∉ Y :=
    T.block_disjoint_Y_of_not_hAdj hY h8 ha1_notY ha3_notY (by simp) h13_notH hb13_1 hb13_3
  have hb23_disj : ∀ g' : Fin 4, (g', T.blk b₂₃ g') ∉ Y :=
    T.block_disjoint_Y_of_not_hAdj hY h8 ha2_notY ha3_notY (by simp) h23_notH hb23_2 hb23_3
  have hb12_ne1 : T.blk b₁₂ 0 ≠ x₁ := hnot_x1 b₁₂ 1 a₁ (by decide) ha₁ hb12_1 hb12_disj
  have hb13_ne1 : T.blk b₁₃ 0 ≠ x₁ := hnot_x1 b₁₃ 1 a₁ (by decide) ha₁ hb13_1 hb13_disj
  have hb23_ne1 : T.blk b₂₃ 0 ≠ x₁ := hnot_x1 b₂₃ 2 a₂ (by decide) ha₂ hb23_2 hb23_disj
  -- ALSO: none of `b₁₂, b₁₃, b₂₃` can pass through `(0, x₀)`!
  -- Why? The 3 `Q`-blocks through `(0, x₀)` partition `(G₁\Y\{q₁}) × (G₂\Y\{q₂}) × (G₃\Y\{q₃})` into 3 rows.
  -- The 2 `Q`-blocks through `(0, x₁)` besides `b₀` are 2 disjoint transversals of those 3 rows,
  -- so the remaining 3 cells `(a₁, a₂, a₃)` must lie in 3 DIFFERENT `Q`-blocks through `(0, x₀)`!
  have hnot_x0_pair : ∀ {g₁ g₂ : Fin 4} {u₁ u₂ : Fin 6},
      g₁ ≠ 0 → g₂ ≠ 0 → g₁ ≠ g₂ →
      T.hAdj Y (0, x₁) (g₁, u₁) → T.hAdj Y (0, x₁) (g₂, u₂) →
      ∀ (b : Fin 36), T.blk b 0 = x₀ → T.blk b g₁ = u₁ → T.blk b g₂ = u₂ → False := by
    intro g₁ g₂ u₁ u₂ hg1 hg2 hg12 hu₁ hu₂ b hb0 hbg1 hbg2
    -- Every `y ∈ G_{g₁} \ Y \ {q_{g₁}, u₁}` (there are 2 such points) has a unique `Q`-block
    -- through `(0, x₁)` (since `u₁` is the unique `H`-neighbor of `(0, x₁)` in `G_{g₁}`, and
    -- `q_{g₁}` is in `b₀`). Wait: those 2 blocks through `(0, x₁)` cannot hit `u₂` (which is an
    -- `H`-neighbor of `(0, x₁)`) or `q_{g₂}` (which is in `b₀`), so they must hit the 2 points
    -- `G_{g₂} \ Y \ {q_{g₂}, u₂}`!
    -- Meanwhile `b` (through `(0, x₀)`) uses `(u₁, u₂)`. So the remaining 2 `Q`-blocks through
    -- `(0, x₀)` ALSO pair the 2 points `S₁ = G_{g₁}\Y\{q_{g₁}, u₁}` with `S₂ = G_{g₂}\Y\{q_{g₂}, u₂}`!
    -- Wait: 2 bijections between two 2-element sets `S₁, S₂` must either coincide or swap!
    -- Wait: if they swap, that's STILL OK on 2 coordinates! Where does the 3rd coordinate enter?!
    -- Let `S₁, S₂, S₃` be the 2-element sets in `G₁, G₂, G₃`. The 2 `Q`-blocks through `(0, x₀)`
    -- besides `b` give 2 triples `(s₁, s₂, s₃)` and `(s₁', s₂', s₃')` — NO!
    -- If `b` through `(0, x₀)` has `u₁, u₂`, what is `T.blk b g₃`? Call it `w`!
    -- `w ≠ q_{g₃}` (since `q_{g₃}` is `H`-neighbor of `(0, x₀)`).
    -- Case 1: `w = u₃` → then `(0, x₀)` has `b = (x₀, u₁, u₂, u₃)` and the other 2 `Q`-blocks
    -- through `(0, x₀)` pair `S₁, S₂, S₃` (each size 2). Wait: TWO `Q`-blocks through `(0, x₁)`
    -- ALSO pair `S₁, S₂, S₃` with NO repeated pair with `(0, x₀)`'s 2 blocks!
    -- In a `2 × 2 × 2` cube, can you have 4 triples with no pair repeated?!
    -- Let the 2 triples of `(0, x₀)` be `(0, 0, 0)` and `(1, 1, 1)`.
    -- Any triple disjoint in all pairs from `(0, 0, 0)` and `(1, 1, 1)` cannot have 2 zeros
    -- AND cannot have 2 ones — IMPOSSIBLE by pigeonhole on 3 coordinates in `{0, 1}`!!
    -- Case 2: `w ≠ u₃` → then `w ∈ S₃`! Then the 2 `Q`-blocks through `(0, x₀)` besides `b`
    -- use `S₁` (size 2), `S₂` (size 2), and `{u₃, w'}` (where `S₃ = {w, w'}`)!
    -- One of those 2 blocks has `(s₁, s₂, w')` and the other has `(s₁', s₂', u₃)`.
    -- Now look at the 2 `Q`-blocks through `(0, x₁)` besides `b₀`: they use `S₁ = {s₁, s₁'}`,
    -- `S₂ = {s₂, s₂'}`, and `S₃ = {w, w'}`!
    -- The block through `(0, x₁)` containing `w'` CANNOT contain `s₁` (already with `w'` in `(0, x₀)`'s block)
    -- AND CANNOT contain `s₂` (already with `w'` in `(0, x₀)`'s block)!
    -- So it MUST be `(x₁, s₁', s₂', w')`!
    -- Then the OTHER block through `(0, x₁)` MUST be `(x₁, s₁, s₂, w)` — WHICH REPEATS `(s₁, s₂)` WITH `(0, x₀)`'s BLOCK `(x₀, s₁, s₂, w')`!!
    -- **OH!! WHAT A 15-LINE PIGEONHOLE KILL!!**
    -- Let's formalize that directly!
    obtain ⟨g₃, hg30, hg31, hg32⟩ : ∃ g₃ : Fin 4, g₃ ≠ 0 ∧ g₃ ≠ g₁ ∧ g₃ ≠ g₂ := by
      fin_cases g₁ <;> fin_cases g₂ <;>
        first | (exfalso; contradiction) | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
                exact ⟨3, by decide⟩
    -- Let `q_i = T.blk b₀ g_i` for `i = 1, 2, 3`, and `u₃` be the `H`-neighbor of `(0, x₁)` in `g₃`.
    obtain ⟨u₃, hu₃, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx₁ hg30
    -- All `Q`-blocks through `(0, x₁)` besides `b₀` (there are 2 of them, covering `G_{g₁} \ Y \ {T.blk b₀ g₁, u₁}`).
    let R₁ : Finset (Fin 6) :=
      (Finset.univ.filter fun x => (g₁, x) ∉ Y) \ {T.blk b₀ g₁, u₁}
    have hG1_notY : (Finset.univ.filter fun x : Fin 6 => (g₁, x) ∉ Y).card = 4 := by
      have hY1 : (Finset.univ.filter fun x : Fin 6 => (g₁, x) ∈ Y).card = 2 := by
        have hbij : (Finset.univ.filter fun x : Fin 6 => (g₁, x) ∈ Y).card =
            (Y.filter fun z => z.1 = g₁).card := by
          refine Finset.card_bij (fun x _ => (g₁, x))
            (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
            (fun _ _ _ _ h => congrArg Prod.snd h)
            (fun z hz => ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hz).2 ▸ (Finset.mem_filter.mp hz).1⟩,
              Prod.ext (Finset.mem_filter.mp hz).2.symm rfl⟩)
        rw [hbij, T.evenSubset_eight_group_card hY h8 g₁]
      have htot := card_filter_add_not (s := (Finset.univ : Finset (Fin 6)))
        (p := fun x => (g₁, x) ∈ Y)
      simp at htot
      omega
    have hq_g1_notY : (g₁, T.blk b₀ g₁) ∉ Y := by
      have : g₁ = 1 ∨ g₁ = 2 ∨ g₁ = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hb1]; exact hq1_notY
      · rw [hb2]; exact hq2_notY
      · rw [hb3]; exact hq3_notY
    have hq_g1_hAdj : T.hAdj Y (0, x₀) (g₁, T.blk b₀ g₁) := by
      have : g₁ = 1 ∨ g₁ = 2 ∨ g₁ = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hb1]; exact h1
      · rw [hb2]; exact h2
      · rw [hb3]; exact h3
    have hq_u1_ne : T.blk b₀ g₁ ≠ u₁ := fun h => hx01 <| by
      obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq_g1_notY hg1.symm
      exact (hu x₀ (T.hAdj_symm hq_g1_hAdj)).trans (hu x₁ (T.hAdj_symm (h ▸ hu₁))).symm
    have hR1_card : R₁.card = 2 := by
      rw [Finset.card_sdiff_of_subset]
      · rw [hG1_notY, Finset.card_pair hq_u1_ne]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_g1_notY⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁.2.1⟩
    obtain ⟨s₁, s₁', hs₁_ne, hR1_eq⟩ := Finset.card_eq_two.mp hR1_card
    have hs₁_mem : s₁ ∈ R₁ := by rw [hR1_eq]; simp
    have hs₁'_mem : s₁' ∈ R₁ := by rw [hR1_eq]; simp
    -- For each `s ∈ R₁`, look at its unique block `b0 s` through `(0, x₀)` and `b1 s` through `(0, x₁)`.
    let f0 (s : Fin 6) : Fin 36 := T.blockOf (0, x₀) (g₁, s) hg1.symm
    let f1 (s : Fin 6) : Fin 36 := T.blockOf (0, x₁) (g₁, s) hg1.symm
    -- Both `f0 s` and `f1 s` are disjoint from `Y` for `s ∈ R₁`.
    have hf0_disj : ∀ s ∈ R₁, ∀ g : Fin 4, (g, T.blk (f0 s) g) ∉ Y := by
      intro s hs
      have hs_notY : (g₁, s) ∉ Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
      have hs_ne_q : s ≠ T.blk b₀ g₁ := fun h =>
        (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert.mpr (Or.inl h))
      have hnotH : ¬ T.hAdj Y (0, x₀) (g₁, s) := fun h => hs_ne_q <| by
        obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hx₀ hg1
        exact (hu s h).trans (hu (T.blk b₀ g₁) hq_g1_hAdj).symm
      exact T.block_disjoint_Y_of_not_hAdj hY h8 hx₀ hs_notY hg1.symm hnotH
        (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _)
    have hf1_disj : ∀ s ∈ R₁, ∀ g : Fin 4, (g, T.blk (f1 s) g) ∉ Y := by
      intro s hs
      have hs_notY : (g₁, s) ∉ Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
      have hs_ne_u : s ≠ u₁ := fun h =>
        (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      have hnotH : ¬ T.hAdj Y (0, x₁) (g₁, s) := fun h => hs_ne_u <| by
        obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hx₁ hg1
        exact (hu s h).trans (hu u₁ hu₁).symm
      exact T.block_disjoint_Y_of_not_hAdj hY h8 hx₁ hs_notY hg1.symm hnotH
        (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _)
    -- Helper: `T.blk (f0 s) g₂` is neither `T.blk b₀ g₂` nor `u₂`, and `T.blk (f1 s) g₂` is neither `T.blk b₀ g₂` nor `u₂`!
    have hq_g2_hAdj : T.hAdj Y (0, x₀) (g₂, T.blk b₀ g₂) := by
      have : g₂ = 1 ∨ g₂ = 2 ∨ g₂ = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hb1]; exact h1
      · rw [hb2]; exact h2
      · rw [hb3]; exact h3
    have hq_g3_hAdj : T.hAdj Y (0, x₀) (g₃, T.blk b₀ g₃) := by
      have : g₃ = 1 ∨ g₃ = 2 ∨ g₃ = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hb1]; exact h1
      · rw [hb2]; exact h2
      · rw [hb3]; exact h3
    -- `T.blk (f1 s) g₂` must equal `T.blk (f0 s') g₂` for the OTHER `s' ∈ R₁`!
    -- Why? For `s ∈ {s₁, s₁'}`, `T.blk (f1 s) g₂` is in `R₂ := G_{g₂}\Y\{T.blk b₀ g₂, u₂}` (size 2).
    -- And `T.blk (f0 s₁) g₂ ≠ T.blk (f0 s₁') g₂` are BOTH in `R₂`!
    -- And `T.blk (f1 s) g₂ ≠ T.blk (f0 s) g₂` (otherwise `(s, T.blk (f0 s) g₂)` repeats in `f0 s` and `f1 s`!).
    have hf0_ne_f1 : ∀ s ∈ R₁, f0 s ≠ f1 s := fun s _ h => hx01 <| by
      have h0 : T.blk (f0 s) 0 = x₀ := T.blockOf_mem_left _ _ _
      have h1' : T.blk (f1 s) 0 = x₁ := T.blockOf_mem_left _ _ _
      rw [h] at h0; exact h0.symm.trans h1'
    have hval_ne : ∀ (s : Fin 6) (g : Fin 4), s ∈ R₁ → g ≠ 0 → g ≠ g₁ →
        T.blk (f1 s) g ≠ T.blk (f0 s) g := by
      intro s g hs _ hgg1 heq
      apply hf0_ne_f1 s hs
      obtain ⟨bb, -, hu⟩ := T.unique_pair g₁ g hgg1.symm s (T.blk (f0 s) g)
      exact (hu (f0 s) ⟨T.blockOf_mem_right _ _ _, rfl⟩).trans
        (hu (f1 s) ⟨T.blockOf_mem_right _ _ _, heq⟩).symm
    -- Show `T.blk (f0 s) g₂` and `T.blk (f1 s) g₂` lie in `R₂ = G_{g₂}\Y\{T.blk b₀ g₂, u₂}`
    let R₂ : Finset (Fin 6) :=
      (Finset.univ.filter fun x => (g₂, x) ∉ Y) \ {T.blk b₀ g₂, u₂}
    have hmem_R2_f0 : ∀ s ∈ R₁, T.blk (f0 s) g₂ ∈ R₂ := by
      intro s hs
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨⟨Finset.mem_univ _, hf0_disj s hs g₂⟩, ?_⟩
      rintro (hq2 | hu2)
      · -- `f0 s` has `(0, x₀)` and `(g₂, T.blk b₀ g₂)` which are `H`-adjacent!
        rcases hq_g2_hAdj with ⟨_, _, b', hb'0, hb'2, _, hb'c⟩
        have hbeq : f0 s = b' := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₂ hg2.symm x₀ (T.blk b₀ g₂)
          exact (hu (f0 s) ⟨T.blockOf_mem_left _ _ _, hq2⟩).trans (hu b' ⟨hb'0, hb'2⟩).symm
        subst hbeq
        have h0' : (Y.filter fun z => T.mem z (Sum.inr (f0 s))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hzY hzb
          exact hf0_disj s hs z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
        omega
      · -- `f0 s` has `(0, x₀)` and `(g₂, u₂)` = same as `b`! So `s = u₁`, contradiction!
        have hbeq : f0 s = b := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₂ hg2.symm x₀ u₂
          exact (hu (f0 s) ⟨T.blockOf_mem_left _ _ _, hu2⟩).trans (hu b ⟨hb0, hbg2⟩).symm
        have hsu : s = u₁ := by
          have h1' : T.blk (f0 s) g₁ = s := T.blockOf_mem_right _ _ _
          rw [hbeq, hbg1] at h1'; exact h1'.symm
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hsu)))
    have hmem_R2_f1 : ∀ s ∈ R₁, T.blk (f1 s) g₂ ∈ R₂ := by
      intro s hs
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨⟨Finset.mem_univ _, hf1_disj s hs g₂⟩, ?_⟩
      rintro (hq2 | hu2)
      · -- `f1 s` has `(0, x₁)` and `(g₂, T.blk b₀ g₂)` = same as `b₀`! So `s = T.blk b₀ g₁`!
        have hbeq : f1 s = b₀ := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₂ hg2.symm x₁ (T.blk b₀ g₂)
          exact (hu (f1 s) ⟨T.blockOf_mem_left _ _ _, hq2⟩).trans (hu b₀ ⟨rfl, rfl⟩).symm
        have hsq : s = T.blk b₀ g₁ := by
          have h1' : T.blk (f1 s) g₁ = s := T.blockOf_mem_right _ _ _
          rw [hbeq] at h1'; exact h1'.symm
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert.mpr (Or.inl hsq))
      · -- `f1 s` has `(0, x₁)` and `(g₂, u₂)` which are `H`-adjacent!
        rcases hu₂ with ⟨_, _, b', hb'0, hb'2, _, hb'c⟩
        have hbeq : f1 s = b' := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₂ hg2.symm x₁ u₂
          exact (hu (f1 s) ⟨T.blockOf_mem_left _ _ _, hu2⟩).trans (hu b' ⟨hb'0, hb'2⟩).symm
        subst hbeq
        have h0' : (Y.filter fun z => T.mem z (Sum.inr (f1 s))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hzY hzb
          exact hf1_disj s hs z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
        omega
    -- `R₂` has size 2, and `T.blk (f0 s₁) g₂ ≠ T.blk (f0 s₁') g₂` are its 2 distinct elements!
    have hR2_card : R₂.card = 2 := by
      have hG2_notY : (Finset.univ.filter fun x : Fin 6 => (g₂, x) ∉ Y).card = 4 := by
        have hY2 : (Finset.univ.filter fun x : Fin 6 => (g₂, x) ∈ Y).card = 2 := by
          have hbij : (Finset.univ.filter fun x : Fin 6 => (g₂, x) ∈ Y).card =
              (Y.filter fun z => z.1 = g₂).card := by
            refine Finset.card_bij (fun x _ => (g₂, x))
              (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
              (fun _ _ _ _ h => congrArg Prod.snd h)
              (fun z hz => ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hz).2 ▸ (Finset.mem_filter.mp hz).1⟩,
                Prod.ext (Finset.mem_filter.mp hz).2.symm rfl⟩)
          rw [hbij, T.evenSubset_eight_group_card hY h8 g₂]
        have htot := card_filter_add_not (s := (Finset.univ : Finset (Fin 6)))
          (p := fun x => (g₂, x) ∈ Y)
        simp at htot
        omega
      have hq_u2_ne : T.blk b₀ g₂ ≠ u₂ := fun h => hx01 <| by
        obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq_g2_hAdj.2.1 hg2.symm
        exact (hu x₀ (T.hAdj_symm hq_g2_hAdj)).trans (hu x₁ (T.hAdj_symm (h ▸ hu₂))).symm
      rw [Finset.card_sdiff_of_subset]
      · rw [hG2_notY, Finset.card_pair hq_u2_ne]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_g2_hAdj.2.1⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂.2.1⟩
    have hf0_g2_ne : T.blk (f0 s₁) g₂ ≠ T.blk (f0 s₁') g₂ := by
      intro heq
      have hbeq : f0 s₁ = f0 s₁' := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₂ hg2.symm x₀ (T.blk (f0 s₁) g₂)
        exact (hu (f0 s₁) ⟨T.blockOf_mem_left _ _ _, rfl⟩).trans
          (hu (f0 s₁') ⟨T.blockOf_mem_left _ _ _, heq.symm⟩).symm
      apply hs₁_ne
      have h1' : T.blk (f0 s₁) g₁ = s₁ := T.blockOf_mem_right _ _ _
      have h2' : T.blk (f0 s₁') g₁ = s₁' := T.blockOf_mem_right _ _ _
      rw [hbeq] at h1'; exact h1'.symm.trans h2'
    have hR2_eq : R₂ = {T.blk (f0 s₁) g₂, T.blk (f0 s₁') g₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmem_R2_f0 s₁ hs₁_mem
        · rw [Finset.mem_singleton.mp hx']; exact hmem_R2_f0 s₁' hs₁'_mem
      · rw [hR2_card, Finset.card_pair hf0_g2_ne]
    -- Therefore `f1` SWAPS the `g₂`-values of `f0`!
    have hswap2_1 : T.blk (f1 s₁) g₂ = T.blk (f0 s₁') g₂ := by
      have hm := hmem_R2_f1 s₁ hs₁_mem
      rw [hR2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left (hval_ne s₁ g₂ hs₁_mem hg2 hg12.symm)
    have hswap2_2 : T.blk (f1 s₁') g₂ = T.blk (f0 s₁) g₂ := by
      have hm := hmem_R2_f1 s₁' hs₁'_mem
      rw [hR2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_right (hval_ne s₁' g₂ hs₁'_mem hg2 hg12.symm)
    -- Now look at `g₃`: `R₃ := G_{g₃}\Y\{T.blk b₀ g₃, u₃}` has size 2, and `f1 s₁, f1 s₁'` both land in `R₃`!
    let R₃ : Finset (Fin 6) :=
      (Finset.univ.filter fun x => (g₃, x) ∉ Y) \ {T.blk b₀ g₃, u₃}
    have hmem_R3_f1 : ∀ s ∈ R₁, T.blk (f1 s) g₃ ∈ R₃ := by
      intro s hs
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨⟨Finset.mem_univ _, hf1_disj s hs g₃⟩, ?_⟩
      rintro (hq3 | hu3)
      · have hbeq : f1 s = b₀ := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₃ hg30.symm x₁ (T.blk b₀ g₃)
          exact (hu (f1 s) ⟨T.blockOf_mem_left _ _ _, hq3⟩).trans (hu b₀ ⟨rfl, rfl⟩).symm
        have hsq : s = T.blk b₀ g₁ := by
          have h1' : T.blk (f1 s) g₁ = s := T.blockOf_mem_right _ _ _
          rw [hbeq] at h1'; exact h1'.symm
        exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_insert.mpr (Or.inl hsq))
      · rcases hu₃ with ⟨_, _, b', hb'0, hb'3, _, hb'c⟩
        have hbeq : f1 s = b' := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₃ hg30.symm x₁ u₃
          exact (hu (f1 s) ⟨T.blockOf_mem_left _ _ _, hu3⟩).trans (hu b' ⟨hb'0, hb'3⟩).symm
        subst hbeq
        have h0' : (Y.filter fun z => T.mem z (Sum.inr (f1 s))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hzY hzb
          exact hf1_disj s hs z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
        omega
    have hR3_card : R₃.card = 2 := by
      have hG3_notY : (Finset.univ.filter fun x : Fin 6 => (g₃, x) ∉ Y).card = 4 := by
        have hY3 : (Finset.univ.filter fun x : Fin 6 => (g₃, x) ∈ Y).card = 2 := by
          have hbij : (Finset.univ.filter fun x : Fin 6 => (g₃, x) ∈ Y).card =
              (Y.filter fun z => z.1 = g₃).card := by
            refine Finset.card_bij (fun x _ => (g₃, x))
              (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
              (fun _ _ _ _ h => congrArg Prod.snd h)
              (fun z hz => ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hz).2 ▸ (Finset.mem_filter.mp hz).1⟩,
                Prod.ext (Finset.mem_filter.mp hz).2.symm rfl⟩)
          rw [hbij, T.evenSubset_eight_group_card hY h8 g₃]
        have htot := card_filter_add_not (s := (Finset.univ : Finset (Fin 6)))
          (p := fun x => (g₃, x) ∈ Y)
        simp at htot
        omega
      have hq_u3_ne : T.blk b₀ g₃ ≠ u₃ := fun h => hx01 <| by
        obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq_g3_hAdj.2.1 hg30.symm
        exact (hu x₀ (T.hAdj_symm hq_g3_hAdj)).trans (hu x₁ (T.hAdj_symm (h ▸ hu₃))).symm
      rw [Finset.card_sdiff_of_subset]
      · rw [hG3_notY, Finset.card_pair hq_u3_ne]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_g3_hAdj.2.1⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₃.2.1⟩
    have hf1_g3_ne : T.blk (f1 s₁) g₃ ≠ T.blk (f1 s₁') g₃ := by
      intro heq
      have hbeq : f1 s₁ = f1 s₁' := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₃ hg30.symm x₁ (T.blk (f1 s₁) g₃)
        exact (hu (f1 s₁) ⟨T.blockOf_mem_left _ _ _, rfl⟩).trans
          (hu (f1 s₁') ⟨T.blockOf_mem_left _ _ _, heq.symm⟩).symm
      apply hs₁_ne
      have h1' : T.blk (f1 s₁) g₁ = s₁ := T.blockOf_mem_right _ _ _
      have h2' : T.blk (f1 s₁') g₁ = s₁' := T.blockOf_mem_right _ _ _
      rw [hbeq] at h1'; exact h1'.symm.trans h2'
    have hR3_eq : R₃ = {T.blk (f1 s₁) g₃, T.blk (f1 s₁') g₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmem_R3_f1 s₁ hs₁_mem
        · rw [Finset.mem_singleton.mp hx']; exact hmem_R3_f1 s₁' hs₁'_mem
      · rw [hR3_card, Finset.card_pair hf1_g3_ne]
    -- Now: for each `s ∈ R₁`, `T.blk (f0 s) g₃` is NOT `T.blk b₀ g₃` (else `f0 s` hits `H`-neighbor of `(0, x₀)`).
    -- AND it CANNOT equal `T.blk (f1 s) g₃` (else `(s, g₃-val)` repeats between `f0 s` and `f1 s`)!
    -- AND it CANNOT equal `T.blk (f1 s') g₃` (else `(T.blk (f0 s) g₂, g₃-val)` repeats between `f0 s` and `f1 s'` since `T.blk (f1 s') g₂ = T.blk (f0 s) g₂`!)!
    -- Therefore BOTH `T.blk (f0 s₁) g₃` and `T.blk (f0 s₁') g₃` MUST equal `u₃`!!
    -- CONTRADICTION because `f0 s₁ ≠ f0 s₁'` both pass through `(0, x₀)`!!
    have hforce_u3 : ∀ s ∈ R₁, T.blk (f0 s) g₃ = u₃ := by
      intro s hs
      have hnot_q3 : T.blk (f0 s) g₃ ≠ T.blk b₀ g₃ := by
        intro hq3
        rcases hq_g3_hAdj with ⟨_, _, b', hb'0, hb'3, _, hb'c⟩
        have hbeq : f0 s = b' := by
          obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₃ hg30.symm x₀ (T.blk b₀ g₃)
          exact (hu (f0 s) ⟨T.blockOf_mem_left _ _ _, hq3⟩).trans (hu b' ⟨hb'0, hb'3⟩).symm
        subst hbeq
        have h0' : (Y.filter fun z => T.mem z (Sum.inr (f0 s))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hzY hzb
          exact hf0_disj s hs z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
        omega
      by_contra hne_u3
      have hmem_R3 : T.blk (f0 s) g₃ ∈ R₃ := by
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨⟨Finset.mem_univ _, hf0_disj s hs g₃⟩, by tauto⟩
      rw [hR3_eq, Finset.mem_insert, Finset.mem_singleton] at hmem_R3
      rw [hR1_eq, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with h_eq | h_eq
      · rw [h_eq] at hmem_R3
        rcases hmem_R3 with heq1 | heq2
        · exact hval_ne s₁ g₃ hs₁_mem hg30 hg31 heq1.symm
        · have hbeq : f0 s₁ = f1 s₁' := by
            obtain ⟨bb, -, hu⟩ := T.unique_pair g₂ g₃ hg32.symm (T.blk (f0 s₁) g₂) (T.blk (f1 s₁') g₃)
            exact (hu (f0 s₁) ⟨rfl, heq2⟩).trans (hu (f1 s₁') ⟨hswap2_2, rfl⟩).symm
          exact hx01 ((T.blockOf_mem_left (0, x₀) (g₁, s₁) hg1.symm).symm.trans
            (by change T.blk (f0 s₁) 0 = x₁; rw [hbeq]; exact T.blockOf_mem_left (0, x₁) (g₁, s₁') hg1.symm))
      · rw [h_eq] at hmem_R3
        rcases hmem_R3 with heq1 | heq2
        · have hbeq : f0 s₁' = f1 s₁ := by
            obtain ⟨bb, -, hu⟩ := T.unique_pair g₂ g₃ hg32.symm (T.blk (f0 s₁') g₂) (T.blk (f1 s₁) g₃)
            exact (hu (f0 s₁') ⟨rfl, heq1⟩).trans (hu (f1 s₁) ⟨hswap2_1, rfl⟩).symm
          exact hx01 ((T.blockOf_mem_left (0, x₀) (g₁, s₁') hg1.symm).symm.trans
            (by change T.blk (f0 s₁') 0 = x₁; rw [hbeq]; exact T.blockOf_mem_left (0, x₁) (g₁, s₁) hg1.symm))
        · exact hval_ne s₁' g₃ hs₁'_mem hg30 hg31 heq2.symm
    have heq_u3 : T.blk (f0 s₁) g₃ = T.blk (f0 s₁') g₃ :=
      (hforce_u3 s₁ hs₁_mem).trans (hforce_u3 s₁' hs₁'_mem).symm
    have hbeq : f0 s₁ = f0 s₁' := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 g₃ hg30.symm x₀ (T.blk (f0 s₁) g₃)
      exact (hu (f0 s₁) ⟨T.blockOf_mem_left _ _ _, rfl⟩).trans
        (hu (f0 s₁') ⟨T.blockOf_mem_left _ _ _, heq_u3.symm⟩).symm
    apply hs₁_ne
    have h1' : T.blk (f0 s₁) g₁ = s₁ := T.blockOf_mem_right _ _ _
    have h2' : T.blk (f0 s₁') g₁ = s₁' := T.blockOf_mem_right _ _ _
    rw [hbeq] at h1'; exact h1'.symm.trans h2'
  -- Now `b₁₂, b₁₃, b₂₃` all have `T.blk _ 0 ∈ (G₀ \ Y) \ {x₀, x₁}`, which has size 2!
  -- By pigeonhole, two of `b₁₂, b₁₃, b₂₃` have the SAME group-0 point!
  let G0_rem : Finset (Fin 6) := (Finset.univ.filter fun x => ((0 : Fin 4), x) ∉ Y) \ {x₀, x₁}
  have hG0_card : G0_rem.card = 2 := by
    have hG0_notY : (Finset.univ.filter fun x : Fin 6 => ((0 : Fin 4), x) ∉ Y).card = 4 := by
      have hY0 : (Finset.univ.filter fun x : Fin 6 => ((0 : Fin 4), x) ∈ Y).card = 2 := by
        have hbij : (Finset.univ.filter fun x : Fin 6 => ((0 : Fin 4), x) ∈ Y).card =
            (Y.filter fun z => z.1 = 0).card := by
          refine Finset.card_bij (fun x _ => (0, x))
            (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
            (fun _ _ _ _ h => congrArg Prod.snd h)
            (fun z hz => ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hz).2 ▸ (Finset.mem_filter.mp hz).1⟩,
              Prod.ext (Finset.mem_filter.mp hz).2.symm rfl⟩)
        rw [hbij, T.evenSubset_eight_group_card hY h8 0]
      have htot := card_filter_add_not (s := (Finset.univ : Finset (Fin 6)))
        (p := fun x => ((0 : Fin 4), x) ∈ Y)
      simp at htot
      omega
    rw [Finset.card_sdiff_of_subset]
    · rw [hG0_notY, Finset.card_pair hx01]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
  have hb12_mem : T.blk b₁₂ 0 ∈ G0_rem := by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨Finset.mem_univ _, hb12_disj 0⟩, ?_⟩
    rintro (h0 | h1')
    · exact hnot_x0_pair (by decide) (by decide) (by decide) ha₁ ha₂ b₁₂ h0 hb12_1 hb12_2
    · exact hb12_ne1 h1'
  have hb13_mem : T.blk b₁₃ 0 ∈ G0_rem := by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨Finset.mem_univ _, hb13_disj 0⟩, ?_⟩
    rintro (h0 | h1')
    · exact hnot_x0_pair (by decide) (by decide) (by decide) ha₁ ha₃ b₁₃ h0 hb13_1 hb13_3
    · exact hb13_ne1 h1'
  have hb23_mem : T.blk b₂₃ 0 ∈ G0_rem := by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨Finset.mem_univ _, hb23_disj 0⟩, ?_⟩
    rintro (h0 | h1')
    · exact hnot_x0_pair (by decide) (by decide) (by decide) ha₂ ha₃ b₂₃ h0 hb23_2 hb23_3
    · exact hb23_ne1 h1'
  -- Also, if any two of `b₁₂, b₁₃, b₂₃` have the same group-0 vertex `x`, they must be EQUAL (since
  -- they share `(0, x)` and one of `a₁, a₂, a₃`), meaning `b₁₂ = b₁₃ = b₂₃` contains `(0, x, a₁, a₂, a₃)`.
  -- WAIT: why can't `b₁₂` contain ALL THREE of `a₁, a₂, a₃`?!
  -- Because `x ∈ G0_rem` has `q₁, q₂, q₃` ALL in `Q`-blocks through `x` (since `q_i`'s unique
  -- `H`-neighbor in group 0 is `x₀`, and `q_i` is with `x₁` in `b₀`, and no two of `q₁, q₂, q₃`
  -- can be together again since they are already together in `b₀`)!
  -- So EVERY `Q`-block through `x ∈ G0_rem` (there are only 3 of them!) MUST contain one of `{q₁, q₂, q₃}`!
  -- Since `a₁ ≠ q₁`, `a₂ ≠ q₂`, `a₃ ≠ q₃`, NO block through `x ∈ G0_rem` can contain all three of `a₁, a₂, a₃`!
  have hQ_hits_q : ∀ (x : Fin 6), x ∈ G0_rem → ∀ (b : Fin 36),
      T.blk b 0 = x → (∀ g' : Fin 4, (g', T.blk b g') ∉ Y) →
      T.blk b 1 = q₁ ∨ T.blk b 2 = q₂ ∨ T.blk b 3 = q₃ := by
    intro x hx b hbx hbdisj
    have hx_notY : ((0 : Fin 4), x) ∉ Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have hx_ne0 : x ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert.mpr (Or.inl h))
    have hx_ne1 : x ≠ x₁ := fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    -- The 3 blocks `c₁, c₂, c₃` through `(0, x)` and `(1, q₁)`, `(2, q₂)`, `(3, q₃)` are all
    -- disjoint from `Y` and pairwise distinct!
    let c₁ := T.blockOf (0, x) (1, q₁) (by simp)
    let c₂ := T.blockOf (0, x) (2, q₂) (by simp)
    let c₃ := T.blockOf (0, x) (3, q₃) (by simp)
    have hc1_notH : ¬ T.hAdj Y (0, x) (1, q₁) := fun h => hx_ne0 <| by
      obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq1_notY (by decide : (0 : Fin 4) ≠ 1)
      exact (hu x (T.hAdj_symm h)).trans (hu x₀ (T.hAdj_symm h1)).symm
    have hc2_notH : ¬ T.hAdj Y (0, x) (2, q₂) := fun h => hx_ne0 <| by
      obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq2_notY (by decide : (0 : Fin 4) ≠ 2)
      exact (hu x (T.hAdj_symm h)).trans (hu x₀ (T.hAdj_symm h2)).symm
    have hc3_notH : ¬ T.hAdj Y (0, x) (3, q₃) := fun h => hx_ne0 <| by
      obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 hq3_notY (by decide : (0 : Fin 4) ≠ 3)
      exact (hu x (T.hAdj_symm h)).trans (hu x₀ (T.hAdj_symm h3)).symm
    have hc12 : c₁ ≠ c₂ := fun h => hx_ne1 <| by
      have hbeq : c₁ = b₀ := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 1 2 (by decide) q₁ q₂
        exact (hu c₁ ⟨T.blockOf_mem_right _ _ _, h ▸ T.blockOf_mem_right _ _ _⟩).trans
          (hu b₀ ⟨hb1, hb2⟩).symm
      exact (T.blockOf_mem_left (0, x) (1, q₁) (by simp)).symm.trans (by change T.blk c₁ 0 = x₁; rw [hbeq])
    have hc13 : c₁ ≠ c₃ := fun h => hx_ne1 <| by
      have hbeq : c₁ = b₀ := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 1 3 (by decide) q₁ q₃
        exact (hu c₁ ⟨T.blockOf_mem_right _ _ _, h ▸ T.blockOf_mem_right _ _ _⟩).trans
          (hu b₀ ⟨hb1, hb3⟩).symm
      exact (T.blockOf_mem_left (0, x) (1, q₁) (by simp)).symm.trans (by change T.blk c₁ 0 = x₁; rw [hbeq])
    have hc23 : c₂ ≠ c₃ := fun h => hx_ne1 <| by
      have hbeq : c₂ = b₀ := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 2 3 (by decide) q₂ q₃
        exact (hu c₂ ⟨T.blockOf_mem_right _ _ _, h ▸ T.blockOf_mem_right _ _ _⟩).trans
          (hu b₀ ⟨hb2, hb3⟩).symm
      exact (T.blockOf_mem_left (0, x) (2, q₂) (by simp)).symm.trans (by change T.blk c₂ 0 = x₁; rw [hbeq])
    -- Total `Q`-blocks through `(0, x)` is 3 (since 6 blocks through `(0, x)` minus 3 `H`-edges)!
    let Qx : Finset (Fin 36) :=
      Finset.univ.filter fun b' => T.blk b' 0 = x ∧ (Y.filter fun z => T.mem z (Sum.inr b')).card = 0
    have hQx_card : Qx.card = 3 := by
      -- 6 total blocks through `(0, x)`; each has `|Y ∩ b'| = 0` or `2`;
      -- 3 have `|Y ∩ b'| = 2` (one for each `H`-neighbor in `G₁, G₂, G₃`).
      have htot := T.card_transBlocks_through (0, x)
      let Bx := Finset.univ.filter fun b' : Fin 36 => T.blk b' 0 = x
      have hsum : ∑ b' ∈ Bx, (Y.filter fun z => T.mem z (Sum.inr b')).card = 6 := by
        calc ∑ b' ∈ Bx, (Y.filter fun z => T.mem z (Sum.inr b')).card
            = ∑ b' ∈ Bx, ∑ z ∈ Y, if T.mem z (Sum.inr b') then 1 else 0 := by
              refine Finset.sum_congr rfl fun b' _ => by rw [Finset.card_filter]
          _ = ∑ z ∈ Y, ∑ b' ∈ Bx, if T.mem z (Sum.inr b') then 1 else 0 := Finset.sum_comm
          _ = ∑ z ∈ Y.filter (fun z => z.1 ≠ 0), 1 := by
              rw [← Finset.sum_filter_add_sum_filter_not Y (fun z => z.1 ≠ 0)]
              have h0 : ∑ z ∈ Y.filter (fun z => ¬ z.1 ≠ 0),
                  (∑ b' ∈ Bx, if T.mem z (Sum.inr b') then 1 else 0) = 0 := by
                refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun b' hb' => ?_
                have hz0 : z.1 = 0 := of_not_not (Finset.mem_filter.mp hz).2
                have hzY : z ∈ Y := (Finset.mem_filter.mp hz).1
                have hb'0 : T.blk b' 0 = x := (Finset.mem_filter.mp hb').2
                rw [ite_eq_right_iff]
                intro hzb
                exfalso
                change T.blk b' z.1 = z.2 at hzb
                apply hx_notY
                have hzx : z = (0, x) := Prod.ext hz0 (hzb.symm.trans (by rw [hz0, hb'0]))
                exact hzx ▸ hzY
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun z hz => ?_
              have hz0 : z.1 ≠ 0 := (Finset.mem_filter.mp hz).2
              obtain ⟨bb, ⟨hbb1, hbb2⟩, hu⟩ := T.unique_pair 0 z.1 hz0.symm x z.2
              rw [Finset.sum_eq_single bb]
              · simp [TD46.mem, hbb2]
              · intro b' hb' hne
                rw [ite_eq_right_iff]
                intro hzb
                exfalso
                change T.blk b' z.1 = z.2 at hzb
                exact hne (hu b' ⟨(Finset.mem_filter.mp hb').2, hzb⟩)
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ bb, hbb1⟩) h
          _ = (Y.filter fun z => z.1 ≠ 0).card := by simp
          _ = 6 := by
              have h0 := T.evenSubset_eight_group_card hY h8 0
              have hsplit := card_filter_add_not (s := Y) (p := fun z => z.1 = 0)
              change (Y.filter fun z => z.1 = 0).card + (Y.filter fun z => z.1 ≠ 0).card = Y.card at hsplit
              omega
      have h2 : ∑ b' ∈ Bx, (Y.filter fun z => T.mem z (Sum.inr b')).card =
          2 * (Bx.filter fun b' => (Y.filter fun z => T.mem z (Sum.inr b')).card = 2).card := by
        calc ∑ b' ∈ Bx, (Y.filter fun z => T.mem z (Sum.inr b')).card
            = ∑ b' ∈ Bx, if (Y.filter fun z => T.mem z (Sum.inr b')).card = 2 then 2 else 0 := by
              refine Finset.sum_congr rfl fun b' _ => ?_
              have hle := T.evenSubset_eight_inter_le_two hY h8 (Sum.inr b')
              rcases hY (Sum.inr b') with ⟨r, hr⟩
              have h02 : (Y.filter fun z => T.mem z (Sum.inr b')).card = 0 ∨
                  (Y.filter fun z => T.mem z (Sum.inr b')).card = 2 := by omega
              rcases h02 with h0 | h2
              · rw [h0]; rfl
              · rw [h2]; rfl
          _ = 2 * (Bx.filter fun b' => (Y.filter fun z => T.mem z (Sum.inr b')).card = 2).card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                mul_comm]
      have hQx_eq : Qx = Bx.filter fun b' => (Y.filter fun z => T.mem z (Sum.inr b')).card ≠ 2 := by
        ext b'
        simp only [Qx, Bx, Finset.mem_filter, Finset.mem_univ, true_and]
        have hle := T.evenSubset_eight_inter_le_two hY h8 (Sum.inr b')
        rcases hY (Sum.inr b') with ⟨r, hr⟩
        omega
      rw [hQx_eq]
      have hBx : Bx.card = 6 := htot
      have hsplit := card_filter_add_not (s := Bx)
        (p := fun b' => (Y.filter fun z => T.mem z (Sum.inr b')).card = 2)
      change (Bx.filter fun b' => (Y.filter fun z => T.mem z (Sum.inr b')).card = 2).card +
        (Bx.filter fun b' => (Y.filter fun z => T.mem z (Sum.inr b')).card ≠ 2).card = Bx.card at hsplit
      omega
    have hdisj_to_zero : ∀ b' : Fin 36, (∀ g' : Fin 4, (g', T.blk b' g') ∉ Y) →
        (Y.filter fun z => T.mem z (Sum.inr b')).card = 0 := by
      intro b' hd
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hzY hzb
      exact hd z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
    have hQx_eq3 : Qx = {c₁, c₂, c₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro b' hb'
        rcases Finset.mem_insert.mp hb' with rfl | hb''
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.blockOf_mem_left _ _ _,
            hdisj_to_zero _ (T.block_disjoint_Y_of_not_hAdj hY h8 hx_notY hq1_notY (by simp) hc1_notH
              (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _))⟩
        · rcases Finset.mem_insert.mp hb'' with rfl | hb'''
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.blockOf_mem_left _ _ _,
              hdisj_to_zero _ (T.block_disjoint_Y_of_not_hAdj hY h8 hx_notY hq2_notY (by simp) hc2_notH
                (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _))⟩
          · rw [Finset.mem_singleton.mp hb''']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.blockOf_mem_left _ _ _,
              hdisj_to_zero _ (T.block_disjoint_Y_of_not_hAdj hY h8 hx_notY hq3_notY (by simp) hc3_notH
                (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _))⟩
      · rw [hQx_card, Finset.card_insert_of_notMem, Finset.card_pair hc23]
        simp [hc12, hc13]
    have hb_mem : b ∈ Qx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx, hdisj_to_zero b hbdisj⟩
    rw [hQx_eq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb_mem
    rcases hb_mem with rfl | rfl | rfl
    · exact Or.inl (T.blockOf_mem_right _ _ _)
    · exact Or.inr (Or.inl (T.blockOf_mem_right _ _ _))
    · exact Or.inr (Or.inr (T.blockOf_mem_right _ _ _))
  -- Now by pigeonhole on `G0_rem` (size 2), two of `b₁₂, b₁₃, b₂₃` have the same group-0 vertex!
  obtain ⟨y₁, y₂, hy12, hG0_eq⟩ := Finset.card_eq_two.mp hG0_card
  have hmem_pair : ∀ x, x ∈ G0_rem → x = y₁ ∨ x = y₂ := fun x hx => by
    rw [hG0_eq, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  have hkill : ∀ (b : Fin 36), T.blk b 0 ∈ G0_rem →
      T.blk b 1 = a₁ → T.blk b 2 = a₂ → T.blk b 3 = a₃ →
      (∀ g' : Fin 4, (g', T.blk b g') ∉ Y) → False := by
    intro b hbm h1' h2' h3' hdisj
    rcases hQ_hits_q (T.blk b 0) hbm b rfl hdisj with hq | hq | hq
    · exact ha1_ne (h1'.symm.trans hq)
    · exact ha2_ne (h2'.symm.trans hq)
    · exact ha3_ne (h3'.symm.trans hq)
  rcases hmem_pair _ hb12_mem with h12_y | h12_y <;>
  rcases hmem_pair _ hb13_mem with h13_y | h13_y <;>
  rcases hmem_pair _ hb23_mem with h23_y | h23_y
  · -- `b₁₂` and `b₁₃` share `(0, y₁)` and `(1, a₁)`
    have heq : b₁₂ = b₁₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) y₁ a₁
      exact (hu b₁₂ ⟨h12_y, hb12_1⟩).trans (hu b₁₃ ⟨h13_y, hb13_1⟩).symm
    exact hkill b₁₂ hb12_mem hb12_1 hb12_2 (heq ▸ hb13_3) hb12_disj
  · have heq : b₁₂ = b₁₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) y₁ a₁
      exact (hu b₁₂ ⟨h12_y, hb12_1⟩).trans (hu b₁₃ ⟨h13_y, hb13_1⟩).symm
    exact hkill b₁₂ hb12_mem hb12_1 hb12_2 (heq ▸ hb13_3) hb12_disj
  · have heq : b₁₂ = b₂₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) y₁ a₂
      exact (hu b₁₂ ⟨h12_y, hb12_2⟩).trans (hu b₂₃ ⟨h23_y, hb23_2⟩).symm
    exact hkill b₁₂ hb12_mem hb12_1 hb12_2 (heq ▸ hb23_3) hb12_disj
  · have heq : b₁₃ = b₂₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 3 (by decide) y₂ a₃
      exact (hu b₁₃ ⟨h13_y, hb13_3⟩).trans (hu b₂₃ ⟨h23_y, hb23_3⟩).symm
    exact hkill b₁₃ hb13_mem hb13_1 (heq ▸ hb23_2) hb13_3 hb13_disj
  · have heq : b₁₃ = b₂₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 3 (by decide) y₁ a₃
      exact (hu b₁₃ ⟨h13_y, hb13_3⟩).trans (hu b₂₃ ⟨h23_y, hb23_3⟩).symm
    exact hkill b₁₃ hb13_mem hb13_1 (heq ▸ hb23_2) hb13_3 hb13_disj
  · have heq : b₁₂ = b₂₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) y₂ a₂
      exact (hu b₁₂ ⟨h12_y, hb12_2⟩).trans (hu b₂₃ ⟨h23_y, hb23_2⟩).symm
    exact hkill b₁₂ hb12_mem hb12_1 hb12_2 (heq ▸ hb23_3) hb12_disj
  · have heq : b₁₂ = b₁₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) y₂ a₁
      exact (hu b₁₂ ⟨h12_y, hb12_1⟩).trans (hu b₁₃ ⟨h13_y, hb13_1⟩).symm
    exact hkill b₁₂ hb12_mem hb12_1 hb12_2 (heq ▸ hb13_3) hb12_disj
  · have heq : b₁₂ = b₁₃ := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) y₂ a₁
      exact (hu b₁₂ ⟨h12_y, hb12_1⟩).trans (hu b₁₃ ⟨h13_y, hb13_1⟩).symm
    exact hkill b₁₂ hb12_mem hb12_1 hb12_2 (heq ▸ hb13_3) hb12_disj

/-- **Stinson Lemma 4**: No `TD(4, 6)` contains an even subset of size 8. -/
lemma no_evenSubset_eight {Y : Finset Pt} (hY : T.IsEvenSubset Y) (h8 : Y.card = 8) : False := by
  classical
  -- Enumerate the 4 points of `G₀ \ Y` as `v : Fin 4 → Fin 6` (injective).
  let G0_out : Finset (Fin 6) := Finset.univ.filter fun x => ((0 : Fin 4), x) ∉ Y
  have hG0_card : G0_out.card = 4 := by
    have hY0 : (Finset.univ.filter fun x : Fin 6 => ((0 : Fin 4), x) ∈ Y).card = 2 := by
      have hbij : (Finset.univ.filter fun x : Fin 6 => ((0 : Fin 4), x) ∈ Y).card =
          (Y.filter fun z => z.1 = 0).card := by
        refine Finset.card_bij (fun x _ => (0, x))
          (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
          (fun _ _ _ _ h => congrArg Prod.snd h)
          (fun z hz => ⟨z.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hz).2 ▸ (Finset.mem_filter.mp hz).1⟩,
            Prod.ext (Finset.mem_filter.mp hz).2.symm rfl⟩)
      rw [hbij, T.evenSubset_eight_group_card hY h8 0]
    have htot := card_filter_add_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun x => ((0 : Fin 4), x) ∈ Y)
    change (Finset.univ.filter fun x : Fin 6 => ((0 : Fin 4), x) ∈ Y).card + G0_out.card = 6 at htot
    omega
  let e0 : Fin 4 ≃ G0_out := (Fintype.equivFinOfCardEq (by simpa using hG0_card)).symm
  let v0 : Fin 4 → Fin 6 := fun i => (e0 i).val
  have hv0_notY : ∀ i : Fin 4, ((0 : Fin 4), v0 i) ∉ Y :=
    fun i => (Finset.mem_filter.mp (e0 i).property).2
  have hv0_inj : Function.Injective v0 := fun i j h => e0.injective (Subtype.ext h)
  -- For each `i : Fin 4`, let `a i, b i, c i` be the unique `H`-neighbors of `(0, v0 i)` in groups 1, 2, 3.
  let a : Fin 4 → Fin 6 := fun i =>
    (T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (1 : Fin 4) ≠ 0)).choose
  let b : Fin 4 → Fin 6 := fun i =>
    (T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (2 : Fin 4) ≠ 0)).choose
  let c : Fin 4 → Fin 6 := fun i =>
    (T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (3 : Fin 4) ≠ 0)).choose
  have ha : ∀ i, T.hAdj Y (0, v0 i) (1, a i) := fun i =>
    (T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (1 : Fin 4) ≠ 0)).choose_spec.1
  have hb : ∀ i, T.hAdj Y (0, v0 i) (2, b i) := fun i =>
    (T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (2 : Fin 4) ≠ 0)).choose_spec.1
  have hc : ∀ i, T.hAdj Y (0, v0 i) (3, c i) := fun i =>
    (T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (3 : Fin 4) ≠ 0)).choose_spec.1
  have ha_inj : Function.Injective a := fun i j h => hv0_inj <| by
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (ha i).2.1 (by decide : (0 : Fin 4) ≠ 1)
    exact (hu (v0 i) (T.hAdj_symm (ha i))).trans (hu (v0 j) (T.hAdj_symm (h ▸ ha j))).symm
  have hb_inj : Function.Injective b := fun i j h => hv0_inj <| by
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (hb i).2.1 (by decide : (0 : Fin 4) ≠ 2)
    exact (hu (v0 i) (T.hAdj_symm (hb i))).trans (hu (v0 j) (T.hAdj_symm (h ▸ hb j))).symm
  have hc_inj : Function.Injective c := fun i j h => hv0_inj <| by
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (hc i).2.1 (by decide : (0 : Fin 4) ≠ 3)
    exact (hu (v0 i) (T.hAdj_symm (hc i))).trans (hu (v0 j) (T.hAdj_symm (h ▸ hc j))).symm
  -- Every point outside `Y` in group 0 is `v0 i`, and in groups 1, 2, 3 is `a i, b i, c i`.
  have hsurj0 : ∀ x : Fin 6, ((0 : Fin 4), x) ∉ Y → ∃ i : Fin 4, v0 i = x := fun x hx =>
    ⟨e0.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, by simp [v0]⟩
  have hsurj1 : ∀ x : Fin 6, ((1 : Fin 4), x) ∉ Y → ∃ i : Fin 4, a i = x := fun x hx => by
    obtain ⟨x₀, hx₀, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx (by decide : (0 : Fin 4) ≠ 1)
    obtain ⟨i, rfl⟩ := hsurj0 x₀ hx₀.2.1
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (1 : Fin 4) ≠ 0)
    exact ⟨i, (hu (a i) (ha i)).trans (hu x (T.hAdj_symm hx₀)).symm⟩
  have hsurj2 : ∀ x : Fin 6, ((2 : Fin 4), x) ∉ Y → ∃ i : Fin 4, b i = x := fun x hx => by
    obtain ⟨x₀, hx₀, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx (by decide : (0 : Fin 4) ≠ 2)
    obtain ⟨i, rfl⟩ := hsurj0 x₀ hx₀.2.1
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (2 : Fin 4) ≠ 0)
    exact ⟨i, (hu (b i) (hb i)).trans (hu x (T.hAdj_symm hx₀)).symm⟩
  have hsurj3 : ∀ x : Fin 6, ((3 : Fin 4), x) ∉ Y → ∃ i : Fin 4, c i = x := fun x hx => by
    obtain ⟨x₀, hx₀, _⟩ := T.existsUnique_hAdj_in_group hY h8 hx (by decide : (0 : Fin 4) ≠ 3)
    obtain ⟨i, rfl⟩ := hsurj0 x₀ hx₀.2.1
    obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (hv0_notY i) (by decide : (3 : Fin 4) ≠ 0)
    exact ⟨i, (hu (c i) (hc i)).trans (hu x (T.hAdj_symm hx₀)).symm⟩
  -- For each `i : Fin 4`, define the 3 blocks `B_ab i`, `B_ac i`, `B_bc i` containing
  -- `(a i, b i)`, `(a i, c i)`, `(b i, c i)` respectively, and their group-0 index `p_ab i, p_ac i, p_bc i : Fin 4`.
  let Bab (i : Fin 4) : Fin 36 := T.blockOf (1, a i) (2, b i) (by simp)
  let Bac (i : Fin 4) : Fin 36 := T.blockOf (1, a i) (3, c i) (by simp)
  let Bbc (i : Fin 4) : Fin 36 := T.blockOf (2, b i) (3, c i) (by simp)
  have hBab_disj : ∀ i g, (g, T.blk (Bab i) g) ∉ Y := fun i =>
    T.block_disjoint_Y_of_not_hAdj hY h8 (ha i).2.1 (hb i).2.1 (by simp)
      (fun h => T.hAdj_triangle_free hY h8 (ha i) (hb i) h)
      (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _)
  have hBac_disj : ∀ i g, (g, T.blk (Bac i) g) ∉ Y := fun i =>
    T.block_disjoint_Y_of_not_hAdj hY h8 (ha i).2.1 (hc i).2.1 (by simp)
      (fun h => T.hAdj_triangle_free hY h8 (ha i) (hc i) h)
      (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _)
  have hBbc_disj : ∀ i g, (g, T.blk (Bbc i) g) ∉ Y := fun i =>
    T.block_disjoint_Y_of_not_hAdj hY h8 (hb i).2.1 (hc i).2.1 (by simp)
      (fun h => T.hAdj_triangle_free hY h8 (hb i) (hc i) h)
      (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _)
  -- Extract the group-0 index `Fin 4` of each block:
  let pab (i : Fin 4) : Fin 4 := (hsurj0 (T.blk (Bab i) 0) (hBab_disj i 0)).choose
  let pac (i : Fin 4) : Fin 4 := (hsurj0 (T.blk (Bac i) 0) (hBac_disj i 0)).choose
  let pbc (i : Fin 4) : Fin 4 := (hsurj0 (T.blk (Bbc i) 0) (hBbc_disj i 0)).choose
  have hpab : ∀ i, v0 (pab i) = T.blk (Bab i) 0 := fun i =>
    (hsurj0 (T.blk (Bab i) 0) (hBab_disj i 0)).choose_spec
  have hpac : ∀ i, v0 (pac i) = T.blk (Bac i) 0 := fun i =>
    (hsurj0 (T.blk (Bac i) 0) (hBac_disj i 0)).choose_spec
  have hpbc : ∀ i, v0 (pbc i) = T.blk (Bbc i) 0 := fun i =>
    (hsurj0 (T.blk (Bbc i) 0) (hBbc_disj i 0)).choose_spec
  -- Key Lemma: for each `i`, `{pab i, pac i, pbc i}` are pairwise distinct and all `≠ i`!
  have hpab_ne_i : ∀ i, pab i ≠ i := fun i h => by
    have h0 : T.blk (Bab i) 0 = v0 i := (hpab i).symm.trans (congrArg v0 h)
    rcases ha i with ⟨_, _, b', hb'0, hb'1, _, hb'c⟩
    have hbeq : Bab i = b' := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) (v0 i) (a i)
      exact (hu (Bab i) ⟨h0, T.blockOf_mem_left _ _ _⟩).trans (hu b' ⟨hb'0, hb'1⟩).symm
    subst hbeq
    have h0' : (Y.filter fun z => T.mem z (Sum.inr (Bab i))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hzY hzb; exact hBab_disj i z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
    omega
  have hpac_ne_i : ∀ i, pac i ≠ i := fun i h => by
    have h0 : T.blk (Bac i) 0 = v0 i := (hpac i).symm.trans (congrArg v0 h)
    rcases ha i with ⟨_, _, b', hb'0, hb'1, _, hb'c⟩
    have hbeq : Bac i = b' := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) (v0 i) (a i)
      exact (hu (Bac i) ⟨h0, T.blockOf_mem_left _ _ _⟩).trans (hu b' ⟨hb'0, hb'1⟩).symm
    subst hbeq
    have h0' : (Y.filter fun z => T.mem z (Sum.inr (Bac i))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hzY hzb; exact hBac_disj i z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
    omega
  have hpbc_ne_i : ∀ i, pbc i ≠ i := fun i h => by
    have h0 : T.blk (Bbc i) 0 = v0 i := (hpbc i).symm.trans (congrArg v0 h)
    rcases hb i with ⟨_, _, b', hb'0, hb'2, _, hb'c⟩
    have hbeq : Bbc i = b' := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) (v0 i) (b i)
      exact (hu (Bbc i) ⟨h0, T.blockOf_mem_left _ _ _⟩).trans (hu b' ⟨hb'0, hb'2⟩).symm
    subst hbeq
    have h0' : (Y.filter fun z => T.mem z (Sum.inr (Bbc i))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hzY hzb; exact hBbc_disj i z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
    omega
  have hp_ab_ac : ∀ i, pab i ≠ pac i := fun i h => by
    have hbeq : Bab i = Bac i := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 1 (by decide) (v0 (pab i)) (a i)
      exact (hu (Bab i) ⟨(hpab i).symm, T.blockOf_mem_left _ _ _⟩).trans
        (hu (Bac i) ⟨(h ▸ hpac i).symm, T.blockOf_mem_left _ _ _⟩).symm
    exact T.property_A hY h8 (hv0_notY i) (ha i) (hb i) (hc i)
      (T.blockOf_mem_left (1, a i) (2, b i) (by simp))
      (T.blockOf_mem_right (1, a i) (2, b i) (by simp))
      (by change T.blk (Bab i) 3 = c i; rw [hbeq]; exact T.blockOf_mem_right _ _ _)
  have hp_ab_bc : ∀ i, pab i ≠ pbc i := fun i h => by
    have hbeq : Bab i = Bbc i := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) (v0 (pab i)) (b i)
      exact (hu (Bab i) ⟨(hpab i).symm, T.blockOf_mem_right _ _ _⟩).trans
        (hu (Bbc i) ⟨(h ▸ hpbc i).symm, T.blockOf_mem_left _ _ _⟩).symm
    exact T.property_A hY h8 (hv0_notY i) (ha i) (hb i) (hc i)
      (T.blockOf_mem_left (1, a i) (2, b i) (by simp))
      (T.blockOf_mem_right (1, a i) (2, b i) (by simp))
      (by change T.blk (Bab i) 3 = c i; rw [hbeq]; exact T.blockOf_mem_right _ _ _)
  have hp_ac_bc : ∀ i, pac i ≠ pbc i := fun i h => by
    have hbeq : Bac i = Bbc i := by
      obtain ⟨bb, -, hu⟩ := T.unique_pair 0 3 (by decide) (v0 (pac i)) (c i)
      exact (hu (Bac i) ⟨(hpac i).symm, T.blockOf_mem_right _ _ _⟩).trans
        (hu (Bbc i) ⟨(h ▸ hpbc i).symm, T.blockOf_mem_right _ _ _⟩).symm
    exact T.property_A hY h8 (hv0_notY i) (ha i) (hb i) (hc i)
      (T.blockOf_mem_left (1, a i) (3, c i) (by simp))
      (by change T.blk (Bac i) 2 = b i; rw [hbeq]; exact T.blockOf_mem_left (2, b i) (3, c i) (by simp))
      (T.blockOf_mem_right (1, a i) (3, c i) (by simp))
  -- **Forcing Lemma**: If for some `u : Fin 4` and some `j ≠ u`, `pab j = u`, then
  -- for EVERY `k ≠ u`, `pab k = u`!!
  have hforce_ab : ∀ (u j : Fin 4), j ≠ u → pab j = u → ∀ k : Fin 4, k ≠ u → pab k = u := by
    intro u j hju hju_eq
    -- Look at the group-3 index `l` of `Bab j`: `c l = T.blk (Bab j) 3`.
    obtain ⟨l, hl⟩ := hsurj3 (T.blk (Bab j) 3) (hBab_disj j 3)
    have hlj : l ≠ j := fun h =>
      T.property_A hY h8 (hv0_notY j) (ha j) (hb j) (hc j)
        (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _) (h ▸ hl.symm)
    have hlu : l ≠ u := fun h => by
      rcases hc u with ⟨_, _, b', hb'0, hb'3, _, hb'c⟩
      have hbeq : Bab j = b' := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 3 (by decide) (v0 u) (c u)
        exact (hu (Bab j) ⟨(hju_eq ▸ hpab j).symm, (h ▸ hl).symm⟩).trans (hu b' ⟨hb'0, hb'3⟩).symm
      subst hbeq
      have h0' : (Y.filter fun z => T.mem z (Sum.inr (Bab j))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hzY hzb; exact hBab_disj j z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
      omega
    -- Wait: can `pac l = u`? NO, because `Bab j` ALREADY has `(0, v0 u)` and `(3, c l)`, so `Bac l = Bab j`,
    -- giving `a l = a j` → `l = j`, contradiction!
    have hpac_l_ne : pac l ≠ u := fun h => hlj <| by
      have hbeq : Bab j = Bac l := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 3 (by decide) (v0 u) (c l)
        exact (hu (Bab j) ⟨(hju_eq ▸ hpab j).symm, hl.symm⟩).trans
          (hu (Bac l) ⟨(h ▸ hpac l).symm, T.blockOf_mem_right _ _ _⟩).symm
      have ha_eq : a l = a j :=
        (T.blockOf_mem_left (1, a l) (3, c l) (by simp)).symm.trans
          (by change T.blk (Bac l) 1 = a j; rw [← hbeq]; exact T.blockOf_mem_left (1, a j) (2, b j) (by simp))
      exact ha_inj ha_eq
    -- Similarly, `pbc l ≠ u`!
    have hpbc_l_ne : pbc l ≠ u := fun h => hlj <| by
      have hbeq : Bab j = Bbc l := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 3 (by decide) (v0 u) (c l)
        exact (hu (Bab j) ⟨(hju_eq ▸ hpab j).symm, hl.symm⟩).trans
          (hu (Bbc l) ⟨(h ▸ hpbc l).symm, T.blockOf_mem_right _ _ _⟩).symm
      have hb_eq : b l = b j :=
        (T.blockOf_mem_left (2, b l) (3, c l) (by simp)).symm.trans
          (by change T.blk (Bbc l) 2 = b j; rw [← hbeq]; exact T.blockOf_mem_right (1, a j) (2, b j) (by simp))
      exact hb_inj hb_eq
    -- Since `{pab l, pac l, pbc l} = Finset.univ.erase l` and `u ≠ l`, `u ∈ {pab l, pac l, pbc l}`,
    -- so `pab l = u`!!
    have hpab_l_eq : pab l = u := by
      have h1 := hpab_ne_i l; have h2 := hpac_ne_i l; have h3 := hpbc_ne_i l
      have h4 := hp_ab_ac l; have h5 := hp_ab_bc l; have h6 := hp_ac_bc l
      omega
    -- Now let `m` be the 4th element of `Fin 4` distinct from `u, j, l`.
    -- Repeat the exact same step from `l`: `c l'` of `Bab l` must be `m` (since `l' ∉ {u, l, j}`?
    -- wait: if `l' = j`, then `Bab l` has `(0, v0 u)` and `(3, c j)` so `Bac j = Bab l` → `a j = a l`, impossible?
    -- Wait: NO, if `l' = j`, `Bab l` has `(0, v0 u), (1, a l), (2, b l), (3, c j)`. That's fine!
    -- Even better: for `m`, its `a m` and `b m` can ONLY go into the 3rd `Q`-block through `(0, v0 u)`!
    -- Because `(0, v0 u)` already has `Bab j` (using `a j, b j`) and `Bab l` (using `a l, b l`)!
    -- The remaining 3rd `Q`-block through `(0, v0 u)` MUST use the remaining `a m` and `b m` — so it IS `Bab m`!
    intro k hku
    by_cases hkj : k = j
    · exact hkj ▸ hju_eq
    by_cases hkl : k = l
    · exact hkl ▸ hpab_l_eq
    -- `k` is the 3rd element besides `u, j, l`!
    -- Look at `b_k := T.blockOf (0, v0 u) (1, a k) (by decide)`: it is disjoint from `Y`, so its group-2
    -- vertex is `b m'` for some `m' ∉ {u, j, l}` → `m' = k`!
    let bk := T.blockOf (0, v0 u) (1, a k) (by simp)
    have hbk_notH : ¬ T.hAdj Y (0, v0 u) (1, a k) := fun h => hku <| by
      obtain ⟨_, _, hu⟩ := T.existsUnique_hAdj_in_group hY h8 (hv0_notY u) (by decide : (1 : Fin 4) ≠ 0)
      exact ha_inj ((hu (a k) h).trans (hu (a u) (ha u)).symm)
    have hbk_disj : ∀ g, (g, T.blk bk g) ∉ Y :=
      T.block_disjoint_Y_of_not_hAdj hY h8 (hv0_notY u) (ha k).2.1 (by simp) hbk_notH
        (T.blockOf_mem_left _ _ _) (T.blockOf_mem_right _ _ _)
    obtain ⟨m', hm'⟩ := hsurj2 (T.blk bk 2) (hbk_disj 2)
    have hm'_ne_u : m' ≠ u := fun h => by
      rcases hb u with ⟨_, _, b', hb'0, hb'2, _, hb'c⟩
      have hbeq : bk = b' := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) (v0 u) (b u)
        exact (hu bk ⟨T.blockOf_mem_left _ _ _, (h ▸ hm').symm⟩).trans (hu b' ⟨hb'0, hb'2⟩).symm
      subst hbeq
      have h0' : (Y.filter fun z => T.mem z (Sum.inr bk)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hzY hzb; exact hbk_disj z.1 (by exact (Prod.ext rfl hzb.symm : z = (z.1, T.blk _ z.1)) ▸ hzY)
      omega
    have hm'_ne_j : m' ≠ j := fun h => hkj <| by
      have hbeq : bk = Bab j := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) (v0 u) (b j)
        exact (hu bk ⟨T.blockOf_mem_left _ _ _, (h ▸ hm').symm⟩).trans
          (hu (Bab j) ⟨(hju_eq ▸ hpab j).symm, T.blockOf_mem_right _ _ _⟩).symm
      exact ha_inj ((T.blockOf_mem_right (0, v0 u) (1, a k) (by simp)).symm.trans
        (by change T.blk bk 1 = a j; rw [hbeq]; exact T.blockOf_mem_left (1, a j) (2, b j) (by simp)))
    have hm'_ne_l : m' ≠ l := fun h => hkl <| by
      have hbeq : bk = Bab l := by
        obtain ⟨bb, -, hu⟩ := T.unique_pair 0 2 (by decide) (v0 u) (b l)
        exact (hu bk ⟨T.blockOf_mem_left _ _ _, (h ▸ hm').symm⟩).trans
          (hu (Bab l) ⟨(hpab_l_eq ▸ hpab l).symm, T.blockOf_mem_right _ _ _⟩).symm
      exact ha_inj ((T.blockOf_mem_right (0, v0 u) (1, a k) (by simp)).symm.trans
        (by change T.blk bk 1 = a l; rw [hbeq]; exact T.blockOf_mem_left (1, a l) (2, b l) (by simp)))
    have hm'_eq_k : m' = k := by
      omega
    -- So `bk = Bab k`, hence `v0 u = T.blk (Bab k) 0 = v0 (pab k)`!
    have hbeq : bk = Bab k :=
      T.blockOf_unique (by simp) (T.blockOf_mem_right (0, v0 u) (1, a k) (by simp)) (hm'_eq_k ▸ hm'.symm)
    exact hv0_inj ((hpab k).trans (by rw [← hbeq]; exact T.blockOf_mem_left (0, v0 u) (1, a k) (by simp)))
  -- **THE FINALE (3 LINES!)**:
  -- Let `u := pab 0` (`u ≠ 0`). By `hforce_ab`, `pab k = u` for all `k ≠ u`.
  -- Now let `u' := pab u` (`u' ≠ u`). By `hforce_ab`, `pab k = u'` for all `k ≠ u'`.
  -- Pick `k ∈ Fin 4` distinct from `u` and `u'` (there are 2 such `k`!).
  -- Then `u = pab k = u'`, contradicting `u' ≠ u`!!
  let u : Fin 4 := pab 0
  have h0u : (0 : Fin 4) ≠ u := (hpab_ne_i 0).symm
  let u' : Fin 4 := pab u
  have hu'u : u' ≠ u := hpab_ne_i u
  obtain ⟨k, hku, hku'⟩ : ∃ k : Fin 4, k ≠ u ∧ k ≠ u' := by
    generalize hu : u = x, hu' : u' = y
    fin_cases x <;> fin_cases y <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  have h1 : pab k = u := hforce_ab u 0 h0u rfl k hku
  have h2 : pab k = u' := hforce_ab u' u hu'u.symm rfl k hku'
  exact hu'u (h2.symm.trans h1)

end NoSizeEight

/-- **Stinson Lemma 5**: No `TD(4, 6)` contains an even subset of size 12 that is not a union of
two groups. -/
lemma no_evenSubset_twelve_not_groupUnion {Y : Finset Pt} (hY : T.IsEvenSubset Y)
    (h12 : Y.card = 12) (hnot : ¬ IsEvenGroupUnion Y) : False := by
  let a : Fin 4 → ℕ := fun g => (Y.filter fun p => p.1 = g).card
  have ha_le : ∀ g, a g ≤ 6 := fun g => by
    have hsub := Finset.filter_subset_filter (fun p : Pt => p.1 = g) (Finset.subset_univ Y)
    have hc := Finset.card_le_card hsub
    have h6 : (Finset.univ.filter fun p : Pt => p.1 = g).card = 6 := by simpa only [filter_mem_inl] using T.card_block (Sum.inl g)
    exact hc.trans_eq h6
  have ha_even : ∀ g, Even (a g) := fun g => by simpa only [a, filter_mem_inl] using hY (Sum.inl g)
  have hsum : a 0 + a 1 + a 2 + a 3 = 12 := by
    rw [← Fin.sum_univ_four]
    rw [← h12, ← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  -- If `a g ∈ {0, 6}` for all `g`, then `Y` IS an even group union!
  have hnot_all06 : ∃ g : Fin 4, a g ≠ 0 ∧ a g ≠ 6 := by
    by_contra hall
    push Not at hall
    apply hnot
    let S : Finset (Fin 4) := Finset.univ.filter fun g => a g = 6
    have hS2 : S.card = 2 := by
      have h6 : ∑ g : Fin 4, a g = 6 * S.card := by
        calc ∑ g : Fin 4, a g
            = ∑ g : Fin 4, if a g = 6 then 6 else 0 := by
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases h0 : a g = 0
              · simp [h0]
              · simp [hall g h0]
          _ = 6 * S.card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                mul_comm]
      rw [Fin.sum_univ_four] at h6
      omega
    refine ⟨S, ⟨1, by omega⟩, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hp
      by_contra hne6
      have h0 : a p.1 = 0 := by
        by_contra hne0; exact hne6 (hall p.1 hne0)
      have : p ∈ Y.filter fun q => q.1 = p.1 := Finset.mem_filter.mpr ⟨hp, rfl⟩
      have : 0 < a p.1 := Finset.card_pos.mpr ⟨p, this⟩
      omega
    · intro h6
      have hsub : Y.filter (fun q => q.1 = p.1) ⊆ Finset.univ.filter (fun q : Pt => q.1 = p.1) :=
        Finset.filter_subset_filter _ (Finset.subset_univ Y)
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        have hc : (Finset.univ.filter fun q : Pt => q.1 = p.1).card = 6 := by simpa only [filter_mem_inl] using T.card_block (Sum.inl p.1)
        change (Y.filter fun q => q.1 = p.1).card = 6 at h6
        omega)
      have hmem : p ∈ Finset.univ.filter fun q : Pt => q.1 = p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).1
  -- Therefore there exist `g₁ ≠ g₂` with `a g₁ + a g₂ = 8 ∨ a g₁ + a g₂ = 10`!
  obtain ⟨g₁, g₂, hne, hsum_pair⟩ : ∃ g₁ g₂ : Fin 4, g₁ ≠ g₂ ∧ (a g₁ + a g₂ = 8 ∨ a g₁ + a g₂ = 10) := by
    rcases ha_even 0 with ⟨k0, hk0⟩; rcases ha_even 1 with ⟨k1, hk1⟩
    rcases ha_even 2 with ⟨k2, hk2⟩; rcases ha_even 3 with ⟨k3, hk3⟩
    have h0 := ha_le 0; have h1 := ha_le 1; have h2 := ha_le 2; have h3 := ha_le 3
    rcases hnot_all06 with ⟨g, hg0, hg6⟩
    by_cases c01 : a 0 + a 1 = 8 ∨ a 0 + a 1 = 10
    · exact ⟨0, 1, by decide, c01⟩
    by_cases c02 : a 0 + a 2 = 8 ∨ a 0 + a 2 = 10
    · exact ⟨0, 2, by decide, c02⟩
    by_cases c03 : a 0 + a 3 = 8 ∨ a 0 + a 3 = 10
    · exact ⟨0, 3, by decide, c03⟩
    by_cases c12 : a 1 + a 2 = 8 ∨ a 1 + a 2 = 10
    · exact ⟨1, 2, by decide, c12⟩
    by_cases c13 : a 1 + a 3 = 8 ∨ a 1 + a 3 = 10
    · exact ⟨1, 3, by decide, c13⟩
    by_cases c23 : a 2 + a 3 = 8 ∨ a 2 + a 3 = 10
    · exact ⟨2, 3, by decide, c23⟩
    exfalso
    have hg : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases hg with rfl | rfl | rfl | rfl <;> omega
  -- Take `Y' = symmDiff Y (G_{g₁} ∪ G_{g₂})`: an even subset of size `24 - 2*(a g₁ + a g₂) ∈ {4, 8}`!
  let G12 : Finset Pt := Finset.univ.filter fun p : Pt => p.1 = g₁ ∨ p.1 = g₂
  let Y' : Finset Pt := symmDiff Y G12
  have hY' : T.IsEvenSubset Y' := T.isEvenSubset_symmDiff hY (T.isEvenSubset_twoGroups hne)
  have hG12_card : G12.card = 12 := by
    have hunion : G12 = (Finset.univ.filter fun p : Pt => p.1 = g₁) ∪
        (Finset.univ.filter fun p : Pt => p.1 = g₂) := by
      ext p; simp [G12]
    rw [hunion, Finset.card_union_of_disjoint]
    · have h1 : (Finset.univ.filter fun p : Pt => p.1 = g₁).card = 6 := T.card_block (Sum.inl g₁)
      have h2 : (Finset.univ.filter fun p : Pt => p.1 = g₂).card = 6 := T.card_block (Sum.inl g₂)
      omega
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hinter_card : (Y ∩ G12).card = a g₁ + a g₂ := by
    have hunion : Y ∩ G12 = (Y.filter fun p => p.1 = g₁) ∪ (Y.filter fun p => p.1 = g₂) := by
      ext p; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, G12]; tauto
    rw [hunion, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hY'_card : Y'.card + 2 * (a g₁ + a g₂) = 24 := by
    have h1 : Y' = (Y \ G12) ∪ (G12 \ Y) := rfl
    rw [h1, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have ha' := Finset.card_sdiff_add_card_inter Y G12
    have hb' := Finset.card_sdiff_add_card_inter G12 Y
    rw [Finset.inter_comm] at hb'
    omega
  rcases hsum_pair with h8' | h10'
  · exact T.no_evenSubset_eight hY' (by omega)
  · have h4 : Y'.card = 4 := by omega
    have hne' : Y'.Nonempty := Finset.card_pos.mp (by omega)
    rcases T.evenSubset_card_eq_eight_or_twelve hY' hne' (by omega) with h | h <;> omega

/-- **Stinson (1984) Main Theorem**: There does not exist a `TD(4, 6)` (equivalently, no pair of
mutually orthogonal Latin squares of order 6). -/
theorem not_nonempty_td46 : ¬ Nonempty TD46 := by
  rintro ⟨T⟩
  obtain ⟨Y, hY, hnot⟩ := T.exists_evenSubset_not_evenGroupUnion
  have hY_ne : Y.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnot ⟨∅, by decide, by simp [hemp]⟩
  have hY_ne_univ : Y ≠ Finset.univ := by
    intro huniv
    exact hnot ⟨Finset.univ, by decide, by simp [huniv]⟩
  by_cases hle : Y.card ≤ 12
  · rcases T.evenSubset_card_eq_eight_or_twelve hY hY_ne hle with h8 | h12
    · exact T.no_evenSubset_eight hY h8
    · exact T.no_evenSubset_twelve_not_groupUnion hY h12 hnot
  · let Yc := Yᶜ
    have hYc : T.IsEvenSubset Yc := T.isEvenSubset_compl hY
    have hYc_card : Yc.card = 24 - Y.card := by
      have h := Finset.card_add_card_compl Y
      have h24 : Fintype.card Pt = 24 := by decide
      rw [h24] at h
      change Y.card + Yc.card = 24 at h
      omega
    have hYc_ne : Yc.Nonempty := Finset.card_pos.mp (by
      have hlt : Y.card < 24 := by
        have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hY_ne_univ)
        simpa using h
      omega)
    have hYc_not : ¬ IsEvenGroupUnion Yc := by
      rintro ⟨S, hSev, hYS⟩
      apply hnot
      refine ⟨Sᶜ, ?_, ?_⟩
      · have h := Finset.card_add_card_compl S
        rcases hSev with ⟨r, hr⟩
        exact ⟨2 - r, by rw [Fintype.card_fin] at h; omega⟩
      · ext p
        have hmem : p ∈ Yc ↔ p.1 ∈ S := by rw [hYS]; simp
        simp only [Yc, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        tauto
    rcases T.evenSubset_card_eq_eight_or_twelve hYc hYc_ne (by omega) with h8 | h12
    · exact T.no_evenSubset_eight hYc h8
    · exact T.no_evenSubset_twelve_not_groupUnion hYc h12 hYc_not

end TD46


/-- A Latin square of order `n`: every row and every column is a bijection `Fin n → Fin n`. -/
def IsLatinSquare {n : Nat} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j))

/-- Two squares of order `n` are mutually orthogonal if the pair map `(i, j) ↦ (L₁ i j, L₂ i j)`
is a bijection on `Fin n × Fin n`. -/
def AreOrthogonal {n : Nat} (L₁ L₂ : Fin n → Fin n → Fin n) : Prop :=
  Function.Bijective (fun p : Fin n × Fin n => (L₁ p.1 p.2, L₂ p.1 p.2))

/-- **Euler's 36 Officers Problem (Stinson 1984)**:
There does not exist a pair of mutually orthogonal Latin squares of order 6. -/
theorem not_exists_orthogonal_latin_squares_six :
    ¬ ∃ (L₁ L₂ : Fin 6 → Fin 6 → Fin 6),
      IsLatinSquare L₁ ∧ IsLatinSquare L₂ ∧ AreOrthogonal L₁ L₂ := by
  rintro ⟨L₁, L₂, ⟨hL₁r, hL₁c⟩, ⟨hL₂r, hL₂c⟩, horth⟩
  let e : Fin 6 × Fin 6 ≃ Fin 36 := finProdFinEquiv
  let f : Fin 6 × Fin 6 → Fin 4 → Fin 6 := fun p g =>
    match g with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
    | ⟨2, _⟩ => L₁ p.1 p.2
    | ⟨3, _⟩ => L₂ p.1 p.2
  have huniq : ∀ (g₁ g₂ : Fin 4), g₁ ≠ g₂ → ∀ (x₁ x₂ : Fin 6),
      ∃! p : Fin 6 × Fin 6, f p g₁ = x₁ ∧ f p g₂ = x₂ := by
    intro g₁ g₂ hne x₁ x₂
    have helper : ∀ (φ : Fin 6 × Fin 6 → Fin 6 × Fin 6), Function.Bijective φ →
        ∀ (a b : Fin 6), ∃! p : Fin 6 × Fin 6, (φ p).1 = a ∧ (φ p).2 = b := by
      intro φ hφ a b
      obtain ⟨p, hp⟩ := hφ.2 (a, b)
      refine ⟨p, ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, fun q ⟨hq1, hq2⟩ => ?_⟩
      exact hφ.1 ((Prod.ext hq1 hq2).trans hp.symm)
    fin_cases g₁ <;> fin_cases g₂ <;> dsimp only [f]
    · exact absurd rfl hne
    · exact ⟨(x₁, x₂), ⟨rfl, rfl⟩, fun q ⟨h1, h2⟩ => Prod.ext h1 h2⟩
    · obtain ⟨j, hj⟩ := (hL₁r x₁).2 x₂
      exact ⟨(x₁, j), ⟨rfl, hj⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext h1 ((hL₁r x₁).1 (by rw [h1] at h2; exact h2.trans hj.symm))⟩
    · obtain ⟨j, hj⟩ := (hL₂r x₁).2 x₂
      exact ⟨(x₁, j), ⟨rfl, hj⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext h1 ((hL₂r x₁).1 (by rw [h1] at h2; exact h2.trans hj.symm))⟩
    · exact ⟨(x₂, x₁), ⟨rfl, rfl⟩, fun q ⟨h1, h2⟩ => Prod.ext h2 h1⟩
    · exact absurd rfl hne
    · obtain ⟨i, hi⟩ := (hL₁c x₁).2 x₂
      exact ⟨(i, x₁), ⟨rfl, hi⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext ((hL₁c x₁).1 (by rw [h1] at h2; exact h2.trans hi.symm)) h1⟩
    · obtain ⟨i, hi⟩ := (hL₂c x₁).2 x₂
      exact ⟨(i, x₁), ⟨rfl, hi⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext ((hL₂c x₁).1 (by rw [h1] at h2; exact h2.trans hi.symm)) h1⟩
    · obtain ⟨j, hj⟩ := (hL₁r x₂).2 x₁
      exact ⟨(x₂, j), ⟨hj, rfl⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext h2 ((hL₁r x₂).1 (by rw [h2] at h1; exact h1.trans hj.symm))⟩
    · obtain ⟨i, hi⟩ := (hL₁c x₂).2 x₁
      exact ⟨(i, x₂), ⟨hi, rfl⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext ((hL₁c x₂).1 (by rw [h2] at h1; exact h1.trans hi.symm)) h2⟩
    · exact absurd rfl hne
    · exact helper (fun p : Fin 6 × Fin 6 => (L₁ p.1 p.2, L₂ p.1 p.2)) horth x₁ x₂
    · obtain ⟨j, hj⟩ := (hL₂r x₂).2 x₁
      exact ⟨(x₂, j), ⟨hj, rfl⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext h2 ((hL₂r x₂).1 (by rw [h2] at h1; exact h1.trans hj.symm))⟩
    · obtain ⟨i, hi⟩ := (hL₂c x₂).2 x₁
      exact ⟨(i, x₂), ⟨hi, rfl⟩, fun q ⟨h1, h2⟩ =>
        Prod.ext ((hL₂c x₂).1 (by rw [h2] at h1; exact h1.trans hi.symm)) h2⟩
    · have horth' : Function.Bijective (fun p : Fin 6 × Fin 6 => (L₂ p.1 p.2, L₁ p.1 p.2)) :=
        (Equiv.prodComm (Fin 6) (Fin 6)).bijective.comp horth
      exact helper (fun p : Fin 6 × Fin 6 => (L₂ p.1 p.2, L₁ p.1 p.2)) horth' x₁ x₂
    · exact absurd rfl hne
  refine TD46.not_nonempty_td46 ⟨⟨fun b => f (e.symm b), ?_⟩⟩
  intro g₁ g₂ hne x₁ x₂
  obtain ⟨p, hp, hp_uniq⟩ := huniq g₁ g₂ hne x₁ x₂
  refine ⟨e p, ?_, ?_⟩
  · simpa using hp
  · intro b hb
    have hpb : e.symm b = p := hp_uniq (e.symm b) hb
    exact (e.apply_symm_apply b).symm.trans (congrArg e hpb)

end Stinson1984

/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VIII)
-/

module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Convex hulls of compact subsets of the plane

This file proves that the convex hull `convexHull ℝ K` of a compact set `K : Set ℂ` is again
compact, hence closed, and it records the strict separation that Conway's Separation Lemma needs:
a point outside a compact convex hull is strictly separated from it by the real part of a real
linear functional on the plane. Mathlib has no such result for `ℂ`, so the proof is self-contained:

* `Conway.card_le_three_of_affineIndependent`: the real vector space `ℝ × ℂ` has dimension three,
  so an affine-independent family of points of `ℂ`, homogenized into `ℝ × ℂ`, has three indices at
  most;
* `Conway.probabilitySimplex n` is the compact simplex of non-negative weights summing to one and
  `Conway.continuous_barycentre` is the barycentre map `(w, z) ↦ ∑ i, w i • z i` on it;
* `Conway.convexHull_eq_image` writes `convexHull ℝ K` as the image of the compact set
  `probabilitySimplex 3 ×ˢ {y : Fin 3 → ℂ | ∀ i, y i ∈ K}`, whence `Conway.isCompact_convexHull`
  by Tychonoff's theorem and `Conway.isClosed_convexHull` by Hausdorffness of `ℂ`;
* `Conway.exists_lt_re_of_not_mem_convexHull` applies the geometric Hahn-Banach theorem
  `geometric_hahn_banach_closed_point` to the closed convex set `convexHull ℝ K` and represents the
  resulting functional `f : ℂ →L[ℝ] ℝ` as `v ↦ (a * v).re`.
-/

open Set Filter TopologicalSpace Metric Convexity
open scoped BigOperators

@[expose] public section

namespace Conway

noncomputable section

/-- The real vector space `ℝ` has rank one over itself. -/
private theorem finrank_real : Module.finrank ℝ ℝ = 1 :=
  finrank_eq_one _ one_ne_zero fun w => ⟨w, by simp [smul_eq_mul]⟩

/-- The real vector space `ℝ × ℂ` has dimension three. -/
private theorem finrank_prod_complex : Module.finrank ℝ (ℝ × ℂ) = 3 := by
  rw [Module.finrank_prod, finrank_real, Complex.finrank_real_complex]

/-- An affine-independent family of points of the plane has at most three indices: homogenizing it
to the linearly independent family `(1, z i)` of the three dimensional space `ℝ × ℂ` bounds it by
the dimension. -/
private theorem card_le_three_of_affineIndependent {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : AffineIndependent ℝ z) : Fintype.card ι ≤ 3 := by
  have key : LinearIndependent ℝ fun i : ι => ((1 : ℝ), z i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∑ i : ι, g i = 0 := by
      simpa [Prod.fst_sum, smul_eq_mul] using congr_arg Prod.fst hg
    have h2 : ∑ i : ι, g i • z i = (0 : ℂ) := by
      simpa [Prod.snd_sum, smul_eq_mul] using congr_arg Prod.snd hg
    have h0 : (Finset.univ : Finset ι).weightedVSub z g = (0 : ℂ) := by
      rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset ι) h1]
      exact h2
    exact fun i => hz Finset.univ g h1 h0 i (Finset.mem_univ i)
  have := LinearIndependent.fintype_card_le_finrank (b := fun i : ι => ((1 : ℝ), z i)) key
  rwa [finrank_prod_complex] at this

/-- `Conway.probabilitySimplex n` is the set of weight vectors of convex combinations of `n`
points: the standard closed `(n-1)`-simplex `{w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}`. -/
def probabilitySimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- `Conway.probabilitySimplex n` is closed: it is the intersection of the closed half-spaces
`0 ≤ w i` with the closed hyperplane `∑ i, w i = 1`. -/
private theorem isClosed_probabilitySimplex (n : ℕ) : IsClosed (probabilitySimplex n) := by
  have h1 : IsClosed {w : Fin n → ℝ | ∀ i, 0 ≤ w i} := by
    have h : {w : Fin n → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin n, {w : Fin n → ℝ | (0 : ℝ) ≤ w i} := by
      ext w
      simp
    rw [h]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const : Continuous fun _ : Fin n → ℝ => (0 : ℝ)) (continuous_apply i)
  have h2 : IsClosed {w : Fin n → ℝ | ∑ i, w i = (1 : ℝ)} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have h : probabilitySimplex n =
      {w : Fin n → ℝ | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = (1 : ℝ)} := rfl
  rw [h]
  exact h1.inter h2

/-- `Conway.probabilitySimplex n` is compact: by Tychonoff's theorem it is a closed subset of the
compact cube `(Icc 0 1)^(Fin n)`. -/
private theorem isCompact_probabilitySimplex (n : ℕ) : IsCompact (probabilitySimplex n) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_pi_infinite (s := fun _ : Fin n => Icc (0 : ℝ) 1) fun _ => isCompact_Icc)
    (isClosed_probabilitySimplex n) ?_
  rintro w ⟨hw0, hw1⟩ i
  exact ⟨hw0 i, (Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)).trans hw1.le⟩

/-- The barycentre map `(w, z) ↦ ∑ i, w i • z i` from weight vectors and tuples of points into `ℂ`
is continuous. -/
private theorem continuous_barycentre (n : ℕ) :
    Continuous fun p : (Fin n → ℝ) × (Fin n → ℂ) => ∑ i : Fin n, p.1 i • p.2 i :=
  continuous_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

/-- A sum over the index type `ι` equals the sum over the larger index type `κ` along an embedding,
for any extension of the summand that vanishes outside of the range of the embedding. -/
private theorem sum_embedding_pad {ι κ β : Type*} [AddCommMonoid β] [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) {f : ι → β} (g : κ → β) (h1 : ∀ i, g (e i) = f i)
    (h2 : ∀ k, k ∉ Finset.univ.map e → g k = 0) : ∑ k : κ, g k = ∑ i : ι, f i := by
  classical
  calc ∑ k : κ, g k
      = ∑ k ∈ Finset.univ.map e, g k :=
        ((Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _)
          (fun k hk => h2 k ((Finset.mem_sdiff.mp hk).2)) fun _ _ => rfl)).symm
    _ = ∑ k ∈ Finset.univ, g (e k) := Finset.sum_map Finset.univ e g
    _ = ∑ i : ι, f i := Finset.sum_congr rfl fun i _ => h1 i

/-- Every convex combination of points of the non-empty set `K` that is indexed by at most three
indices is a convex combination of three points of `K`: extend the weights by zeros and the points
by any fixed point of `K`. -/
private theorem exists_sum_three {ι : Type*} [Fintype ι] {K : Set ℂ}
    (hι : Fintype.card ι ≤ 3) (hK : K.Nonempty) {z : ι → ℂ} (hz : Set.range z ⊆ K) {w : ι → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    ∃ (v : Fin 3 → ℝ) (y : Fin 3 → ℂ), v ∈ probabilitySimplex 3 ∧
      (∀ i : Fin 3, y i ∈ K) ∧ ∑ i : Fin 3, v i • y i = ∑ i : ι, w i • z i := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin 3) := by
    refine Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin 3) ?_
    rw [Fintype.card_fin]
    exact hι
  obtain ⟨z₀, hz₀⟩ := hK
  let v : Fin 3 → ℝ := fun j => if h : (∃ i : ι, e i = j) then w (Classical.choose h) else 0
  let y : Fin 3 → ℂ := fun j => if h : (∃ i : ι, e i = j) then z (Classical.choose h) else z₀
  have hv : ∀ j : Fin 3, v j = if h : (∃ i : ι, e i = j) then w (Classical.choose h) else 0 :=
    fun j => rfl
  have hy : ∀ j : Fin 3, y j = if h : (∃ i : ι, e i = j) then z (Classical.choose h) else z₀ :=
    fun j => rfl
  have hve : ∀ i : ι, v (e i) = w i := fun i => by
    have h : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
    rw [hv, dite_eq_left h]
    exact congr_arg w (e.injective (Classical.choose_spec h))
  have hye : ∀ i : ι, y (e i) = z i := fun i => by
    have h : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
    rw [hy, dite_eq_left h]
    exact congr_arg z (e.injective (Classical.choose_spec h))
  have hv0 : ∀ j : Fin 3, 0 ≤ v j := fun j => by
    by_cases h : ∃ i : ι, e i = j
    · rw [hv, dite_eq_left h]
      exact hw₀ _
    · rw [hv, dite_eq_right h]
  have hyK : ∀ j : Fin 3, y j ∈ K := fun j => by
    by_cases h : ∃ i : ι, e i = j
    · rw [hy, dite_eq_left h]
      exact hz (Set.mem_range_self (Classical.choose h))
    · rw [hy, dite_eq_right h]
      exact hz₀
  have hmn : ∀ j : Fin 3, j ∉ Finset.univ.map e → ¬ ∃ i : ι, e i = j := fun j hj ⟨i, hi⟩ =>
    hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have hv1 : ∑ j : Fin 3, v j = 1 := by
    rw [sum_embedding_pad e v hve (fun j hj => by rw [hv, dite_eq_right (hmn j hj)]), hw₁]
  have hsum : ∑ j : Fin 3, v j • y j = ∑ i : ι, w i • z i :=
    sum_embedding_pad e (fun j => v j • y j) (fun i => by rw [hve, hye])
      (fun j hj => by rw [hv, dite_eq_right (hmn j hj), zero_smul])
  exact ⟨v, y, ⟨hv0, hv1⟩, hyK, hsum⟩

/-- The convex hull of the non-empty set `K : Set ℂ` is the image of the compact space
`probabilitySimplex 3 ×ˢ {y : Fin 3 → ℂ | ∀ i, y i ∈ K}` under the barycentre map, by Carathéodory's
theorem and the three dimensional bound `Conway.card_le_three_of_affineIndependent`. -/
theorem convexHull_eq_image {K : Set ℂ} (hK : K.Nonempty) :
    convexHull ℝ K =
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℂ) => ∑ i : Fin 3, p.1 i • p.2 i) ''
        (probabilitySimplex 3 ×ˢ {y : Fin 3 → ℂ | ∀ i, y i ∈ K}) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι, _, z, w, hz, hAff, hw₀, hw₁, hw₂⟩ := eq_pos_convex_span_of_mem_convexHull hx
    obtain ⟨v, y, hv, hy, hsum⟩ :=
      exists_sum_three (card_le_three_of_affineIndependent hAff) hK hz (fun i => (hw₀ i).le) hw₁
    refine ⟨⟨v, y⟩, ⟨hv, hy⟩, ?_⟩
    have hβ : (fun p : (Fin 3 → ℝ) × (Fin 3 → ℂ) => ∑ i : Fin 3, p.1 i • p.2 i) (v, y) =
        ∑ i : Fin 3, v i • y i := rfl
    rw [hβ, hsum, hw₂]
  · rintro _ ⟨⟨v, y⟩, ⟨hv, hy⟩, rfl⟩
    refine (convex_convexHull ℝ K).sum_mem (fun i _ => hv.1 i) hv.2 fun i _ =>
      subset_convexHull ℝ K (hy i)

/-- The convex hull of a compact subset of the complex plane is compact: by
`Conway.convexHull_eq_image` it is the continuous image of the compact space
`probabilitySimplex 3 ×ˢ K^(Fin 3)`, itself compact by Tychonoff's theorem. -/
theorem isCompact_convexHull {K : Set ℂ} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  rcases eq_empty_or_nonempty K with rfl | hne
  · simp
  · rw [convexHull_eq_image hne]
    refine IsCompact.image
      (IsCompact.prod (isCompact_probabilitySimplex 3)
        (isCompact_pi_infinite (s := fun _ : Fin 3 => K) fun _ => hK))
      (continuous_barycentre 3)

/-- The convex hull of a compact subset of the complex plane is closed: it is compact
(`Conway.isCompact_convexHull`) inside the Hausdorff space `ℂ`. -/
theorem isClosed_convexHull {K : Set ℂ} (hK : IsCompact K) : IsClosed (convexHull ℝ K) :=
  (isCompact_convexHull hK).isClosed

/-- Every real linear functional on `ℂ` is the real part of multiplication by a complex number. -/
private theorem exists_eq_smul_re (f : ℂ →L[ℝ] ℝ) : ∃ a : ℂ, ∀ v : ℂ, f v = (a * v).re := by
  refine ⟨(f 1 : ℂ) - Complex.I * (f Complex.I : ℂ), fun v => ?_⟩
  have h1 : f v = v.re * f 1 + v.im * f Complex.I := by
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by simp
    rw [hv, map_add, map_smulₛₗ, map_smulₛₗ]
    simp
  have hre : ((f 1 : ℂ) - Complex.I * (f Complex.I : ℂ)).re = f 1 := by simp
  have him : ((f 1 : ℂ) - Complex.I * (f Complex.I : ℂ)).im = -(f Complex.I) := by simp
  have h2 : (((f 1 : ℂ) - Complex.I * (f Complex.I : ℂ)) * v).re =
      v.re * f 1 + v.im * f Complex.I := by
    rw [Complex.mul_re, hre, him]
    ring
  exact h1.trans h2.symm

/-- Conway's Separation Lemma, VIII.1: a point outside the convex hull of a compact set `K : Set ℂ`
is strictly separated from `K` by a complex line, i.e. there is `a : ℂ` with
`(a * w).re < (a * z).re` for every `w ∈ K`. -/
theorem exists_lt_re_of_not_mem_convexHull {K : Set ℂ} (hK : IsCompact K) {z : ℂ}
    (hz : z ∉ convexHull ℝ K) : ∃ a : ℂ, ∀ w ∈ K, (a * w).re < (a * z).re := by
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) (isClosed_convexHull hK) hz
  obtain ⟨a, ha⟩ := exists_eq_smul_re f
  refine ⟨a, fun w hw => ?_⟩
  rw [← ha w, ← ha z]
  exact lt_trans (hf _ (subset_convexHull ℝ K hw)) hu

end
end Conway

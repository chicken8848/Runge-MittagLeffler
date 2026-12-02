/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §6)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Trigonometric
public import Conway.Ex75c

/-!
# Conway *Functions of One Complex Variable I*, VII.6: examples and applications

This file formalizes Exercises 1--3 of Conway Chapter VII Section 6, following the handwritten
solution set (`CA7.pdf`) whose LaTeX version is `pdf/sol76.tex`.  Everything is derived from
Euler's product (Conway VII.6.2), which is Mathlib's `Complex.tendsto_euler_sin_prod`, by
splitting the factors into even and odd denominators:

* `Conway.eulerF` and `Conway.sin_pi_mul_eq`: Euler's product as `Conway.prodFunLimit`;
* `Conway.range_two_mul_add_one`: the finite partition
  `{0,…,2N} = {2k | k ≤ N} ⊔ {2k+1 | k < N}`, and the resulting split
  `Conway.prodFunLimit_eulerF_split`;
* `Conway.oddProd`: the product `∏ k, (1 - w²/(2k+1)²)` over the odd integers, with
  `Conway.continuous_oddProd`, and `Conway.oddProd_eq_cos`, which identifies it with `cos (πw/2)`;
* `Conway.cos_pi_mul_eq_tprod`: **Exercise 1**, `cos πz = ∏ n, (1 - 4z²/(2n-1)²)`;
* `Conway.sinh_eq_tprod`, `Conway.cosh_eq_tprod`: **Exercise 2**;
* `Conway.cos_pi_div_four_sub_sin_eq_tprod`: **Exercise 3**.

As in `Conway.Ex75` the infinite products of Conway's Definition 5.1 are written as limits of the
partial products `∏ k < N` (`Conway.prodFun`, `Conway.prodFunLimit`); the bookkeeping identity of
the handwritten solution is the finite `Conway.range_two_mul_add_one`, the factors are re-read at
other points with `Conway.prodFunLimit_congr`, and the passage from
`sin πw = 2 sin (πw/2) · oddProd w` to `oddProd = cos (π·/2)` uses only that continuous functions
which agree on a dense set agree (`Conway.continuous_oddProd`, `Conway.oddProd_eq_cos`, with the
density supplied by `Conway.dense_sin_pi_div_two_ne_zero`).

Exercise 4 (Wallis's formula) is in `Conway.Ex76w`.
-/

open Set Filter TopologicalSpace Metric
open scoped BigOperators Topology Real

@[expose] public section

namespace Conway

noncomputable section

/-! ## The `p`-series `Σ (n+1)⁻²` -/

/-- The convergent series `Σ' k, ((k+1)²)⁻¹` of real numbers. -/
theorem summable_inv_shift_sq : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have h2 : (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) = fun k ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    funext fun k ↦ by push_cast; rfl
  rw [h2]
  exact h.comp_injective Nat.succ_injective

/-- The norm of `(2k+1 : ℂ)` is the real number `2k+1`. -/
theorem norm_two_mul_add_one (k : ℕ) : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
  have h : (2 * (k : ℂ) + 1 : ℂ) = ((2 * (k : ℕ) + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_natCast]
  norm_cast

/-- `2k+1 ≠ 0` in `ℂ`. -/
theorem two_mul_nat_add_one_ne_zero (k : ℕ) : (2 * (k : ℂ) + 1) ≠ 0 := by
  have h : (2 * (k : ℂ) + 1 : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h, Nat.cast_ne_zero]
  omega

/-- The estimate which makes the product over the odd integers converge:
`‖z²/(2k+1)²‖ ≤ r²/(k+1)²` for `‖z‖ ≤ r`. -/
theorem norm_sq_div_two_mul_add_one_sq_le (z : ℂ) (k : ℕ) {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖z ^ 2 / (2 * (k : ℂ) + 1) ^ 2‖ ≤ r ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have h1 : ‖((2 : ℂ) * (k : ℂ) + 1) ^ 2‖ = (2 * (k : ℝ) + 1) ^ 2 := by
    rw [norm_pow, norm_two_mul_add_one]
  have h2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h3 : ((2 * (k : ℝ) + 1) ^ 2)⁻¹ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 2)
  have hpos : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by positivity
  have hpos' : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  have h5 : ‖z‖ ^ 2 * ((2 * (k : ℝ) + 1) ^ 2)⁻¹ ≤ ‖z‖ ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left h3 (pow_nonneg (norm_nonneg z) 2)
  have h6 : ‖z‖ ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ ≤ r ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) (inv_pos.mpr hpos').le
  rw [norm_div, norm_pow, h1, div_eq_mul_inv]
  exact h5.trans h6

/-- The majorant series of `Conway.oddProd` is summable. -/
theorem summable_norm_sq_div_two_mul_add_one_sq (r : ℝ) :
    Summable fun k : ℕ ↦ r ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ :=
  summable_inv_shift_sq.const_smul (r ^ 2)

/-! ## The product over the odd integers -/

/-- The partial products of a product of continuous functions are continuous: this is the
`n = 0` step of Conway VII.5.9, where the partial products are polynomials. -/
theorem continuous_prodFun {w : ℕ → ℂ → ℂ} (N : ℕ) (hw : ∀ n, Continuous (w n)) :
    Continuous fun z ↦ prodFun w N z := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    have h2 : prodFun w (N + 1) = fun z ↦ prodFun w N z * (1 + w N z) := by
      ext z
      unfold prodFun
      rw [Finset.prod_range_succ]
    rw [h2]
    refine ih.mul (Continuous.add continuous_const (hw N))

/-- The factors `w ↦ -w²/(2k+1)²` of the product `∏ k, (1 - w²/(2k+1)²)` over the odd positive
integers, in the shape `1 + oddFactors k w` of `Conway.prodFun`. -/
def oddFactors : ℕ → ℂ → ℂ := fun k w ↦ -(w ^ 2 / (2 * (k : ℂ) + 1) ^ 2)

/-- The `k`-th factor of `Conway.oddProd` as an explicit fraction:
`oddFactors k w = -w²/(2k+1)²`. -/
theorem oddFactors_apply (k : ℕ) (w : ℂ) : oddFactors k w = -(w ^ 2 / (2 * (k : ℂ) + 1) ^ 2) :=
  rfl

/-- The product over the odd positive integers `∏ k, (1 - w²/(2k+1)²)`, which is
`cos (πw/2)` by `Conway.oddProd_eq_cos` (Lemma 1.1 of `pdf/sol76.tex`).  The value is defined as
`Conway.prodFunLimit`, which makes the estimates of Conway VII.5.9 available. -/
def oddProd (w : ℂ) : ℂ := prodFunLimit oddFactors w

/-- The `k`-th factor of `Conway.oddProd` is continuous. -/
theorem continuous_oddFactors (k : ℕ) : Continuous (oddFactors k) := by
  have h2 : oddFactors k = fun w ↦ -(w ^ 2 * ((2 * (k : ℂ) + 1) ^ 2)⁻¹) := by
    ext w
    unfold oddFactors
    rw [div_eq_mul_inv]
  rw [h2]
  exact Continuous.neg ((continuous_pow 2).mul continuous_const)

/-- The partial products of `Conway.oddProd` are the polynomials
`∏ k < N, (1 - w²/(2k+1)²)`. -/
theorem prodFun_oddFactors (N : ℕ) (w : ℂ) :
    prodFun oddFactors N w = ∏ k ∈ Finset.range N, (1 - w ^ 2 / (2 * (k : ℂ) + 1) ^ 2) := by
  classical
  unfold prodFun
  simp only [oddFactors, sub_eq_add_neg]

/-- The partial products of `Conway.oddProd` converge to it at every point (the product converges,
Conway VII.5 Definition 5.1). -/
theorem tendsto_oddProd (w : ℂ) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N, (1 - w ^ 2 / (2 * (k : ℂ) + 1) ^ 2)) atTop
      (𝓝 (oddProd w)) := by
  have hsum : Summable fun (k : ℕ) ↦ ‖oddFactors k w‖ := by
    have h2 : (fun (k : ℕ) ↦ ‖oddFactors k w‖) =
        (fun (k : ℕ) ↦ ‖(w ^ 2 : ℂ) / (2 * (k : ℂ) + 1) ^ 2‖) :=
      funext fun (k : ℕ) ↦ by rw [oddFactors_apply, norm_neg]
    rw [h2]
    refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _)
      (fun k ↦ norm_sq_div_two_mul_add_one_sq_le w k (le_refl _))
      (summable_norm_sq_div_two_mul_add_one_sq ‖w‖)
  have h := tendsto_prodFun_of_summable (w := oddFactors) (z := w) hsum
  convert h using 1
  · exact funext fun N ↦ (prodFun_oddFactors N w).symm
  · rfl

/-- The partial products of `Conway.oddProd` converge uniformly on every closed disc: the factors
are dominated there by a summable sequence (Conway VII.5.9). -/
theorem tendstoUniformlyOn_oddProd (r : ℝ) :
    TendstoUniformlyOn (fun N ↦ prodFun oddFactors N) oddProd atTop (closedBall 0 r) :=
  tendstoUniformlyOn_prodFun_of_summable r (summable_norm_sq_div_two_mul_add_one_sq r)
    fun k z hz ↦ by rw [oddFactors_apply, norm_neg]; exact norm_sq_div_two_mul_add_one_sq_le z k hz

/-- The product over the odd integers is continuous: it is the uniform limit, on every closed disc,
of its polynomial partial products. -/
theorem continuous_oddProd : Continuous oddProd := by
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
  have hn : w₀ ∈ ball (0 : ℂ) (‖w₀‖ + 1) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    linarith
  refine ((tendstoUniformlyOn_oddProd (‖w₀‖ + 1)).continuousOn
    ((Eventually.of_forall fun N ↦
      (continuous_prodFun N fun k ↦ continuous_oddFactors k).continuousOn).frequently)
    ).continuousAt (closedBall_mem_nhds_of_mem hn)

/-! ## Euler's product (Conway VII, formula 6.2) -/

/-- The norm of `(k+1 : ℂ)` is the real number `k+1`. -/
theorem norm_add_one_natCast (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  have h : ((k : ℂ) + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

/-- The estimate which makes Euler's product converge: `‖z²/(k+1)²‖ ≤ r²/(k+1)²` for `‖z‖ ≤ r`. -/
theorem norm_sq_div_add_one_sq_le (z : ℂ) (k : ℕ) {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖z ^ 2 / ((k : ℂ) + 1) ^ 2‖ ≤ r ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  have h1 : ‖((k : ℂ) + 1) ^ 2‖ = ((k : ℝ) + 1) ^ 2 := by
    rw [norm_pow, norm_add_one_natCast]
  have h5 : ‖z‖ ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ ≤ r ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2)
      (inv_nonneg.mpr (pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) 2))
  rw [norm_div, norm_pow, h1, div_eq_mul_inv]
  exact h5

/-- The majorant series of Euler's product is summable. -/
theorem summable_norm_sq_div_add_one_sq (r : ℝ) :
    Summable fun k : ℕ ↦ r ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ :=
  summable_inv_shift_sq.const_smul (r ^ 2)

/-- The factors `w ↦ -w²/(n+1)²` of Euler's product `∏ n, (1 - w²/(n+1)²) = sin (πw) / (πw)`
(Conway VII, formula 6.2), in the shape `1 + eulerF n w` of `Conway.prodFun`. -/
def eulerF : ℕ → ℂ → ℂ := fun n w ↦ -(w ^ 2 / (((n : ℂ) + 1) ^ 2))

/-- The `n`-th factor of Euler's product as an explicit fraction. -/
theorem eulerF_apply (n : ℕ) (w : ℂ) : eulerF n w = -(w ^ 2 / (((n : ℂ) + 1) ^ 2)) := rfl

/-- The partial products of Euler's product: `∏ j < N, (1 - w²/(j+1)²)`. -/
theorem prodFun_eulerF (N : ℕ) (w : ℂ) :
    prodFun eulerF N w = ∏ j ∈ Finset.range N, (1 - w ^ 2 / (((j : ℂ) + 1) ^ 2)) := by
  classical
  unfold prodFun
  simp only [eulerF, sub_eq_add_neg]

/-- The factors of Euler's product are summable at every point, which is to say that the product
converges (Conway VII.5 Definition 5.1). -/
theorem summable_eulerF (w : ℂ) : Summable fun k ↦ ‖eulerF k w‖ := by
  have h2 : (fun (k : ℕ) ↦ ‖eulerF k w‖) =
      (fun (k : ℕ) ↦ ‖(w ^ 2 : ℂ) / (((k : ℂ) + 1) ^ 2)‖) :=
    funext fun (k : ℕ) ↦ by rw [eulerF_apply, norm_neg]
  rw [h2]
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _)
    (fun k ↦ norm_sq_div_add_one_sq_le w k (le_refl _))
    (summable_norm_sq_div_add_one_sq ‖w‖)

/-- The partial products of Euler's product converge to its `Conway.prodFunLimit`. -/
theorem tendsto_prodFun_eulerF (w : ℂ) :
    Tendsto (fun N ↦ prodFun eulerF N w) atTop (𝓝 (prodFunLimit eulerF w)) :=
  tendsto_prodFun_of_summable (summable_eulerF w)

/-- The factors of `Conway.oddProd` are summable at every point. -/
theorem summable_oddFactors (w : ℂ) : Summable fun k ↦ ‖oddFactors k w‖ := by
  have h3 : (fun (k : ℕ) ↦ ‖oddFactors k w‖) =
      (fun (k : ℕ) ↦ ‖(w ^ 2 : ℂ) / (2 * (k : ℂ) + 1) ^ 2‖) :=
    funext fun (k : ℕ) ↦ by rw [oddFactors_apply, norm_neg]
  rw [h3]
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _)
    (fun k ↦ norm_sq_div_two_mul_add_one_sq_le w k (le_refl _))
    (summable_norm_sq_div_two_mul_add_one_sq ‖w‖)

/-- **Euler's product (Conway VII, formula 6.2)** in the shape of `Conway.prodFunLimit`. -/
theorem sin_pi_mul_eq (w : ℂ) : Complex.sin (π * w) = π * w * prodFunLimit eulerF w := by
  have h1 : Tendsto (fun N ↦ π * w * prodFun eulerF N w) atTop
      (𝓝 (π * w * prodFunLimit eulerF w)) :=
    (tendsto_const_nhds : Tendsto (fun _ ↦ (π : ℂ) * w) atTop (𝓝 (π * w))).mul
      (tendsto_prodFun_eulerF w)
  have h2 : Tendsto (fun N ↦ π * w * prodFun eulerF N w) atTop (𝓝 (Complex.sin (π * w))) := by
    convert Complex.tendsto_euler_sin_prod w using 1
    ext N
    rw [prodFun_eulerF]
  exact tendsto_nhds_unique h2 h1

/-! ## Splitting the product into even and odd factors -/

/-- The finite partition `{0,…,2N} = {2k | k ≤ N} ⊔ {2k+1 | k < N}` of the index set of a partial
product of Euler's into its even and odd indices. -/
theorem range_two_mul_add_one (N : ℕ) :
    Finset.range (2 * N + 1) =
      (Finset.range (N + 1)).image (fun k ↦ 2 * k) ∪
        (Finset.range N).image (fun k ↦ 2 * k + 1) := by
  classical
  ext j
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_range]
  constructor
  · intro h
    rcases Nat.even_or_odd' j with ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, by omega, by omega⟩
    · exact Or.inr ⟨k, by omega, by omega⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · omega
    · omega

/-- The bookkeeping identity of the handwritten solution: the partial product of Euler's product
over `{0,…,2N}` splits into the partial product of `Conway.oddProd` over `{0,…,N}` and the partial
product of Euler's product at `w/2` over `{0,…,N}`. -/
theorem prodFun_eulerF_split (w : ℂ) (N : ℕ) :
    prodFun eulerF (2 * N + 1) w = prodFun oddFactors (N + 1) w * prodFun eulerF N (w / 2) := by
  have h1 : Finset.range (2 * N + 1) =
      (Finset.range (N + 1)).image (fun k ↦ 2 * k) ∪ (Finset.range N).image (fun k ↦ 2 * k + 1) :=
    range_two_mul_add_one N
  have hd : Disjoint ((Finset.range (N + 1)).image (fun k ↦ 2 * k))
      ((Finset.range N).image (fun k ↦ 2 * k + 1)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨m, _, h_eq⟩
    omega
  have hi1 : Set.InjOn (fun k : ℕ ↦ 2 * k) (Finset.range (N + 1)) := by
    intro a _ b _ h
    have h2 : 2 * a = 2 * b := by simpa using h
    omega
  have hi2 : Set.InjOn (fun k : ℕ ↦ 2 * k + 1) (Finset.range N) := by
    intro a _ b _ h
    have h2 : 2 * a + 1 = 2 * b + 1 := by simpa using h
    omega
  rw [prodFun_eulerF, prodFun_oddFactors, prodFun_eulerF, h1, Finset.prod_union hd]
  rw [Finset.prod_image hi1, Finset.prod_image hi2]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    push_cast
    ring
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    push_cast
    have h2 : (2 : ℂ) * (k : ℂ) + 1 + 1 = 2 * ((k : ℂ) + 1) := by ring
    rw [h2, mul_pow, div_pow]
    field_simp

/-- Euler's product splits into the odd product and Euler's product at half the argument,
`∏ n, (1 - w²/n²) = ∏ k, (1 - w²/(2k+1)²) · ∏ k, (1 - (w/2)²/(k+1)²)`, by regrouping the factors
of an absolutely convergent product. -/
theorem prodFunLimit_eulerF_split (w : ℂ) :
    prodFunLimit eulerF w = oddProd w * prodFunLimit eulerF (w / 2) := by
  have hL : Tendsto (fun N ↦ prodFun eulerF (2 * N + 1) w) atTop
      (𝓝 (prodFunLimit eulerF w)) :=
    (tendsto_prodFun_eulerF w).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have h1 : Tendsto (fun N ↦ prodFun oddFactors (N + 1) w) atTop (𝓝 (oddProd w)) :=
    (tendsto_prodFun_of_summable (summable_oddFactors w)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have h2 : Tendsto (fun N ↦ prodFun eulerF N (w / 2)) atTop
      (𝓝 (prodFunLimit eulerF (w / 2))) := tendsto_prodFun_eulerF (w / 2)
  refine tendsto_nhds_unique hL ?_
  exact (h1.mul h2).congr fun N ↦ (prodFun_eulerF_split w N).symm

/-- Lemma 1.1 (first step) of `pdf/sol76.tex`. -/
theorem sin_pi_mul_eq_two_mul_sin_pi_div_two_mul_oddProd (w : ℂ) :
    Complex.sin (π * w) = 2 * Complex.sin (π * w / 2) * oddProd w := by
  have h5 : (2 : ℂ) * (π * w / 2) = π * w := by field_simp
  have h1 : Complex.sin (π * w) = π * w * (oddProd w * prodFunLimit eulerF (w / 2)) :=
    (sin_pi_mul_eq w).trans (congrArg (fun t ↦ π * w * t) (prodFunLimit_eulerF_split w))
  have h2 : Complex.sin (π * w / 2) = π * w / 2 * prodFunLimit eulerF (w / 2) := by
    have h2' : π * (w / 2) = π * w / 2 := by field_simp
    rw [← h2']
    exact sin_pi_mul_eq (w / 2)
  have hc : (2 : ℂ) * Complex.sin (π * w / 2) * oddProd w = Complex.sin (π * w) := by
    calc (2 : ℂ) * Complex.sin (π * w / 2) * oddProd w
        = 2 * (π * w / 2 * prodFunLimit eulerF (w / 2)) * oddProd w := by rw [h2]
      _ = (2 * (π * w / 2)) * prodFunLimit eulerF (w / 2) * oddProd w := by ring
      _ = π * w * prodFunLimit eulerF (w / 2) * oddProd w := by rw [h5]
      _ = π * w * (oddProd w * prodFunLimit eulerF (w / 2)) := by ring
      _ = Complex.sin (π * w) := h1.symm
  exact hc.symm

/-- The double angle formula `sin πw = 2 sin (πw/2) cos (πw/2)`, in the shape needed to identify
`Conway.oddProd` with the cosine. -/
theorem sin_pi_mul_eq_two_mul_sin_pi_div_two_mul_cos (w : ℂ) :
    Complex.sin (π * w) = 2 * Complex.sin (π * w / 2) * Complex.cos (π * w / 2) := by
  have h : (2 : ℂ) * (π * w / 2) = π * w := by field_simp
  rw [← Complex.sin_two_mul, h]

/-- The two expressions for `sin πw`, with `Conway.oddProd` and with `Complex.cos`, have a
difference divisible by `2 * sin (πw/2)`. -/
theorem two_mul_sin_pi_div_two_mul_sub_oddProd_eq_zero (w : ℂ) :
    (2 : ℂ) * Complex.sin (π * w / 2) * (oddProd w - Complex.cos (π * w / 2)) = 0 := by
  have h1 := sin_pi_mul_eq_two_mul_sin_pi_div_two_mul_oddProd w
  have h2 := sin_pi_mul_eq_two_mul_sin_pi_div_two_mul_cos w
  rw [mul_sub, ← h1, ← h2, sub_self]

/-- `Conway.oddProd` and `fun w ↦ cos (πw/2)` agree at every point where `sin (πw/2) ≠ 0`. -/
theorem eqOn_oddProd_cos_pi_div_two :
    Set.EqOn oddProd (fun w : ℂ ↦ Complex.cos (π * w / 2))
      {w : ℂ | Complex.sin (π * w / 2) ≠ 0} := by
  intro w hw
  have h2 : (2 : ℂ) * Complex.sin (π * w / 2) ≠ 0 := mul_ne_zero (by norm_num) hw
  rcases mul_eq_zero.mp (two_mul_sin_pi_div_two_mul_sub_oddProd_eq_zero w) with hA | hB
  · exact absurd hA h2
  · exact sub_eq_zero.mp hB

/-! ## The sine `sin (π·/2)` has dense non-zero set, and `oddProd = cos (π·/2)` -/

/-- The imaginary part of a real multiple is that multiple of the imaginary part. -/
theorem im_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]

/-- The integral multiples of `π` are real: their imaginary part vanishes. -/
theorem im_intCast_mul_pi (n : ℤ) : ((n : ℂ) * π).im = 0 := by
  simp only [Complex.mul_im, Complex.intCast_im, Complex.intCast_re, Complex.ofReal_im, mul_zero,
    zero_mul, add_zero]

/-- The imaginary part of a vertical shift `(t : ℂ) * Complex.I` is shifted by `t`. -/
theorem im_shift (x : ℂ) (t : ℝ) : (x + (t : ℂ) * Complex.I).im = x.im + t := by
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, add_zero]

/-- `π/2 ≠ 0`. -/
theorem pi_div_two_ne_zero : (π : ℝ) / 2 ≠ 0 := by
  have h := Real.pi_pos
  linarith

/-- The set where `fun w ↦ sin (πw/2)` does not vanish is dense: since its zero set is the even
integers, shifting a point vertically by a small `t` moves it off the real axis and hence off the
zero set. -/
theorem dense_sin_pi_div_two_ne_zero : Dense {w : ℂ | Complex.sin (π * w / 2) ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, |t| < ε ∧ x.im + t ≠ 0 := by
    refine ⟨if x.im + ε / 2 = 0 then -(ε / 2) else ε / 2, ?_, ?_⟩
    · split_ifs with h
      · rw [abs_neg, abs_of_pos (show (0 : ℝ) < ε / 2 by linarith)]
        linarith
      · rw [abs_of_pos (show (0 : ℝ) < ε / 2 by linarith)]
        linarith
    · split_ifs with h
      · intro h2
        linarith
      · exact h
  refine ⟨x + (t : ℂ) * Complex.I, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm,
      show x + (t : ℂ) * Complex.I - x = (t : ℂ) * Complex.I by abel, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact ht0
  · intro hn
    rcases Complex.sin_eq_zero_iff.mp hn with ⟨n, hn⟩
    have h2 : (π : ℂ) * (x + (t : ℂ) * Complex.I) / 2 =
        (π : ℂ) / 2 * (x + (t : ℂ) * Complex.I) := by field_simp
    have h3 : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by norm_cast
    have h5 : ((π : ℂ) / 2 * (x + (t : ℂ) * Complex.I)).im = ((n : ℂ) * π).im := by
      rw [← h2]
      exact congrArg Complex.im hn
    rw [h3, im_ofReal_mul, im_shift, im_intCast_mul_pi, mul_eq_zero] at h5
    rcases h5 with h6 | h6
    · exact absurd h6 pi_div_two_ne_zero
    · exact ht1 h6

/-- `fun w : ℂ ↦ cos (πw/2)` is continuous. -/
theorem continuous_cos_pi_div_two : Continuous fun w : ℂ ↦ Complex.cos (π * w / 2) :=
  Complex.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)

/-- **Lemma 1.1 of `pdf/sol76.tex`**: the product over the odd positive integers,
`∏ k, (1 - w²/(2k+1)²)`, is the cosine `cos (πw/2)`. -/
theorem oddProd_eq_cos (w : ℂ) : oddProd w = Complex.cos (π * w / 2) := by
  have h := Continuous.ext_on dense_sin_pi_div_two_ne_zero continuous_oddProd
    continuous_cos_pi_div_two eqOn_oddProd_cos_pi_div_two
  exact congrFun h w

/-- The factors `-(4z²/(2n+1)²)` of the product of Conway VII.6 Exercise 1. -/
def oddSqFactors : ℕ → ℂ → ℂ := fun n z ↦ -(4 * z ^ 2 / (2 * (n : ℂ) + 1) ^ 2)

/-- The `n`-th factor of `Conway.oddSqFactors` is the `2n`-th factor of `Conway.oddFactors`,
which is how Exercise 1 is read off from `Conway.oddProd_eq_cos`. -/
theorem oddFactors_two_mul (n : ℕ) (z : ℂ) : oddFactors n (2 * z) = oddSqFactors n z := by
  rw [oddFactors_apply, oddSqFactors]
  simp only [div_eq_mul_inv]
  ring

/-- **Conway VII.6 Exercise 1**: `cos πz = ∏ n, (1 - 4z²/(2n+1)²)`. -/
theorem cos_pi_mul_eq_tprod (w : ℂ) : Complex.cos (π * w) = prodFunLimit oddSqFactors w := by
  have h2 : (π : ℂ) * (2 * w) / 2 = π * w := by field_simp
  have hF : ∀ n : ℕ, oddFactors n (2 * w) = oddSqFactors n w := fun n ↦ oddFactors_two_mul n w
  calc Complex.cos (π * w) = Complex.cos (π * (2 * w) / 2) := by rw [h2]
    _ = oddProd (2 * w) := (oddProd_eq_cos (2 * w)).symm
    _ = prodFunLimit oddSqFactors w := prodFunLimit_congr hF (summable_oddFactors (2 * w))

/-- The factors of the product of Conway VII.6 Exercise 1 are summable at every point. -/
theorem summable_oddSqFactors (z : ℂ) : Summable fun n : ℕ ↦ ‖oddSqFactors n z‖ :=
  summable_of_forall_eq (summable_oddFactors (2 * z)) (fun n ↦ oddFactors_two_mul n z)

/-- **Conway VII.6 Exercise 2** (hyperbolic sine):
`sinh z = z ∏ n, (1 + z²/(π(n+1))²)`. -/
theorem sinh_eq_tprod (z : ℂ) :
    Complex.sinh z = z * prodFunLimit (fun n w ↦ w ^ 2 / (π * ((n : ℂ) + 1)) ^ 2) z := by
  have h1 : (π : ℂ) * (z * Complex.I / π) = z * Complex.I := by field_simp
  have hF : ∀ n : ℕ, eulerF n (z * Complex.I / π) = z ^ 2 / (π * ((n : ℂ) + 1)) ^ 2 := by
    intro n
    rw [eulerF_apply, div_pow, mul_pow, Complex.I_sq]
    field_simp
  have h2 : prodFunLimit eulerF (z * Complex.I / π) =
      prodFunLimit (fun n w ↦ w ^ 2 / (π * ((n : ℂ) + 1)) ^ 2) z :=
    prodFunLimit_congr hF (summable_eulerF (z * Complex.I / π))
  have h3 : Complex.sinh z * Complex.I =
      (z * prodFunLimit (fun n w ↦ w ^ 2 / (π * ((n : ℂ) + 1)) ^ 2) z) * Complex.I := by
    have h := sin_pi_mul_eq (z * Complex.I / π)
    rw [h1, Complex.sin_mul_I, h2, mul_right_comm] at h
    exact h
  exact mul_right_cancel₀ Complex.I_ne_zero h3

/-- **Conway VII.6 Exercise 2** (hyperbolic cosine):
`cosh z = ∏ n, (1 + 4z²/(π(2n+1))²)`. -/
theorem cosh_eq_tprod (z : ℂ) :
    Complex.cosh z = prodFunLimit (fun n w ↦ 4 * w ^ 2 / (π * (2 * (n : ℂ) + 1)) ^ 2) z := by
  have h1 : Complex.cosh z = Complex.cos (π * (z * Complex.I / π)) := by
    rw [show (π : ℂ) * (z * Complex.I / π) = z * Complex.I by field_simp]
    exact (Complex.cos_mul_I z).symm
  have hF : ∀ n : ℕ, oddSqFactors n (z * Complex.I / π) =
      4 * z ^ 2 / (π * (2 * (n : ℂ) + 1)) ^ 2 := by
    intro n
    rw [oddSqFactors, div_pow, mul_pow, Complex.I_sq]
    field_simp
  have hG : prodFunLimit oddSqFactors (z * Complex.I / π) =
      prodFunLimit (fun n w ↦ 4 * w ^ 2 / (π * (2 * (n : ℂ) + 1)) ^ 2) z :=
    prodFunLimit_congr hF (summable_oddSqFactors (z * Complex.I / π))
  rw [h1, cos_pi_mul_eq_tprod, hG]

/-- The addition-formula identity `√2 * cos (u + π/4) = cos u - sin u`, for every complex `u`. -/
theorem sqrt_two_mul_cos_add_pi_div_four (u : ℂ) :
    ((Real.sqrt 2 : ℝ) : ℂ) * Complex.cos (u + π / 4) = Complex.cos u - Complex.sin u := by
  have hc : Complex.cos (π / 4) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    have h : (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) := by norm_cast
    rw [h, ← Complex.ofReal_cos, Real.cos_pi_div_four]
    norm_cast
  have hs : Complex.sin (π / 4) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    have h : (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) := by norm_cast
    rw [h, ← Complex.ofReal_sin, Real.sin_pi_div_four]
    norm_cast
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2) = 1 := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_two, h2]
    norm_num
  have hA (a : ℂ) :
      ((Real.sqrt 2 : ℝ) : ℂ) * (a * (((Real.sqrt 2 : ℝ) : ℂ) / 2)) = a := by
    rw [mul_left_comm, h3, mul_one]
  rw [Complex.cos_add, hc, hs, mul_sub, hA, hA]

/-- **Conway VII.6 Exercise 3**: `cos (πz/4) - sin (πz/4) = √2 ∏ n, (1 - (z+1)²/(4(2n+1)²))`. -/
theorem cos_pi_div_four_sub_sin_eq_tprod (z : ℂ) :
    Complex.cos (π * z / 4) - Complex.sin (π * z / 4) =
        ((Real.sqrt 2 : ℝ) : ℂ) *
          prodFunLimit (fun n w ↦ -(w + 1) ^ 2 / (4 * (2 * (n : ℂ) + 1) ^ 2)) z := by
  have h1 : Complex.cos (π * z / 4) - Complex.sin (π * z / 4) =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.cos (π * z / 4 + π / 4) :=
    (sqrt_two_mul_cos_add_pi_div_four (π * z / 4)).symm
  have h2 : π * z / 4 + π / 4 = π * ((z + 1) / 4) := by field_simp
  have hF : ∀ n : ℕ, oddSqFactors n ((z + 1) / 4) =
      -(z + 1) ^ 2 / (4 * (2 * (n : ℂ) + 1) ^ 2) := by
    intro n
    rw [oddSqFactors, div_pow]
    field_simp
  have hG : prodFunLimit oddSqFactors ((z + 1) / 4) =
      prodFunLimit (fun n w ↦ -(w + 1) ^ 2 / (4 * (2 * (n : ℂ) + 1) ^ 2)) z :=
    prodFunLimit_congr hF (summable_oddSqFactors ((z + 1) / 4))
  rw [h1, h2, cos_pi_mul_eq_tprod, hG]

end

end Conway

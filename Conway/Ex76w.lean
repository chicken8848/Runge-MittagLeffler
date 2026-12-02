/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §6)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conway *Functions of One Complex Variable I*, VII.6 Exercise 4 (Wallis's formula)

This file formalizes Exercise 4 of Conway Chapter VII Section 6, following the handwritten solution
set (`CA7.pdf`) whose LaTeX version is `pdf/sol76.tex`.  The integral of the exercise is
`Conway.II n = ∫ t in (0)..(π/2), sin t ^ n`, and the four steps of the handwritten solution are

* `Conway.II_rec`: the reduction formula `II (n+2) = (n+1)/(n+2) · II n`, obtained by integrating
  the derivative of `-cos · sin^(n+1)` (Conway's integration by parts), with the initial values
  `Conway.II_zero` and `Conway.II_one`, and `Conway.II_reduction`, its restatement for `n ≥ 2`;
* `Conway.II_even`, `Conway.II_odd`: the closed forms `II (2m) = P m · π/2` and `II (2m+1) = Q m`
  in terms of the Wallis factors `Conway.wallisP` and `Conway.wallisQ` (double factorials);
* `Conway.tendsto_wallisRatio`: Step 3, the squeeze `1 - m⁻¹ ≤ II (2m+1)/II (2m) ≤ 1`, whose only
  analytic input is `Conway.II_le`, that `II n` is decreasing (`Conway.II_pos_even` and
  `Conway.II_pos_odd` give the strict positivity needed to divide);
* `Conway.wallisProd_eq_wallisRatio` and `Conway.tendsto_wallis_prod`: Step 4, the identification
  of the partial products with `π/2 · II (2N+1)/II (2N)`.

Conway writes the product as `∏ n ∈ Icc 1 N, (2n)²/((2n-1)(2n+1))`; the reindexed
`Conway.wallisProdShift` over `Finset.range N` is what telescopes against `wallisP` and `wallisQ`,
and `Conway.wallisProd_eq_wallisProdShift` is the change of index `n = k + 1`.
-/

open Set Filter TopologicalSpace intervalIntegral MeasureTheory
open scoped BigOperators Topology Real

@[expose] public section

namespace Conway

noncomputable section

/-! ## The integral of Conway VII.6 Exercise 4 and its reduction formula -/

/-- `II n = ∫ t in (0)..(π/2), sin t ^ n`: the integral of Conway VII.6 Exercise 4. -/
noncomputable def II (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ n

/-- The defining integral of `II n`, unfolded. -/
theorem II_eq (n : ℕ) : II n = ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ n := rfl

theorem intervalIntegrable_sin_pow (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ n) volume 0 (π / 2) :=
  (Real.continuous_sin.pow n).intervalIntegrable 0 (π / 2)

/-- The first initial value of Conway VII.6 Exercise 4, `I₀ = π/2`. -/
theorem II_zero : II 0 = π / 2 := by
  have h : (fun t : ℝ ↦ Real.sin t ^ (0 : ℕ)) = fun _ ↦ (1 : ℝ) := funext fun t ↦ pow_zero _
  rw [II_eq, h, intervalIntegral.integral_const]
  simp

/-- The second initial value of Conway VII.6 Exercise 4, `I₁ = 1`. -/
theorem II_one : II 1 = 1 := by
  have h : (fun t : ℝ ↦ Real.sin t ^ (1 : ℕ)) = Real.sin := funext fun t ↦ pow_one _
  rw [II_eq, h, integral_sin, Real.cos_zero, Real.cos_pi_div_two]
  norm_num

/-- The algebra of Conway's integration by parts: `x^m · x² - (m+1) · x^m y² = (m+2) x^(m+2) -
(m+1) x^m`, using `y² = 1 - x²`. -/
theorem sin_pow_deriv_alg (m : ℕ) {x y : ℝ} (hy : y * y = 1 - x * x) :
    x ^ m * (x * x) + -y * ((m + 1 : ℝ) * x ^ m * y) =
      (m + 2 : ℝ) * (x ^ m * (x * x)) - (m + 1 : ℝ) * x ^ m := by
  have h3 : y * ((m + 1 : ℝ) * x ^ m * y) = (m + 1 : ℝ) * x ^ m * (y * y) := by ring
  rw [neg_mul, h3, hy]
  ring

theorem mul_pow_succ (m : ℕ) {x : ℝ} : x * x ^ (m + 1) = x ^ m * (x * x) := by
  rw [pow_succ]
  ring

theorem pow_add_two (m : ℕ) {x : ℝ} : x ^ (m + 2) = x ^ m * (x * x) := by
  rw [pow_add]
  ring

/-- Conway's integration by parts, in the form `d (-cos t · sin t ^ (m+1)) =
(m+2) · sin t ^ (m+2) - (m+1) · sin t ^ m`, which uses `cos² = 1 - sin²`. -/
theorem hasDerivAt_sin_pow_mul_cos (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.cos t * Real.sin t ^ (m + 1))
      ((m + 2 : ℝ) * Real.sin t ^ (m + 2) - (m + 1 : ℝ) * Real.sin t ^ m) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin t) t := by
    convert (Real.hasDerivAt_cos t).neg using 1
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (m + 1))
      ((m + 1 : ℝ) * Real.sin t ^ m * Real.cos t) t := by
    convert (Real.hasDerivAt_sin t).pow (m + 1) using 1
    · push_cast
      ring
  have h3 : HasDerivAt (fun t : ℝ ↦ -Real.cos t * Real.sin t ^ (m + 1))
      (Real.sin t * Real.sin t ^ (m + 1) +
          -Real.cos t * ((m + 1 : ℝ) * Real.sin t ^ m * Real.cos t)) t := h1.mul h2
  refine h3.congr_deriv ?_
  rw [mul_pow_succ, pow_add_two]
  exact sin_pow_deriv_alg m (hy := by rw [← pow_two, ← pow_two, Real.cos_sq'])

/-- The reduction formula of Conway VII.6 Exercise 4, `I_{n+2} = (n+1)/(n+2) · I_n`. -/
theorem II_rec (m : ℕ) : II (m + 2) = ((m + 1 : ℝ) / (m + 2)) * II m := by
  have hderiv : deriv (fun t : ℝ ↦ -Real.cos t * Real.sin t ^ (m + 1)) =
      fun t ↦ (m + 2 : ℝ) * Real.sin t ^ (m + 2) - (m + 1 : ℝ) * Real.sin t ^ m :=
    funext fun t ↦ (hasDerivAt_sin_pow_mul_cos m t).deriv
  have hI : IntervalIntegrable
      (deriv (fun t : ℝ ↦ -Real.cos t * Real.sin t ^ (m + 1))) volume 0 (π / 2) := by
    rw [hderiv]
    refine ((intervalIntegrable_sin_pow (m + 2)).const_mul _).sub
      ((intervalIntegrable_sin_pow m).const_mul _)
  have hF : ∫ t in (0 : ℝ)..(π / 2),
      ((m + 2 : ℝ) * Real.sin t ^ (m + 2) - (m + 1 : ℝ) * Real.sin t ^ m) = 0 := by
    have hd : Differentiable ℝ (fun t : ℝ ↦ -Real.cos t * Real.sin t ^ (m + 1)) := by
      refine Differentiable.mul ?_ ((Real.differentiable_sin).pow (m + 1))
      exact Real.differentiable_cos.neg
    rw [← hderiv, integral_deriv_eq_sub (fun t _ ↦ hd t) hI, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
    simp
  have h2 : ∫ t in (0 : ℝ)..(π / 2),
      ((m + 2 : ℝ) * Real.sin t ^ (m + 2) - (m + 1 : ℝ) * Real.sin t ^ m) =
        (m + 2 : ℝ) * II (m + 2) - (m + 1 : ℝ) * II m := by
    rw [integral_sub ((intervalIntegrable_sin_pow (m + 2)).const_mul _)
      ((intervalIntegrable_sin_pow m).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, II_eq, II_eq]
  rw [h2] at hF
  have h3 : (m + 2 : ℝ) * II (m + 2) = (m + 1 : ℝ) * II m := eq_of_sub_eq_zero hF
  have hpos : (m + 2 : ℝ) ≠ 0 := by positivity
  have h4 : (m + 1 : ℝ) * II m = II (m + 2) * (m + 2 : ℝ) := by
    rw [← h3, mul_comm]
  rw [div_mul_eq_mul_div]
  exact ((div_eq_iff hpos).mpr h4).symm

/-- The reduction formula of Conway VII.6 Exercise 4 in the form stated in the book,
`I n = (n-1)/n · I (n-2)` for `n ≥ 2`. -/
theorem II_reduction (n : ℕ) (hn : 2 ≤ n) : II n = ((n - 1 : ℝ) / n) * II (n - 2) := by
  have h := II_rec (n - 2)
  rw [show ((n - 2 : ℕ) + 2 : ℕ) = n by omega] at h
  have h1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by norm_cast
  rw [h1, show ((n : ℝ) - 2) + (1 : ℝ) = (n : ℝ) - 1 by ring,
    show ((n : ℝ) - 2) + (2 : ℝ) = (n : ℝ) by ring] at h
  exact h

/-- The even-indexed specialisation of `Conway.II_rec`. -/
theorem II_rec_even (m : ℕ) :
    II (2 * m + 2) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * II (2 * m) := by
  have h := II_rec (2 * m)
  push_cast at h ⊢
  exact h

/-- The odd-indexed specialisation of `Conway.II_rec`. -/
theorem II_rec_odd (m : ℕ) :
    II (2 * m + 3) = ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)) * II (2 * m + 1) := by
  have h5 : ((2 * m + 1 : ℕ) + 2 : ℕ) = 2 * m + 3 := by omega
  have h := II_rec (2 * m + 1)
  have h' : ((((2 * m + 1 : ℕ) : ℝ) + 1) / (((2 * m + 1 : ℕ) : ℝ) + 2)) =
      (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3) := by norm_cast
  rwa [h5, h'] at h

/-! ## The closed forms of Step 2, and the monotonicity of Step 3 -/

/-- The Wallis factor `P m = ∏ k < m, (2k+1)/(2k+2)`, i.e. `(2m-1)!!/(2m)!!`. -/
noncomputable def wallisP (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))

/-- The Wallis factor `Q m = ∏ k < m, (2k+2)/(2k+3)`, i.e. `(2m)!!/(2m+1)!!`. -/
noncomputable def wallisQ (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3))

theorem wallisP_succ (m : ℕ) :
    wallisP (m + 1) = wallisP m * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
  simpa only [wallisP] using
    (Finset.prod_range_succ (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) m)

theorem wallisQ_succ (m : ℕ) :
    wallisQ (m + 1) = wallisQ m * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)) := by
  simpa only [wallisQ] using
    (Finset.prod_range_succ (fun k : ℕ ↦ (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) m)

/-- Step 2 of Conway VII.6 Exercise 4, even indices: `I₂ₘ = (2m-1)!!/(2m)!! · π/2`. -/
theorem II_even (m : ℕ) : II (2 * m) = wallisP m * (π / 2) := by
  induction m with
  | zero => simpa [wallisP] using II_zero
  | succ m ih =>
    rw [show (2 * (m + 1) : ℕ) = 2 * m + 2 from by ring, II_rec_even, ih, wallisP_succ]
    set c := ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2))
    set w := (π / 2 : ℝ)
    ring

/-- Step 2 of Conway VII.6 Exercise 4, odd indices: `I₂ₘ₊₁ = (2m)!!/(2m+1)!!`. -/
theorem II_odd (m : ℕ) : II (2 * m + 1) = wallisQ m := by
  induction m with
  | zero => simpa [wallisQ] using II_one
  | succ m ih =>
    rw [show (2 * (m + 1) + 1 : ℕ) = 2 * m + 3 from by ring, II_rec_odd, ih, wallisQ_succ]
    set c := ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3))
    ring

theorem wallisP_pos (m : ℕ) : (0 : ℝ) < wallisP m :=
  Finset.prod_pos fun k _ ↦ by positivity

theorem wallisQ_pos (m : ℕ) : (0 : ℝ) < wallisQ m :=
  Finset.prod_pos fun k _ ↦ by positivity

theorem half_pi_pos : (0 : ℝ) < π / 2 := Real.pi_div_two_pos

theorem half_pi_ne_zero : (π / 2 : ℝ) ≠ 0 := Real.pi_div_two_pos.ne'

/-- The even-indexed integrals are strictly positive. -/
theorem II_pos_even (m : ℕ) : (0 : ℝ) < II (2 * m) := by
  rw [II_even]
  exact mul_pos (wallisP_pos m) half_pi_pos

/-- The odd-indexed integrals are strictly positive. -/
theorem II_pos_odd (m : ℕ) : (0 : ℝ) < II (2 * m + 1) := by
  rw [II_odd]
  exact wallisQ_pos m

/-- Step 3 of Conway VII.6 Exercise 4: `I n` is decreasing, because `0 ≤ sin t ≤ 1` on
`(0)..(π/2)`. -/
theorem II_le (n : ℕ) : II (n + 1) ≤ II n := by
  rw [II_eq, II_eq]
  refine integral_mono_on half_pi_pos.le (intervalIntegrable_sin_pow (n + 1))
    (intervalIntegrable_sin_pow n) ?_
  intro t ht
  have h0 : (0 : ℝ) ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc
    ⟨by linarith [ht.1], ht.2.trans (half_le_self_iff.mpr Real.pi_pos.le)⟩
  calc Real.sin t ^ (n + 1) = Real.sin t ^ n * Real.sin t := by rw [pow_succ]
    _ ≤ Real.sin t ^ n * 1 :=
      mul_le_mul_of_nonneg_left (Real.sin_le_one t) (pow_nonneg h0 n)
    _ = Real.sin t ^ n := mul_one _

/-! ## Step 3: the squeeze -/

/-- `wallisRatio m = II (2m+1)/II (2m)`, the ratio squeezed in Step 3 of Conway VII.6 Exercise 4;
its reciprocal is the ratio of Conway's handwritten solution. -/
noncomputable def wallisRatio (m : ℕ) : ℝ := II (2 * m + 1) / II (2 * m)

theorem wallisRatio_eq (m : ℕ) : wallisRatio m = II (2 * m + 1) / II (2 * m) := rfl

/-- The upper bound of Step 3. -/
theorem wallisRatio_le_one (m : ℕ) : wallisRatio m ≤ 1 := by
  rw [wallisRatio_eq, div_le_one₀ (II_pos_even m)]
  exact II_le (2 * m)

/-- The lower bound of Step 3, in the shifted form `(2m+1)/(2m+2) ≤ II (2m+1)/II (2m)`, which is
`Conway.II_rec_even` together with `Conway.II_le`. -/
theorem div_two_mul_add_two_le_wallisRatio (m : ℕ) :
    (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ wallisRatio m := by
  have h1 : II (2 * m + 2) ≤ II (2 * m + 1) := II_le (2 * m + 1)
  have h2 : II (2 * m + 2) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * II (2 * m) :=
    II_rec_even m
  have hA : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * II (2 * m) ≤ II (2 * m + 1) := by
    rwa [← h2]
  rw [wallisRatio_eq, le_div_iff₀ (II_pos_even m)]
  exact hA

/-- The bound `1 - m⁻¹ ≤ (2m+1)/(2m+2)`, which turns the shifted lower bound of Step 3 into a
sequence with limit one. -/
theorem one_sub_inv_le_div_two_mul_add_two (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) - (m : ℝ)⁻¹ ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have h1 : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) = 1 - (2 * (m : ℝ) + 2)⁻¹ := by
    rw [show (2 * (m : ℝ) + 1) = (2 * (m : ℝ) + 2) - 1 by ring, sub_div, div_self hden, one_div]
  have h2 : (2 * (m : ℝ) + 2)⁻¹ ≤ (m : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) hm0).mpr (by linarith)
  rw [h1]
  linarith

/-- The lower bound of Step 3, in the form `1 - m⁻¹ ≤ wallisRatio m` needed for the squeeze. -/
theorem one_sub_inv_le_wallisRatio (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) - (m : ℝ)⁻¹ ≤ wallisRatio m :=
  (one_sub_inv_le_div_two_mul_add_two m hm).trans (div_two_mul_add_two_le_wallisRatio m)

/-- The squeeze theorem for sequences, in the form used for Step 3 of Conway VII.6 Exercise 4. -/
theorem tendsto_of_le_of_le_eventually {f g h : ℕ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop (𝓝 a)) (hh : Tendsto h atTop (𝓝 a))
    (hgf : ∀ᶠ m in atTop, g m ≤ f m) (hfh : ∀ᶠ m in atTop, f m ≤ h m) :
    Tendsto f atTop (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh hgf hfh

/-- Step 3 of Conway VII.6 Exercise 4: `II (2m+1)/II (2m) → 1`. -/
theorem tendsto_wallisRatio : Tendsto wallisRatio atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 1) := by
    convert h1 using 1
    · simp
  refine tendsto_of_le_of_le_eventually h2 tendsto_const_nhds ?_ ?_
  · exact eventually_atTop.mpr ⟨1, fun _ hm ↦ one_sub_inv_le_wallisRatio _ hm⟩
  · exact eventually_atTop.mpr ⟨0, fun _ _ ↦ wallisRatio_le_one _⟩

/-! ## Step 4: the partial Wallis products -/

/-- The `N`-th partial product of Conway VII.6 Exercise 4,
`∏ n ∈ Icc 1 N, (2n)²/((2n-1)(2n+1))`. -/
noncomputable def wallisProd (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ)) ^ 2) / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1))

/-- The same partial product, reindexed by `n = k+1` (`Conway.wallisProd_eq_wallisProdShift`): this
is the shape that telescopes against `Conway.wallisP` and `Conway.wallisQ`. -/
noncomputable def wallisProdShift (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N,
    ((2 * (k : ℝ) + 2) ^ 2) / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))

/-- The summand of `Conway.wallisProdShift` as the term of `Conway.wallisQ` times the reciprocal of
the term of `Conway.wallisP`; this is the telescoping of Step 4. -/
theorem wallisTerm {u : ℝ} (h1 : u + 1 ≠ 0) (h2 : u + 2 ≠ 0) (h3 : u + 3 ≠ 0) :
    (u + 2) ^ 2 / ((u + 1) * (u + 3)) = (u + 2) / (u + 3) * ((u + 1) / (u + 2))⁻¹ :=
  by field_simp [h1, h2, h3]

/-- Step 4 of Conway VII.6 Exercise 4: the shifted partial products are `Q N / P N`. -/
theorem wallisProdShift_eq_wallisQ_div_wallisP (m : ℕ) :
    wallisProdShift m = wallisQ m / wallisP m := calc
  wallisProdShift m
      = ∏ k ∈ Finset.range m,
          ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) *
            (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))⁻¹) :=
        Finset.prod_congr rfl fun k _ ↦
          wallisTerm (u := 2 * (k : ℝ)) (by positivity) (by positivity) (by positivity)
  _ = (∏ k ∈ Finset.range m, (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) *
        ∏ k ∈ Finset.range m, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2))⁻¹ :=
        Finset.prod_mul_distrib
  _ = wallisQ m * (wallisP m)⁻¹ := by
        simp only [wallisQ, wallisP, Finset.prod_inv_distrib]
  _ = wallisQ m / wallisP m := div_eq_mul_inv _ _

/-- The change of index `n = k + 1` of one factor of Conway's product. -/
theorem wallisTerm2 (u : ℝ) :
    (2 * (u + 1)) ^ 2 / ((2 * (u + 1) - 1) * (2 * (u + 1) + 1)) =
      (2 * u + 2) ^ 2 / ((2 * u + 1) * (2 * u + 3)) := by
  have h1 : (2 * (u + 1) - 1) * (2 * (u + 1) + 1) = (2 * u + 1) * (2 * u + 3) := by ring
  have h2 : (2 * (u + 1)) ^ 2 = (2 * u + 2) ^ 2 := by ring
  rw [h1, h2]

theorem wallisTerm2_cast (k : ℕ) :
    ((2 * ((k + 1 : ℕ) : ℝ)) ^ 2) /
        ((2 * ((k + 1 : ℕ) : ℝ) - 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1)) =
      (2 * (k : ℝ) + 2) ^ 2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
  rw [Nat.cast_add, Nat.cast_one]
  exact wallisTerm2 (k : ℝ)

/-- The change of index `n = k+1` of Step 4, relating Conway's product to the shifted one. -/
theorem wallisProd_eq_wallisProdShift (N : ℕ) : wallisProd N = wallisProdShift N := by
  classical
  have himg : Finset.image (fun n : ℕ ↦ n + 1) (Finset.range N) = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨n - 1, by omega, by omega⟩
  rw [wallisProd, ← himg,
    Finset.prod_image (g := fun n : ℕ ↦ n + 1) (fun a _ b _ h ↦ by
      have h' : a + 1 = b + 1 := h
      omega)]
  exact Finset.prod_congr rfl fun k _ ↦ wallisTerm2_cast k

/-- The algebraic identity that identifies `Q N / P N` with `π/2 · II (2N+1)/II (2N)`. -/
theorem wallis_alg_cancel {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    c * (a / (b * c)) = a / b := by
  field_simp [hb, hc]

/-- Step 4 of Conway VII.6 Exercise 4: the partial products are `π/2 · II (2N+1)/II (2N)`, so that
the squeezed ratio of Step 3 gives their limit. -/
theorem wallisProd_eq_wallisRatio (N : ℕ) : wallisProd N = (π / 2) * wallisRatio N := by
  rw [wallisProd_eq_wallisProdShift, wallisProdShift_eq_wallisQ_div_wallisP, wallisRatio_eq,
    II_odd, II_even]
  exact (wallis_alg_cancel (a := wallisQ N) (wallisP_pos N).ne' half_pi_ne_zero).symm

/-- Conway VII.6 Exercise 4: `π/2 = lim N, ∏ n ∈ Icc 1 N, (2n)²/((2n-1)(2n+1))`. -/
theorem tendsto_wallis_prod : Tendsto wallisProd atTop (𝓝 (π / 2)) := by
  have hfun : wallisProd = fun m : ℕ ↦ (π / 2) * wallisRatio m :=
    funext fun m ↦ wallisProd_eq_wallisRatio m
  rw [hfun]
  have h : Tendsto (fun m : ℕ ↦ (π / 2) * wallisRatio m) atTop (𝓝 (π / 2 * 1)) :=
    tendsto_const_nhds.mul tendsto_wallisRatio
  convert h using 1
  · simp

end
end Conway

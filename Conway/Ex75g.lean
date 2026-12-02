/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Conway.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercises 12 and 13

This file formalizes the two exercises which ask for entire functions with prescribed zeros,
following the handwritten solution set (`CA7.pdf`) whose LaTeX version is `pdf/sol75.tex`.

* Exercise 12 asks for an entire function which vanishes at `n + in` for every integer `n`.
  The handwriting takes `z ↦ sin (π z / (1 + I))`, and `Conway.ex75_ex12` states that this
  function (`Conway.ex7512`) is entire; `Conway.ex7512_eq_zero` adds what the handwriting only
  checks in one direction, namely that the integral multiples of `1 + I` are the *only* zeros.
* Exercise 13 asks for an entire function which vanishes exactly at the Gaussian integers
  `Z[i] = {m + ni}`.  The handwriting writes down the Weierstrass product
  `f(z) = z ∏ (1 - z/γ) exp(z/γ + z²/(2γ²))`.  This file proves the existence statement
  `Conway.ex75_ex13` instead, by prescribing the vanishing order `1` at the points of
  `Conway.gaussianIntegers` and `0` elsewhere with the Weierstrass theorem
  `Conway.weierstrassZeros`.  The work is then in the hypothesis of that theorem, which is exactly
  what the convergence of the product needs: `Conway.noAccumulationIn_gaussianIntegers`.  The
  product itself is not written down, so this file does not reprove that it converges.
-/

open Set Filter BigOperators ENat
open scoped Topology Real

noncomputable section

@[expose] public section

namespace Conway

section Exercise12

/-- Conway VII.5.12: the function `z ↦ sin (π z / (1 + I))`, which vanishes at `n + in` for every
integer `n`. -/
def ex7512 (z : ℂ) : ℂ := Complex.sin ((π : ℂ) * z / (1 + Complex.I))

/-- The denominator of the change of variable `w ↦ w / (1 + I)` does not vanish. -/
theorem one_add_I_ne_zero : (1 : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- `Conway.ex7512` is analytic at every point of `ℂ`, being `sin` of a linear function. -/
theorem analyticAt_ex7512 (z : ℂ) : AnalyticAt ℂ ex7512 z := by
  have h : AnalyticAt ℂ (fun w : ℂ => (π : ℂ) * w / (1 + Complex.I)) z := by
    refine (analyticAt_const.mul analyticAt_id).div analyticAt_const ?_
    simpa using one_add_I_ne_zero
  exact AnalyticAt.comp Complex.analyticAt_sin h

/-- `Conway.ex7512` is entire (Conway VII.5.12). -/
theorem analyticOn_ex7512 : AnalyticOn ℂ ex7512 Set.univ :=
  (isOpen_univ.analyticOn_iff_analyticOnNhd).mpr fun z _ => analyticAt_ex7512 z

/-- The zeros of `Conway.ex7512` are the integral multiples of `1 + I` — for `sin` vanishes
exactly on the integral multiples of `π`. -/
theorem ex7512_eq_zero (z : ℂ) : ex7512 z = 0 ↔ ∃ n : ℤ, z = n * (1 + Complex.I) := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h
    rw [div_eq_iff one_add_I_ne_zero] at hn
    refine ⟨n, (mul_right_inj' (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mp ?_⟩
    rw [hn]
    ring
  · subst hn
    change Complex.sin ((π : ℂ) * (↑n * (1 + Complex.I)) / (1 + Complex.I)) = 0
    rw [show (π : ℂ) * (↑n * (1 + Complex.I)) / (1 + Complex.I) = (↑n : ℂ) * π from by
      rw [div_eq_iff one_add_I_ne_zero]
      ring]
    exact Complex.sin_eq_zero_iff.mpr ⟨n, rfl⟩

/-- **Conway VII.5.12**: there is an entire function which vanishes at `n + in` for every integer
`n`; Conway's `n + in` is the integral multiple `n (1 + I)` of `1 + I`. -/
theorem ex75_ex12 :
    ∃ f : ℂ → ℂ,
      AnalyticOn ℂ f Set.univ ∧ (∀ z : ℂ, f z = 0 ↔ ∃ n : ℤ, z = n * (1 + Complex.I)) :=
  ⟨ex7512, analyticOn_ex7512, ex7512_eq_zero⟩

end Exercise12

section Exercise13

/-- The Gaussian integer `p.1 + p.2 I`, as a map `Z × Z → C` whose range is the lattice
`Conway.gaussianIntegers`. -/
def gi (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- The Gaussian integers `Z[i]`: the points `m + ni` of the plane, the zeros prescribed by
Conway VII.5.13. -/
def gaussianIntegers : Set ℂ := Set.range gi

/-- The Gaussian integers are the points `m + nI` with integral real and imaginary parts. -/
theorem mem_gaussianIntegers (w : ℂ) :
    w ∈ gaussianIntegers ↔ ∃ m n : ℤ, w = (m : ℂ) + n * Complex.I := by
  refine ⟨fun h => ?_, fun ⟨m, n, hw⟩ => Set.mem_range.mpr ⟨(m, n), ?_⟩⟩
  · obtain ⟨p, hp⟩ := Set.mem_range.mp h
    exact ⟨p.1, p.2, by rw [← hp]; simp [gi]⟩
  · rw [hw]
    simp [gi]

/-- The real part of the difference of two Gaussian integers: `1`-separation of `Z[i]`. -/
theorem gi_re (p q : ℤ × ℤ) : (gi p - gi q).re = (p.1 - q.1 : ℝ) := by
  simp [gi]

/-- The imaginary part of the difference of two Gaussian integers. -/
theorem gi_im (p q : ℤ × ℤ) : (gi p - gi q).im = (p.2 - q.2 : ℝ) := by
  simp [gi]

/-- Two distinct integers differ by at least `1` in absolute value. -/
theorem one_le_abs_intCast_sub {a b : ℤ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
  have h1 : (a : ℝ) - b ≥ 1 ∨ (a : ℝ) - b ≤ -1 := by
    have h2 : (a - b : ℤ) ≥ 1 ∨ (a - b : ℤ) ≤ -1 := by
      have h3 : (a - b : ℤ) ≠ 0 := fun h3 => h (sub_eq_zero.mp h3)
      omega
    exact_mod_cast h2
  rcases h1 with h1 | h1
  · rw [abs_of_nonneg (by linarith)]
    exact h1
  · rw [abs_of_nonpos (by linarith)]
    linarith

/-- Distinct Gaussian integers are at distance at least `1` from each other: the lattice `Z[i]` is
`1`-separated. -/
theorem one_le_norm_gi (p q : ℤ × ℤ) (hpq : p ≠ q) : (1 : ℝ) ≤ ‖gi p - gi q‖ := by
  have hre : |(p.1 - q.1 : ℝ)| ≤ ‖gi p - gi q‖ := by
    have h := Complex.abs_re_le_norm (gi p - gi q)
    rwa [gi_re] at h
  have him : |(p.2 - q.2 : ℝ)| ≤ ‖gi p - gi q‖ := by
    have h := Complex.abs_im_le_norm (gi p - gi q)
    rwa [gi_im] at h
  rcases eq_or_ne p.1 q.1 with h1 | h1
  · have h2 : p.2 ≠ q.2 := by
      intro hh
      exact absurd (Prod.ext h1 hh) hpq
    exact le_trans (one_le_abs_intCast_sub h2) him
  · exact le_trans (one_le_abs_intCast_sub h1) hre

/-- Two Gaussian integers at distance `< 1` coincide. -/
theorem gi_eq_of_dist_lt_one (p q : ℤ × ℤ) (h : dist (gi p) (gi q) < 1) : p = q := by
  by_contra hpq
  have h1 : (1 : ℝ) ≤ ‖gi p - gi q‖ := one_le_norm_gi p q hpq
  rw [← dist_eq_norm] at h1
  linarith

/-- The Gaussian integers have no accumulation point in `ℂ`: every point of the plane has a
neighbourhood which meets `Z[i]` in at most one point.  This is the hypothesis which Weierstrass'
theorem (and the product of Conway VII.5.13) needs. -/
theorem noAccumulationIn_gaussianIntegers : NoAccumulationIn gaussianIntegers Set.univ := by
  intro z _
  have key : ∀ y ∈ Metric.ball z (1 / 4) ∩ gaussianIntegers,
      ∀ y' ∈ Metric.ball z (1 / 4) ∩ gaussianIntegers, y = y' := by
    intro y hy y' hy'
    have h2 : dist y z < 1 / 4 := Metric.mem_ball.mp hy.1
    have h3 : dist y' z < 1 / 4 := Metric.mem_ball.mp hy'.1
    obtain ⟨p, hp⟩ := Set.mem_range.mp hy.2
    obtain ⟨q, hq⟩ := Set.mem_range.mp hy'.2
    refine Eq.trans hp.symm (Eq.trans (congrArg gi (gi_eq_of_dist_lt_one p q ?_)) hq)
    rw [hp, hq]
    have h4 : dist y y' ≤ dist y z + dist y' z := dist_triangle_right _ _ _
    linarith
  by_cases hzP : z ∈ gaussianIntegers
  · refine ⟨1 / 4, by norm_num, fun x hx => ?_⟩
    exact key x hx z ⟨Metric.mem_ball.mpr (by rw [dist_self]; norm_num), hzP⟩
  · rcases Classical.em (∃ w, w ∈ Metric.ball z (1 / 4) ∩ gaussianIntegers) with
      ⟨w, hw, hwp⟩ | hw
    · refine ⟨min (1 / 4) (dist w z / 2), lt_min (by norm_num) (half_pos ?_), fun x hx => ?_⟩
      · refine dist_pos.mpr (fun h => hzP ?_)
        rw [← h]
        exact hwp
      · exfalso
        have hx1 : dist x z < 1 / 4 :=
          lt_of_lt_of_le (Metric.mem_ball.mp hx.1) (min_le_left _ _)
        have hx2 : dist x z < dist w z / 2 :=
          lt_of_lt_of_le (Metric.mem_ball.mp hx.1) (min_le_right _ _)
        have hxw : x = w := key x ⟨hx1, hx.2⟩ w ⟨hw, hwp⟩
        rw [← hxw] at hx2
        have h0 : (0 : ℝ) ≤ dist x z := dist_nonneg
        linarith
    · exact ⟨1 / 4, by norm_num, fun x hx => absurd ⟨x, hx⟩ hw⟩

/-- The order prescribed by Conway VII.5.13: simple zeros at the Gaussian integers, and no zeros
elsewhere. -/
def giOrder : ℂ → ℕ := open Classical in fun z => if z ∈ gaussianIntegers then (1 : ℕ) else 0

/-- `Conway.giOrder` is `1` at the points of the lattice `Z[i]`. -/
@[simp]
theorem giOrder_eq_one {z : ℂ} (hz : z ∈ gaussianIntegers) : giOrder z = 1 := by
  classical
  simp [giOrder, hz]

/-- `Conway.giOrder` is `0` off the lattice `Z[i]`. -/
@[simp]
theorem giOrder_eq_zero {z : ℂ} (hz : z ∉ gaussianIntegers) : giOrder z = 0 := by
  classical
  simp [giOrder, hz]

/-- The support of `Conway.giOrder` is the lattice `Z[i]`, which is why the Weierstrass theorem
applies to it. -/
theorem giOrder_pos {z : ℂ} : 0 < giOrder z ↔ z ∈ gaussianIntegers := by
  classical
  by_cases hz : z ∈ gaussianIntegers <;> simp [giOrder, hz]

/-- **Conway VII.5.13**: there is an entire function whose zero set is exactly the lattice of
Gaussian integers `Conway.gaussianIntegers`, and whose zeros are all simple: its vanishing order is
`1` at the points of the lattice and `0` at every other point of `ℂ`. -/
theorem ex75_ex13 :
    ∃ f : ℂ → ℂ,
      AnalyticOn ℂ f Set.univ ∧ (∀ z : ℂ, f z = 0 ↔ z ∈ gaussianIntegers) ∧
        (∀ z : ℂ, z ∈ gaussianIntegers → analyticOrderAt f z = 1) ∧
        (∀ z : ℂ, z ∉ gaussianIntegers → analyticOrderAt f z = 0) := by
  have hsupp : {z : ℂ | 0 < giOrder z} = gaussianIntegers := by
    ext z
    exact giOrder_pos
  obtain ⟨f, hf, hfz, hford⟩ :=
    exists_forall_analyticOrderAt isOpen_univ isConnected_univ giOrder
      (by rw [hsupp]; exact noAccumulationIn_gaussianIntegers)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro z
    refine ⟨fun h => (giOrder_pos (z := z)).mp (Nat.pos_of_ne_zero ((hfz z (Set.mem_univ z)).mp h)),
      fun hz => (hfz z (Set.mem_univ z)).mpr (Nat.ne_of_gt (giOrder_pos.mpr hz))⟩
  · intro z hz
    rw [hford z (Set.mem_univ z), giOrder_eq_one hz]
    simp
  · intro z hz
    rw [hford z (Set.mem_univ z), giOrder_eq_zero hz]
    simp

end Exercise13

end Conway

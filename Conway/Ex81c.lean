/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VIII.1)
-/

module

public import Conway.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Conway *Functions of One Complex Variable I*, VIII.1 Exercise 2 (printed p.201)

Conway VIII.1 Exercise 2 shows that the version of Runge's theorem (Conway's Exercise 4, see
`Conway/Ex75.lean`) in which the polynomials `P(K)` are replaced by the functions holomorphic on
the whole domain `G` is *false*: taking

* `Conway.G81c = G = B(0;1)`, the open unit disk, and
* `Conway.K81c = K = {z | (1/4) ≤ ‖z‖ ∧ ‖z‖ ≤ 3/4}`, the annulus of the exercise,

there is a function `f`, holomorphic on an open set `G1` with `K ⊆ G1`, which is *not* in the
closure of `H(G)` in `C(K)`; that is what `¬ ApproximableHolo G81c K81c f` says (Conway VIII.1.2).
The function is `f z = z⁻¹` and `G1 = {z | 0 < ‖z‖}`, the punctured plane: the pole `0` of `f`
lies inside the circle `Gamma = {‖z‖ = 3/4} ⊆ K`, where every approximant of `H(G)` is holomorphic.

Following the handwritten solution one integrates over a circle `{‖z‖ = ρ} ⊆ K` (the hand takes
`ρ = 2/3`; the proof below takes the boundary circle `ρ = 3/4`, which is what `Metric.sphere`
supplies directly): if
`g ∈ H(G)` satisfies `‖f - g‖ < ε` on `K`, then the ML-estimate
`circleIntegral.norm_integral_le_of_norm_le_const` gives `‖∮ Gamma (f - g)‖ ≤ ε * (2 * π * 3/4)`,
whereas Cauchy's theorem `DiffContOnCl.circleIntegral_eq_zero` gives `∮ Gamma g = 0` and
`circleIntegral.integral_sub_center_inv` gives `∮ Gamma f = 2 * π * I`. Hence `2 * π ≤`
`ε * (2 * π * 3/4)`, i.e. `4/3 ≤ ε`: the lower bound is `Conway.approximableHolo_inv_le`, and
`Conway.ex81c` instantiates it with `ε = 1` to obtain the contradiction.
-/

open Set Filter TopologicalSpace Metric
open scoped BigOperators MeasureTheory Real

@[expose] public section

namespace Conway

noncomputable section

/-- `ApproximableHolo G K f`: `f` can be approximated uniformly on `K` by functions holomorphic on
`G`, i.e. `f` belongs to the closure of `H(G)` in `C(K)`; this is the relation of Conway VIII.1.2
Exercise 2, compare `Conway.Approximable`. -/
def ApproximableHolo (G K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ g, DifferentiableOn ℂ g G ∧
    Within K ε (fun z : ↥K ↦ f z) (fun z : ↥K ↦ g z)

/-- The domain `G = B(0;1)` of Conway VIII.1 Exercise 2. -/
def G81c : Set ℂ := ball (0 : ℂ) 1

/-- The annulus `K = {z | (1/4) ≤ ‖z‖ ∧ ‖z‖ ≤ (3/4)}` of Conway VIII.1 Exercise 2. -/
def K81c : Set ℂ := {z | (1 : ℝ) / 4 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ (3 : ℝ) / 4}

/-- The circle `Gamma = {‖z‖ = 3/4}` of integration of the handwritten solution is contained in the
annulus `Conway.K81c`, which is what turns uniform approximation on `K` into bounds on `Gamma`. -/
theorem sphere_three_div_four_subset_K81c : sphere (0 : ℂ) ((3 : ℝ) / 4) ⊆ K81c := by
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hz
  change (1 : ℝ) / 4 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ (3 : ℝ) / 4
  rw [hz]
  norm_num

/-- `‖(2 * π * I : ℂ)‖ = 2 * π`, the norm of the value `∮ dz/z = 2 * π * I` of the handwritten
solution. -/
theorem norm_two_pi_mul_I : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp

/-- The lower bound of Conway VIII.1 Exercise 2: if `z ↦ z⁻¹` is approximated on the annulus
`Conway.K81c` within `ε` by a function holomorphic on `ball 0 1`, then `4/3 ≤ ε`.

This is the handwritten solution: on `Gamma = {‖z‖ = 3/4} ⊆ Conway.K81c` the approximation bounds
`‖z⁻¹ - g z‖` by `ε`, so the ML-estimate `circleIntegral.norm_integral_le_of_norm_le_const` gives
`‖∮ Gamma (fun z ↦ z⁻¹ - g z)‖ ≤ ε * (2 * π * 3/4)`, while Cauchy's theorem
`DiffContOnCl.circleIntegral_eq_zero` kills `∮ Gamma g` and
`circleIntegral.integral_sub_center_inv` evaluates `∮ Gamma (fun z ↦ z⁻¹)` as `2 * π * I`. -/
theorem approximableHolo_inv_le
    (h : ∃ g, DifferentiableOn ℂ g G81c ∧
      Within K81c ε (fun z : ↥K81c ↦ (z : ℂ)⁻¹) (fun z : ↥K81c ↦ g z)) :
    (4 : ℝ) / 3 ≤ ε := by
  obtain ⟨g, hg, hge⟩ := h
  have hR : (0 : ℝ) ≤ (3 : ℝ) / 4 := by norm_num
  -- Step 1: the ML-estimate, using that `Gamma ⊆ K81c`.
  have h1 : ∀ z ∈ sphere (0 : ℂ) ((3 : ℝ) / 4), ‖(z : ℂ)⁻¹ - g z‖ ≤ ε := fun z hz =>
    (hge ⟨z, sphere_three_div_four_subset_K81c hz⟩).le
  have hML : ‖∮ z in C(0, (3 : ℝ) / 4), (z : ℂ)⁻¹ - g z‖ ≤ 2 * π * ((3 : ℝ) / 4) * ε :=
    circleIntegral.norm_integral_le_of_norm_le_const hR h1
  -- Step 2: the two integrals of Step 1, `∮ Gamma (fun z ↦ z⁻¹) = 2 * π * I` and `∮ Gamma g = 0`.
  have hne : ∀ z ∈ sphere (0 : ℂ) ((3 : ℝ) / 4), (z : ℂ) ≠ 0 := by
    intro z hz hz0
    rw [Metric.mem_sphere, dist_eq_norm, hz0, sub_zero, norm_zero] at hz
    norm_num at hz
  have hinv : CircleIntegrable (fun z : ℂ ↦ z⁻¹) (0 : ℂ) ((3 : ℝ) / 4) :=
    ContinuousOn.circleIntegrable hR
      ((continuousOn_id : ContinuousOn (fun z : ℂ ↦ z) (sphere (0 : ℂ) ((3 : ℝ) / 4))).inv₀ hne)
  have hgc : CircleIntegrable g (0 : ℂ) ((3 : ℝ) / 4) :=
    ContinuousOn.circleIntegrable hR
      (hg.continuousOn.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num : ((3 : ℝ) / 4) < 1))))
  have hgz : (∮ z in C(0, (3 : ℝ) / 4), g z) = 0 :=
    DiffContOnCl.circleIntegral_eq_zero hR
      (DiffContOnCl.mk_ball (hg.mono (ball_subset_ball (by norm_num : ((3 : ℝ) / 4) ≤ (1 : ℝ))))
        (hg.continuousOn.mono (closedBall_subset_ball (by norm_num : ((3 : ℝ) / 4) < (1 : ℝ)))))
  have hI : (∮ z in C(0, (3 : ℝ) / 4), (z : ℂ)⁻¹ - g z) = 2 * π * Complex.I := by
    rw [circleIntegral.integral_sub hinv hgc, hgz]
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ)
      (by norm_num : ((3 : ℝ) / 4) ≠ 0)
  -- Step 3: `2 * π ≤ ε * (2 * π * 3/4)` forces `4/3 ≤ ε`.
  have h2 := hML
  rw [hI, norm_two_pi_mul_I] at h2
  by_contra hcon
  have h3 : 2 * π * ((3 : ℝ) / 4) * ε < 2 * π * ((3 : ℝ) / 4) * ((4 : ℝ) / 3) :=
    mul_lt_mul_of_pos_left (lt_of_not_ge hcon) (by positivity : (0 : ℝ) < 2 * π * (3 / 4))
  have h4 : (2 * π : ℝ) * ((3 : ℝ) / 4) * ((4 : ℝ) / 3) = 2 * π := by ring
  rw [h4] at h3
  linarith

/-- Conway VIII.1 Exercise 2 (printed p.201): with `Conway.G81c = B(0;1)` and the annulus
`Conway.K81c = {z | (1/4) ≤ ‖z‖ ∧ ‖z‖ ≤ 3/4}`, there are an open set `G1 ⊇ Conway.K81c` and a
function `f`, holomorphic on `G1`, which is *not* approximable on `Conway.K81c` by functions
holomorphic on `Conway.G81c`, in contrast with the positive statement of Conway's Exercise 4 for
polynomials. The witness produced here is `f z = z⁻¹` on `G1 = {z | 0 < ‖z‖}`. -/
theorem ex81c :
    ∃ (f : ℂ → ℂ) (G1 : Set ℂ),
      IsOpen G1 ∧ K81c ⊆ G1 ∧ DifferentiableOn ℂ f G1 ∧
        ¬ ApproximableHolo G81c K81c f :=
  ⟨fun z ↦ z⁻¹, {z | (0 : ℝ) < ‖(z : ℂ)‖},
    isOpen_lt (f := fun _ : ℂ ↦ (0 : ℝ)) (g := fun z : ℂ ↦ ‖(z : ℂ)‖) continuous_const
      continuous_norm,
    fun z hz => (by norm_num : (0 : ℝ) < (1 : ℝ) / 4).trans_le hz.1,
    differentiableOn_id.inv fun _ hz => norm_pos_iff.mp (Set.mem_ofPred.mp hz),
    fun h => absurd (approximableHolo_inv_le (h 1 one_pos)) (by norm_num)⟩

end
end Conway

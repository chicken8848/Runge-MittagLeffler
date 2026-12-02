/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Cofinite
public import Conway.Basic

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercises 1, 2 and 5

This file starts the formalization of Conway's Exercises of Chapter VII Section 5 (infinite
products and the Weierstrass factorization theorem), following the handwritten solution set
(`CA7.pdf`) whose LaTeX version is `pdf/sol75.tex`.

* `Conway.ProdConverges`, `Conway.ProdConvergesAbsolutely`: Conway's Definitions 5.1 and 5.5;
* `Conway.ex75_ex1`: `∏ (1 + zₙ)` converges absolutely iff `∏ (1 + |zₙ|)` converges;
* `Conway.ex75_ex2`: `Tendsto (fun z ↦ log (1 + z) / z) (𝓝[≠] 0) (𝓝 1)`;
* `Conway.ex75_ex5`: `∏ n⁻ᵖ` converges (trivially, to `0`) for every `p > 0`.

Mathlib's `HasProd`/`tprod` follow the "net over finsets" convention and `Multipliable` requires
all but finitely many factors to be a unit, so Conway's Definition 5.1 has no counterpart and is
stated from scratch below: the sequence of partial products `∏ n < N, z n` has a limit.  With this
definition a product *may* converge to `0` ("converges trivially", Conway p.165); Exercise 5 shows
that this really happens.

The remaining exercises of §5 are formalized in `Conway.Ex75b`, and Conway §6 in `Conway.Ex76`.
-/

open Set Filter TopologicalSpace Metric
open scoped Topology BigOperators

@[expose] public section

namespace Conway

noncomputable section

/-! ## Infinite products of complex numbers: Conway's Definitions 5.1 and 5.5 -/

/-- `∏ z n` converges, in the sense of Conway VII.5 Definition 5.1: the sequence of partial
products `∏ n < N, z n` has a limit `p` in `ℂ`, which is then the value of the infinite product.
Conway notes (p.165) that if the limit is `0` --- as happens for `∏ n⁻ᵖ`, `p > 0`, see
`Conway.ex75_ex5` --- then the convergence is *trivial*. -/
def ProdConverges (z : ℕ → ℂ) : Prop :=
  ∃ p, Tendsto (fun N ↦ ∏ n ∈ Finset.range N, z n) atTop (𝓝 p)

/-- `∏ w n` converges absolutely, in the sense of Conway VII.5 Definition 5.5: the series of
logarithms `Σ Complex.log (w n)` converges absolutely.  Conway phrases the definition for
sequences of factors whose real part is positive, so that `Complex.log` is the branch of the
logarithm used in that section (p.165--166); see `Conway.ex75_ex1`. -/
def ProdConvergesAbsolutely (w : ℕ → ℂ) : Prop := Summable fun n ↦ ‖Complex.log (w n)‖

/-! ## Elementary tools -/

/-- The canonical inclusion `ℝ → ℂ` commutes with finite products. -/
theorem prod_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (f i : ℂ)) = ((∏ i ∈ s, f i : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has, ih]
      exact (Complex.ofReal_mul _ _).symm

/-- `1 ≤ ∏ k ∈ s, (1 + f k)` for non-negative `f`; the elementary inequality used in the solution
of Conway VII.5 Exercise 1. -/
theorem one_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.prod_insert has]
      nlinarith [hf a (Finset.mem_insert_self a s),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `∑ k ∈ s, f k ≤ ∏ k ∈ s, (1 + f k)` for non-negative `f`; the elementary inequality used in
the solution of Conway VII.5 Exercise 1. -/
theorem sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has]
      nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
        one_le_prod_one_add s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
        hf a (Finset.mem_insert_self a s)]

/-- Comparison test away from finitely many indices: if `0 ≤ f ≤ g` eventually and `g` is
summable, then so is `f`. -/
theorem summable_of_nonneg_of_eventually_le {f g : ℕ → ℝ} (hg : Summable g)
    (hf : ∀ n, 0 ≤ f n) (h : ∀ᶠ n in atTop, f n ≤ g n) : Summable f := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have htail : Summable (fun n ↦ g (n + N)) := (summable_nat_add_iff N).mpr hg
  have hF : Summable (fun n ↦ f (n + N)) :=
    Summable.of_nonneg_of_le (fun n ↦ hf (n + N))
      (fun n ↦ hN (n + N) (Nat.le_add_left N n)) htail
  exact (summable_nat_add_iff N).mp hF

/-- The terms of a summable series tend to `0`.  Mathlib only has this for the cofinite filter
(`Summable.tendsto_cofinite_zero`); `Filter.Nat.cofinite_eq_atTop` turns it into the usual form. -/
theorem tendsto_atTop_zero_of_summable {E : Type*} [SeminormedAddCommGroup E] [T2Space E]
    {f : ℕ → E} (hf : Summable f) : Tendsto f atTop (𝓝 0) := by
  rw [← Nat.cofinite_eq_atTop]
  exact hf.tendsto_cofinite_zero

/-- A limit of real numbers is also a limit in `ℂ`, because the inclusion `ℝ → ℂ` is
continuous. -/
theorem tendsto_ofReal_complex {ι : Type*} {f : ι → ℝ} {a : ℝ} {l : Filter ι}
    (h : Tendsto f l (𝓝 a)) : Tendsto (fun i ↦ (f i : ℂ)) l (𝓝 (a : ℂ)) :=
  ((Complex.continuous_ofReal.continuousAt :
      ContinuousAt (fun r : ℝ ↦ (r : ℂ)) a).tendsto).comp h

/-- A real-valued map that tends to `0` along a filter is eventually smaller than any positive
number. -/
theorem eventually_lt_of_tendstoZero {α : Type*} {f : α → ℝ} {l : Filter α}
    (hf : Tendsto f l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in l, f x < ε := by
  have hsub : Metric.ball (0 : ℝ) ε ⊆ {y : ℝ | y < ε} := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
    exact hy.2
  exact hf (mem_of_superset (ball_mem_nhds (0 : ℝ) hε) hsub)

/-- A complex-valued map that tends to `0` along a filter has eventually small norm. -/
theorem eventually_norm_lt_of_tendstoZero {α : Type*} {f : α → ℂ} {l : Filter α}
    (hf : Tendsto f l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in l, ‖f x‖ < ε :=
  hf (mem_of_superset (ball_mem_nhds (0 : ℂ) hε) fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hx
    exact hx)

/-- A series of non-negative real numbers whose finite partial sums are bounded above is summable:
the monotone convergence theorem, in the form Mathlib states it for series indexed by an arbitrary
type (`hasSum_of_isLUB_of_nonneg`). -/
theorem summable_of_nonneg_of_bddSum {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hbdd : ∃ C, ∀ s : Finset ℕ, ∑ n ∈ s, f n ≤ C) : Summable f := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨⨆ s : Finset ℕ, ∑ n ∈ s, f n, ?_⟩
  have hbdd' : BddAbove (Set.range fun s : Finset ℕ ↦ ∑ n ∈ s, f n) :=
    ⟨C, fun _ h ↦ by obtain ⟨s, rfl⟩ := h; exact hC s⟩
  exact hasSum_of_isLUB_of_nonneg _ hf (isLUB_ciSup hbdd')

/-- Same, with the boundedness hypothesis stated for the initial segments `∑ n < N`. -/
theorem summable_of_nonneg_of_bddSum_range {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hbdd : ∃ C, ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ C) : Summable f := by
  obtain ⟨C, hC⟩ := hbdd
  refine summable_of_nonneg_of_bddSum hf ⟨C, fun s ↦ ?_⟩
  classical
  by_cases hs : s.Nonempty
  · have hsub : s ⊆ Finset.range (s.max' hs + 1) := fun x hx ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s x hx))
    calc ∑ n ∈ s, f n ≤ ∑ n ∈ Finset.range (s.max' hs + 1), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hf n
      _ ≤ C := hC _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    simpa using hC 0

/-- `∏ k ∈ s, (1 + a k) = exp (∑ k ∈ s, log (1 + a k))` for non-negative `a`: products of
positive real numbers are best handled through the real logarithm. -/
theorem prod_one_add_eq_exp_sum_log {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∏ n ∈ Finset.range N, (1 + a n) =
      Real.exp (∑ n ∈ Finset.range N, Real.log (1 + a n)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun n _ ↦ ?_)
  rw [Real.exp_log]
  linarith [ha n]

/-! ## Conway's estimates for `Complex.log (1 + z)` -/

/-- `(1 - r)⁻¹ ≤ 2` for `r ≤ 1/2`. -/
theorem inv_one_sub_le_two {r : ℝ} (hr : r ≤ 1 / 2) : (1 - r)⁻¹ ≤ 2 := by
  rw [inv_eq_one_div, div_le_iff₀]
  · linarith
  · linarith

/-- Conway's estimate (VII.5 (5.3)), quadratic form: for `‖z‖ ≤ 1/2`, `‖log (1 + z) - z‖ ≤ ‖z‖²`.
This is Conway's inequality `|log(1+z) - z| ≤ |z|²/2 * (1 - |z|)⁻¹` (obtained from the Taylor series
of `log (1 + z)`, Conway's proof of (5.3)) together with `(1 - ‖z‖)⁻¹ ≤ 2`. -/
theorem norm_log_one_add_sub_self_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := by linarith
  have h3 : (1 - ‖z‖)⁻¹ / 2 ≤ 1 := by linarith [inv_one_sub_le_two hz]
  have h4 : ‖z‖ ^ 2 * ((1 - ‖z‖)⁻¹ / 2) ≤ ‖z‖ ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 :=
      Complex.norm_log_one_add_sub_self_le hz1
    _ = ‖z‖ ^ 2 * ((1 - ‖z‖)⁻¹ / 2) := mul_div_assoc _ _ _
    _ ≤ ‖z‖ ^ 2 * 1 := h4
    _ = ‖z‖ ^ 2 := mul_one _

/-- Conway's estimate (VII.5 (5.3)): for `‖z‖ ≤ 1/2`, `‖log (1 + z) - z‖ ≤ ‖z‖ / 2`. -/
theorem norm_log_one_add_sub_self_le_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ / 2 := by
  have hsq : ‖z‖ ^ 2 ≤ ‖z‖ / 2 := by
    rw [sq, div_eq_mul_one_div]
    gcongr
  calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := norm_log_one_add_sub_self_le_sq hz
    _ ≤ ‖z‖ / 2 := hsq

/-- Conway's estimates (VII.5 (5.3)), lower half: for `‖z‖ ≤ 1/2`, `‖z‖ ≤ 2 ‖log (1 + z)‖`. -/
theorem norm_le_two_norm_log_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖z‖ ≤ 2 * ‖Complex.log (1 + z)‖ := by
  have h1 : ‖z - Complex.log (1 + z)‖ ≤ ‖z‖ / 2 := by
    rw [norm_sub_rev]
    exact norm_log_one_add_sub_self_le_half hz
  have h0 := norm_add_le (z - Complex.log (1 + z)) (Complex.log (1 + z))
  rw [sub_add_cancel] at h0
  linarith [norm_nonneg (Complex.log (1 + z)), norm_nonneg z]

/-- Conway's estimates (VII.5 (5.3)), upper half: for `‖z‖ ≤ 1/2`, `‖log (1 + z)‖ ≤ 2 ‖z‖`. -/
theorem norm_log_one_add_le_two {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have heq : z + (Complex.log (1 + z) - z) = Complex.log (1 + z) := by abel
  have h0 := norm_add_le z (Complex.log (1 + z) - z)
  rw [heq] at h0
  linarith [norm_log_one_add_sub_self_le_half hz, norm_nonneg z]

/-! ## Exercise 1 -/

/-- The two sides of Conway VII.5 Exercise 1 are both equivalent to `Σ ‖z n‖ < ∞`: absolute
convergence of `∏ (1 + z n)` (Conway's Definition 5.5) is equivalent to summability of `‖z n‖`, by
the comparability estimates `norm_log_one_add_le_two` and `norm_le_two_norm_log_one_add`.  This is
the content of Conway's (5.4)/(5.6).

The hypothesis `-1 < (z n).re` guarantees that `1 + z n ≠ 0`, so that `Complex.log (1 + z n)` is a
logarithm of `1 + z n` (`Complex.exp_log`). -/
theorem summable_norm_log_one_add_iff {z : ℕ → ℂ} (hz : ∀ n, -1 < (z n).re) :
    (Summable fun n ↦ ‖Complex.log (1 + z n)‖) ↔ Summable fun n ↦ ‖z n‖ := by
  have hne (n : ℕ) : (1 : ℂ) + z n ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.zero_re, Complex.one_re, Complex.add_re] at hre
    linarith [hz n]
  constructor
  · intro h
    -- `z n → 0`, because `Complex.log (1 + z n) → 0` and `Complex.exp` is continuous; after that
    -- the lower estimate `norm_le_two_norm_log_one_add` gives the comparison.
    have hlog0 : Tendsto (fun n ↦ Complex.log (1 + z n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simpa using tendsto_atTop_zero_of_summable h
    have h1 : Tendsto (fun n ↦ (1 : ℂ) + z n) atTop (𝓝 1) := by
      have h2 := (Complex.continuous_exp.tendsto (0 : ℂ)).comp hlog0
      simpa [Complex.exp_zero] using h2.congr (fun n ↦ Complex.exp_log (hne n))
    have hz0 : Tendsto (fun n ↦ z n) atTop (𝓝 0) := by
      simpa using h1.sub (tendsto_const_nhds : Tendsto (fun _n ↦ (1 : ℂ)) atTop (𝓝 1))
    refine summable_of_nonneg_of_eventually_le (h.add h) (fun n ↦ norm_nonneg _)
      ((eventually_norm_lt_of_tendstoZero hz0 (by norm_num : (0 : ℝ) < 1 / 2)).mono fun n hn ↦
        by linarith [norm_le_two_norm_log_one_add hn.le])
  · intro h
    have hn0 : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 0) := tendsto_atTop_zero_of_summable h
    refine summable_of_nonneg_of_eventually_le (h.add h) (fun n ↦ norm_nonneg _)
      ((eventually_lt_of_tendstoZero hn0 (by norm_num : (0 : ℝ) < 1 / 2)).mono fun n hn ↦
        by linarith [norm_log_one_add_le_two hn.le])

/-- Conway VII.5, Exercise 1: `∏ (1 + z n)` converges absolutely if and only if
`∏ (1 + |z n|)` converges.

The hypothesis `-1 < (z n).re` is Conway's: Definition 5.5 speaks about absolute convergence of
products of factors with positive real part (here the factors are `1 + z n`), and it makes
`Complex.log (1 + z n)` a logarithm of `1 + z n`.

Both statements are equivalent to `Σ ‖z n‖ < ∞` (`summable_norm_log_one_add_iff`): the forward
implication writes `∏ (1 + |z n|)` as `exp (∑ log (1 + |z n|))` and uses the continuity of `exp`,
and the converse uses `∑ k ≤ N, |z k| ≤ ∏ k ≤ N, (1 + |z k|)` together with the monotone
convergence theorem (`summable_of_nonneg_of_bddSum_range`). -/
theorem ex75_ex1 (z : ℕ → ℂ) (hz : ∀ n, -1 < (z n).re) :
    ProdConvergesAbsolutely (fun n ↦ 1 + z n) ↔
      ProdConverges fun n ↦ ((1 + ‖z n‖ : ℝ) : ℂ) := by
  have hiff : ProdConvergesAbsolutely (fun n ↦ 1 + z n) ↔ Summable fun n ↦ ‖z n‖ := by
    simp only [ProdConvergesAbsolutely]
    exact summable_norm_log_one_add_iff hz
  constructor
  · intro h
    obtain ⟨hsum, hsumlog⟩ : (Summable fun n ↦ ‖z n‖) ∧
        (Summable fun n ↦ Real.log (1 + ‖z n‖)) := by
      refine ⟨hiff.mp h, Summable.of_nonneg_of_le ?_ ?_ (hiff.mp h)⟩
      · intro n
        exact Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
      · intro n
        have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖z n‖)
        linarith [norm_nonneg (z n)]
    refine ⟨((Real.exp (∑' n, Real.log (1 + ‖z n‖)) : ℝ) : ℂ), ?_⟩
    have htend : Tendsto (fun N ↦ Real.exp (∑ n ∈ Finset.range N, Real.log (1 + ‖z n‖)))
        atTop (𝓝 (Real.exp (∑' n, Real.log (1 + ‖z n‖)))) :=
      (Real.continuous_exp.tendsto _).comp hsumlog.hasSum.tendsto_sum_nat
    have h2 : (fun N ↦ ∏ n ∈ Finset.range N, ((1 + ‖z n‖ : ℝ) : ℂ)) =
        (fun N ↦ ((Real.exp (∑ n ∈ Finset.range N, Real.log (1 + ‖z n‖)) : ℝ) : ℂ)) := by
      funext N
      rw [prod_coe, prod_one_add_eq_exp_sum_log (fun n ↦ norm_nonneg _)]
    rw [h2]
    exact tendsto_ofReal_complex htend
  · intro h
    obtain ⟨p, hp⟩ := h
    -- the partial products are bounded, since they converge
    have hbdd : ∃ C, ∀ N : ℕ, ‖∏ n ∈ Finset.range N, ((1 + ‖z n‖ : ℝ) : ℂ)‖ ≤ C := by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hp (Metric.ball_mem_nhds p one_pos))
      refine ⟨‖p‖ + 1 + ∑ k ∈ Finset.range N₀, ‖∏ n ∈ Finset.range k,
          ((1 + ‖z n‖ : ℝ) : ℂ)‖, fun N ↦ ?_⟩
      have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.range N₀, ‖∏ n ∈ Finset.range k,
          ((1 + ‖z n‖ : ℝ) : ℂ)‖ :=
        Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      rcases lt_or_ge N N₀ with hN | hN
      · have h1 := Finset.single_le_sum (fun k _ ↦ norm_nonneg (∏ n ∈ Finset.range k,
          ((1 + ‖z n‖ : ℝ) : ℂ))) (Finset.mem_range.mpr hN)
        exact h1.trans (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ ‖p‖ + 1))
      · have h1 := hN₀ N hN
        rw [Metric.mem_ball, dist_eq_norm] at h1
        have hkey : ‖∏ n ∈ Finset.range N, ((1 + ‖z n‖ : ℝ) : ℂ)‖ ≤ ‖p‖ + 1 := by
          have h2 := norm_add_le (∏ n ∈ Finset.range N, ((1 + ‖z n‖ : ℝ) : ℂ) - p) p
          rw [sub_add_cancel] at h2
          linarith [le_of_lt h1]
        linarith [hsum]
    obtain ⟨C, hC⟩ := hbdd
    have hnrm (N : ℕ) :
        ‖∏ n ∈ Finset.range N, ((1 + ‖z n‖ : ℝ) : ℂ)‖ = ∏ n ∈ Finset.range N, (1 + ‖z n‖ : ℝ) := by
      have hge : 0 ≤ ∏ n ∈ Finset.range N, (1 + ‖z n‖ : ℝ) :=
        (by norm_num : (0 : ℝ) ≤ 1).trans
          (one_le_prod_one_add (Finset.range N) (fun n ↦ ‖z n‖) fun n _ ↦ norm_nonneg _)
      rw [prod_coe, Complex.norm_of_nonneg hge]
    refine hiff.mpr (summable_of_nonneg_of_bddSum_range (fun n ↦ norm_nonneg _)
      ⟨C, fun N ↦ ?_⟩)
    calc ∑ n ∈ Finset.range N, ‖z n‖ ≤ ∏ n ∈ Finset.range N, (1 + ‖z n‖ : ℝ) :=
        sum_le_prod_one_add (Finset.range N) (fun n ↦ ‖z n‖) fun n _ ↦ norm_nonneg _
      _ = ‖∏ n ∈ Finset.range N, ((1 + ‖z n‖ : ℝ) : ℂ)‖ := (hnrm N).symm
      _ ≤ C := hC N

/-! ## Exercise 2 -/

/-- Conway VII.5, Exercise 2: `lim z → 0, log (1 + z) / z = 1`.

The proof is the quadratic estimate `‖log (1 + z) - z‖ ≤ ‖z‖²` (`norm_log_one_add_sub_self_le_sq`,
Conway's estimate (5.3)) divided by `‖z‖`, followed by the squeeze theorem (`squeeze_zero_norm'`).
In the book this is proved by expanding the Taylor series of `log (1 + z)`; the estimate used here
is Conway's (5.3), which is itself obtained from that series. -/
theorem ex75_ex2 : Tendsto (fun z ↦ Complex.log (1 + z) / z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hnorm0 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hmain : ∀ᶠ (z : ℂ) in (𝓝[≠] (0 : ℂ)), ‖Complex.log (1 + z) / z - 1‖ ≤ ‖z‖ := by
    filter_upwards [eventually_lt_of_tendstoZero hnorm0 (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_mem_nhdsWithin] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0'
    have h2 : Complex.log (1 + z) / z - 1 = (Complex.log (1 + z) - z) / z :=
      calc Complex.log (1 + z) / z - 1 = Complex.log (1 + z) / z - z / z := by rw [div_self hz0']
        _ = (Complex.log (1 + z) - z) / z := (sub_div _ _ _).symm
    rw [h2, norm_div]
    refine (div_le_iff₀ hpos).mpr ?_
    rw [← sq]
    exact norm_log_one_add_sub_self_le_sq hz.le
  have h1 : Tendsto (fun z ↦ Complex.log (1 + z) / z - 1) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    squeeze_zero_norm' hmain hnorm0
  have h2 := h1.add (tendsto_const_nhds :
      Tendsto (fun _z : ℂ ↦ (1 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 1))
  rw [show (fun z : ℂ ↦ Complex.log (1 + z) / z - 1 + 1) = (fun z ↦ Complex.log (1 + z) / z)
    from funext fun z ↦ sub_add_cancel _ _] at h2
  simpa using h2

/-! ## Exercise 5 -/

/-- The partial products of `∏ n⁻ᵖ` are `(N!)⁻ᵖ`. -/
theorem prod_range_inv_rpow (p : ℝ) : ∀ N : ℕ,
    ∏ n ∈ Finset.range N, (((n + 1 : ℝ) ^ p)⁻¹ : ℝ) = ((Nat.factorial N : ℝ) ^ p)⁻¹ := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity), Nat.cast_add, Nat.cast_one,
        ← mul_inv_rev]

/-- `n !` tends to infinity in `ℝ`. -/
theorem tendsto_realFactorial_atTop : Tendsto (fun N : ℕ ↦ (N.factorial : ℝ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt b
  refine ⟨M, fun N hN ↦ ?_⟩
  have h2 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3 : (N : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial N
  linarith

/-- Conway VII.5, Exercise 5: for `p > 0` the product `∏ 1/nᵖ` converges, but only *trivially*:
its partial products are `(N!)⁻ᵖ → 0`, and its factors `n⁻ᵖ` do not tend to `1`.  (Conway,
p.165: a product whose partial products tend to `0` is said to converge trivially; a product of
non-zero factors can only converge to a non-zero limit if its factors tend to `1`.) -/
theorem ex75_ex5 (p : ℝ) (hp : 0 < p) :
    ProdConverges fun n ↦ ((((n + 1 : ℝ) ^ p)⁻¹ : ℝ) : ℂ) := by
  have hprod (N : ℕ) : ∏ n ∈ Finset.range N, ((((n + 1 : ℝ) ^ p)⁻¹ : ℝ) : ℂ) =
      (((Nat.factorial N : ℝ) ^ p)⁻¹ : ℝ) := by
    rw [prod_coe, prod_range_inv_rpow p]
  have h0 : Tendsto (fun N ↦ ((Nat.factorial N : ℝ) ^ p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp).comp tendsto_realFactorial_atTop)
  refine ⟨0, ?_⟩
  convert tendsto_ofReal_complex h0 using 1
  ext N
  exact hprod N

end

end Conway

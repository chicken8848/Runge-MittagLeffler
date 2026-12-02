/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Order.Filter.AtTopBot.Field
public import Conway.Ex75
public import Conway.Weierstrass

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercises 3, 6, 7 and 8

This file continues the formalization of Conway's Exercises of Chapter VII Section 5 started in
`Conway.Ex75`, following the handwritten solution set (`CA7.pdf`) whose LaTeX version is
`pdf/sol75.tex`.

* `Conway.ex75_ex3`: a greatest common divisor for two functions of `ℋ(G)` (Conway VII.5.3);
* `Conway.ex75_ex6_abs`, `Conway.not_prodConverges_ex75_ex6`: `∏ (1 + 𝗂/n)` converges
  absolutely (its factors have modulus `√(1 + 1/n²)`) but does not converge, because the
  arguments `Φ N = ∑ n < N, arctan(1/(n+1))` tend to infinity with steps tending to zero, so the
  partial products keep crossing the half-planes `Re z > 0` and `Re z < 0` (Conway VII.5.6);
* `Conway.ex75_ex7`: `∏ (1 - 1/n²)` converges (Conway VII.5.7);
* `Conway.ex75_ex8_*`: the products `∏ (1 - zⁿ)` and `∏ (1 + z^(2ⁿ))`, whose unit circle is a
  natural boundary (Conway VII.5.8).

The construction is the one of the handwritten solution: `Conway.weierstrassZeros` (Conway Theorem
5.15) provides `h ∈ ℋ(G)` vanishing at `z` to the order `min (ord f z) (ord g z)`,
`Conway.exists_analyticOn_mul` divides `f` and `g` by it, and the identity theorem
(`Conway.analyticOrderAt_ne_top`) says the two quotients have no common zero.

The remaining exercises of §5 are formalized in `Conway.Ex75c` and `Conway.Ex75d`, and Conway §6 in
`Conway.Ex76`.
-/

open Set Filter TopologicalSpace Metric
open scoped Topology BigOperators Real

@[expose] public section

noncomputable section

namespace Conway

variable {G : Set ℂ}

/-- The natural-number valued vanishing order `analyticOrderNatAt` only depends on the germ. -/
theorem analyticOrderNatAt_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    analyticOrderNatAt f z = analyticOrderNatAt g z :=
  congrArg ENat.toNat (analyticOrderAt_congr h)

/-- **Conway VII.5.3.** If `f` and `g` are analytic on the region `G`, then `f = h · f₁` and
`g = h · g₁` for analytic `f₁`, `g₁`, `h` on `G` whose values are never simultaneously zero.

In the language of the text, `ℋ(G)` is a GCD domain: `h` is a greatest common divisor of `f` and
`g`, its order at `z` being `min (ord f z) (ord g z)`.

*Proof (the handwritten solution).* The degenerate cases in which one of the functions vanishes
identically are immediate (`h` is then the other function, or `0`). Otherwise the common zeros of
`f` and `g` form a discrete subset of `G`, because they are contained in the zero set of `f`, and
Theorem 5.15 gives `h ∈ ℋ(G)` with `ord h z = min (ord f z) (ord g z)`. Since `ord h ≤ ord f`,
`Conway.exists_analyticOn_mul` gives `f₁ ∈ ℋ(G)` with `f = h · f₁`, and likewise `g₁` with
`g = h · g₁`. Were `f₁ a = g₁ a = 0`, then
`ord f a = ord h a + ord f₁ a > ord h a` and likewise `ord g a > ord h a`, so
`ord h a = min (ord f a) (ord g a) > ord h a`: absurd. -/
theorem ex75_ex3 (hG : IsOpen G) (hGc : IsConnected G) {f g : ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) (hg : AnalyticOn ℂ g G) :
    ∃ f₁ g₁ h : ℂ → ℂ, AnalyticOn ℂ f₁ G ∧ AnalyticOn ℂ g₁ G ∧ AnalyticOn ℂ h G ∧
      (∀ z ∈ G, f z = h z * f₁ z) ∧ (∀ z ∈ G, g z = h z * g₁ z) ∧
      ∀ z ∈ G, ¬(f₁ z = 0 ∧ g₁ z = 0) := by
  rcases em (∃ z ∈ G, f z ≠ 0) with hfnz | hfz
  · rcases em (∃ z ∈ G, g z ≠ 0) with hgnz | hgz
    -- ---- the generic case: neither `f` nor `g` vanishes identically on `G` ----
    · have hfnt : ∀ z ∈ G, analyticOrderAt f z ≠ ⊤ := analyticOrderAt_ne_top hG hGc hf hfnz
      have hgnt : ∀ z ∈ G, analyticOrderAt g z ≠ ⊤ := analyticOrderAt_ne_top hG hGc hg hgnz
      -- Step 1: the prescribed order is the minimum of the two orders, on all of `ℂ`
      let ord0 : ℂ → ℕ := fun z ↦ min (analyticOrderNatAt f z) (analyticOrderNatAt g z)
      -- Step 2: its support is discrete in `G`, being contained in the zero set of `f`
      have hsub : {z | 0 < ord0 z} ⊆ f ⁻¹' {0} := by
        intro z hz
        exact apply_eq_zero_of_analyticOrderNatAt_ne_zero
          (ne_of_gt (lt_of_lt_of_le hz (min_le_left _ _)))
      have hdis : NoAccumulationIn {z | 0 < ord0 z} G :=
        NoAccumulationIn.mono_left
          (noAccumulationIn_zeroSet_of_analyticOrderAt
            (hG.analyticOn_iff_analyticOnNhd.mp hf) hfnt) hsub
      -- Step 3: Theorem 5.15 produces the greatest common divisor `h`
      obtain ⟨h, hh, hoverh⟩ := weierstrassZeros hG hGc ord0 hdis
      have hHnt : ∀ z ∈ G, analyticOrderAt h z ≠ ⊤ := fun z hz ↦ by
        rw [hoverh z hz]; exact ENat.natCast_ne_top _
      have hHz : ∀ z ∈ G,
          analyticOrderNatAt h z = min (analyticOrderNatAt f z) (analyticOrderNatAt g z) := by
        intro z hz
        change (analyticOrderAt h z).toNat = ord0 z
        rw [hoverh z hz]
        exact ENat.toNat_natCast _
      -- Step 4: `h` divides `f` and `g` in `ℋ(G)`
      have horder_f : ∀ z ∈ G, analyticOrderAt h z ≤ analyticOrderAt f z := by
        intro z hz
        rw [hoverh z hz, ← Nat.cast_analyticOrderNatAt (hfnt z hz)]
        exact ENat.natCast_le_natCast.mpr (min_le_left _ _)
      have horder_g : ∀ z ∈ G, analyticOrderAt h z ≤ analyticOrderAt g z := by
        intro z hz
        rw [hoverh z hz, ← Nat.cast_analyticOrderNatAt (hgnt z hz)]
        exact ENat.natCast_le_natCast.mpr (min_le_right _ _)
      obtain ⟨f₁, hf₁, hf_eq⟩ := exists_analyticOn_mul hG hh hf hHnt horder_f
      obtain ⟨g₁, hg₁, hg_eq⟩ := exists_analyticOn_mul hG hh hg hHnt horder_g
      refine ⟨f₁, g₁, h, hf₁, hg₁, hh, hf_eq, hg_eq, ?_⟩
      intro z hz hcom
      obtain ⟨hf1z, hg1z⟩ := hcom
      have hh_an : AnalyticAt ℂ h z := hh.analyticAt (hG.mem_nhds hz)
      have hf1_an : AnalyticAt ℂ f₁ z := hf₁.analyticAt (hG.mem_nhds hz)
      have hg1_an : AnalyticAt ℂ g₁ z := hg₁.analyticAt (hG.mem_nhds hz)
      have fev : f =ᶠ[𝓝 z] h * f₁ := by
        filter_upwards [hG.mem_nhds hz] with w hw
        simpa using hf_eq w hw
      have gev : g =ᶠ[𝓝 z] h * g₁ := by
        filter_upwards [hG.mem_nhds hz] with w hw
        simpa using hg_eq w hw
      -- the quotients do not vanish identically near `z`, for otherwise `f` would
      have hf1nt : analyticOrderAt f₁ z ≠ ⊤ := by
        intro htop
        refine hfnt z hz ?_
        rw [analyticOrderAt_congr fev]
        exact analyticOrderAt_mul_eq_top_of_right htop
      have hg1nt : analyticOrderAt g₁ z ≠ ⊤ := by
        intro htop
        refine hgnt z hz ?_
        rw [analyticOrderAt_congr gev]
        exact analyticOrderAt_mul_eq_top_of_right htop
      have hf1pos : analyticOrderNatAt f₁ z ≠ 0 := by
        intro h0
        refine absurd ?_ (hf1_an.analyticOrderAt_ne_zero.mpr hf1z)
        have := (Nat.cast_analyticOrderNatAt hf1nt).symm
        rw [h0] at this
        simpa using this
      have hg1pos : analyticOrderNatAt g₁ z ≠ 0 := by
        intro h0
        refine absurd ?_ (hg1_an.analyticOrderAt_ne_zero.mpr hg1z)
        have := (Nat.cast_analyticOrderNatAt hg1nt).symm
        rw [h0] at this
        simpa using this
      -- the orders add under multiplication, so `f` and `g` both vanish to strictly higher order
      have hord_f : analyticOrderNatAt f z = analyticOrderNatAt h z + analyticOrderNatAt f₁ z := by
        rw [analyticOrderNatAt_of_eventuallyEq fev,
          analyticOrderNatAt_mul hh_an hf1_an (hHnt z hz) hf1nt]
      have hord_g : analyticOrderNatAt g z = analyticOrderNatAt h z + analyticOrderNatAt g₁ z := by
        rw [analyticOrderNatAt_of_eventuallyEq gev,
          analyticOrderNatAt_mul hh_an hg1_an (hHnt z hz) hg1nt]
      have hf1gt : 0 < analyticOrderNatAt f₁ z := Nat.pos_of_ne_zero hf1pos
      have hg1gt : 0 < analyticOrderNatAt g₁ z := Nat.pos_of_ne_zero hg1pos
      have hlt :
          analyticOrderNatAt h z < min (analyticOrderNatAt f z) (analyticOrderNatAt g z) := by
        rw [lt_min_iff]
        exact ⟨by omega, by omega⟩
      rw [← hHz z hz] at hlt
      exact absurd hlt (lt_irrefl _)
    -- ---- `g ≡ 0` on `G`, `f ≢ 0`: take `h := f` ----
    · have hg0 : ∀ z ∈ G, g z = 0 := by
        intro z hz
        by_contra h
        exact hgz ⟨z, hz, h⟩
      refine ⟨1, 0, f, analyticOn_const, analyticOn_const, hf, ?_, ?_, ?_⟩
      · intro z hz
        simp
      · intro z hz
        rw [hg0 z hz]
        simp
      · intro z hz hc
        exact one_ne_zero hc.1
  · rcases em (∃ z ∈ G, g z ≠ 0) with hgnz | hgz
    -- ---- `f ≡ 0` on `G`, `g ≢ 0`: take `h := g` ----
    · have hf0 : ∀ z ∈ G, f z = 0 := by
        intro z hz
        by_contra h
        exact hfz ⟨z, hz, h⟩
      refine ⟨0, 1, g, analyticOn_const, analyticOn_const, hg, ?_, ?_, ?_⟩
      · intro z hz
        rw [hf0 z hz]
        simp
      · intro z hz
        simp
      · intro z hz hc
        exact one_ne_zero hc.2
    -- ---- both `f` and `g` vanish on `G`: take `h := 0` ----
    · have hf0 : ∀ z ∈ G, f z = 0 := by
        intro z hz
        by_contra h
        exact hfz ⟨z, hz, h⟩
      have hg0 : ∀ z ∈ G, g z = 0 := by
        intro z hz
        by_contra h
        exact hgz ⟨z, hz, h⟩
      refine ⟨1, 1, 0, analyticOn_const, analyticOn_const, analyticOn_const, ?_, ?_, ?_⟩
      · intro z hz
        rw [hf0 z hz]
        simp
      · intro z hz
        rw [hg0 z hz]
        simp
      · intro z hz hc
        exact one_ne_zero hc.1

/-! ## Auxiliary lemmas: sufficient conditions for a product to converge -/

/-- A product whose non-zero factors have summable logarithms converges, to the exponential of the
sum of the logarithms: the partial products are `Complex.exp` of the partial sums. -/
theorem prodConverges_of_summable_log {w : ℕ → ℂ} (hw0 : ∀ n, w n ≠ 0)
    (hw : Summable fun n ↦ Complex.log (w n)) : ProdConverges w := by
  obtain ⟨S, hS⟩ := hw
  refine ⟨Complex.exp S, ?_⟩
  have h : (fun N ↦ ∏ n ∈ Finset.range N, w n) =
      fun N ↦ Complex.exp (∑ n ∈ Finset.range N, Complex.log (w n)) := by
    funext N
    rw [Complex.exp_sum, Finset.prod_congr rfl]
    intro n _
    exact (Complex.exp_log (hw0 n)).symm
  rw [h]
  exact (Complex.continuous_exp.continuousAt.tendsto).comp hS.tendsto_sum_nat

/-- Conway VII.5 Theorem 5.6, the easy direction: if `∑ ‖z n‖` converges and no factor `1 + z n`
vanishes, then `∏ (1 + z n)` converges absolutely (hence converges).  The proof runs through
`log`: eventually `‖log (1 + z n)‖ ≤ 2 ‖z n‖` (`Conway.norm_log_one_add_le_two`). -/
theorem prodConverges_of_summable_norm {z : ℕ → ℂ} (hz : Summable fun n ↦ ‖z n‖)
    (h1 : ∀ n, ‖z n‖ < 1) : ProdConverges fun n ↦ 1 + z n := by
  refine prodConverges_of_summable_log (fun n ↦ ?_) (Summable.of_norm ?_)
  · intro h
    have h2 : z n = -1 := by
      apply_fun (fun w : ℂ ↦ w - 1) at h
      simpa using h
    have h3 : ‖z n‖ < 1 := h1 n
    rw [h2, norm_neg, norm_one] at h3
    linarith
  · refine summable_of_nonneg_of_eventually_le (Summable.mul_left 2 hz) (fun n ↦ norm_nonneg _) ?_
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (eventually_lt_of_tendstoZero (tendsto_atTop_zero_of_summable hz)
        (by norm_num : (0 : ℝ) < 1 / 2))
    refine (eventually_ge_atTop N).mono fun n hn ↦
      norm_log_one_add_le_two (le_of_lt (hN n hn))

/-- A factorization that contains a zero gives a product that converges (trivially, Conway's
"converges to `0`"): from that index on all partial products vanish. -/
theorem prodConverges_of_exists_eq_zero {z : ℕ → ℂ} (hz : ∃ n, z n = 0) : ProdConverges z := by
  obtain ⟨n₀, hn₀⟩ := hz
  refine ⟨0, ?_⟩
  have h : (fun _N : ℕ ↦ (0 : ℂ)) =ᶠ[atTop] fun N ↦ ∏ n ∈ Finset.range N, z n := by
    filter_upwards [eventually_ge_atTop (n₀ + 1)] with N hN
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n₀ < N)) hn₀]
  exact tendsto_const_nhds.congr' h

/-- A power of a number of norm `< 1` still has norm `< 1`. -/
theorem norm_pow_lt_one {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) : ‖z‖ ^ n < 1 := by
  have hle := pow_le_pow_of_le_one (norm_nonneg z) hz.le hn
  rw [pow_one] at hle
  exact hle.trans_lt hz

/-- A convergent sequence of complex numbers cannot have norms tending to infinity. -/
theorem not_tendsto_atTop_norm_of_tendsto {f : ℕ → ℂ} {p : ℂ} (hf : Tendsto f atTop (𝓝 p)) :
    ¬ Tendsto (fun n ↦ ‖f n‖) atTop atTop := by
  intro h
  have h1 : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 ‖p‖) := (continuous_norm.tendsto p).comp hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 (Metric.ball_mem_nhds ‖p‖ (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp h (‖p‖ + 1)
  have h2 := hN (max N M) (Nat.le_max_left _ _)
  have h3 := hM (max N M) (Nat.le_max_right _ _)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
  linarith [h2.1, h2.2, h3]

/-- If the factors are non-zero and `‖f n‖ ≥ 2` eventually, the norms of the partial products of
`∏ f n` tend to infinity, so the product cannot converge.  This is the divergence test used in
Conway VII.5 Exercise 8. -/
theorem tendsto_prod_norm_atTop_of_eventually_norm_ge {f : ℕ → ℂ} (hf0 : ∀ n, f n ≠ 0)
    (hf : ∀ᶠ n in atTop, (2 : ℝ) ≤ ‖f n‖) :
    Tendsto (fun N ↦ ‖∏ n ∈ Finset.range N, f n‖) atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hf
  have hc : 0 < ‖∏ n ∈ Finset.range N₀, f n‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun n _ ↦ hf0 n)
  have hle : ∀ k : ℕ, ‖∏ n ∈ Finset.range (N₀ + k), f n‖ ≥
      ‖∏ n ∈ Finset.range N₀, f n‖ * (2 : ℝ) ^ k := by
    intro k
    rw [Finset.prod_range_add, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 : (∏ n ∈ Finset.range k, (2 : ℝ)) ≤ ∏ n ∈ Finset.range k, ‖f (N₀ + n)‖ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ show (0 : ℝ) ≤ 2 from by norm_num)
        (fun n _ ↦ hN₀ _ (Nat.le_add_right N₀ n))
    rwa [Finset.prod_const, Finset.card_range, ← norm_prod] at h2
  have hcv : Tendsto (fun k ↦ ‖∏ n ∈ Finset.range N₀, f n‖ * (2 : ℝ) ^ k) atTop atTop := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hc
    have h2 : (fun k ↦ ‖∏ n ∈ Finset.range N₀, f n‖ * (2 : ℝ) ^ k) =
        fun k ↦ (2 : ℝ) ^ k * ‖∏ n ∈ Finset.range N₀, f n‖ := by
      funext k
      ring
    rw [h2]
    exact h
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp hcv b
  refine ⟨N₀ + k, fun N hN ↦ ?_⟩
  have hsum : N₀ + (N - N₀) = N := Nat.add_sub_cancel' (by omega)
  calc ‖∏ n ∈ Finset.range N, f n‖ = ‖∏ n ∈ Finset.range (N₀ + (N - N₀)), f n‖ := by rw [hsum]
    _ ≥ ‖∏ n ∈ Finset.range N₀, f n‖ * (2 : ℝ) ^ (N - N₀) := hle (N - N₀)
    _ ≥ ‖∏ n ∈ Finset.range N₀, f n‖ * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ N - N₀))
        (norm_nonneg _)
    _ ≥ b := hk k (Nat.le_refl k)

/-! ## Exercise 6: the product ∏ (1 + 𝗂/n) converges absolutely but diverges -/

/-- The factor `1 + t·i` of Conway VII.5 Exercise 6. -/
def ex6Factor (t : ℝ) : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I

theorem ex6Factor_eq (t : ℝ) : ex6Factor t = (1 : ℂ) + (t : ℂ) * Complex.I := rfl

/-- `1 + t·i` has modulus `√(1 + t²)`. -/
theorem norm_ex6Factor (t : ℝ) : ‖ex6Factor t‖ = Real.sqrt (1 + t ^ 2) := by
  rw [ex6Factor_eq, Complex.norm_def, ← Complex.ofReal_one, Complex.normSq_add_mul_I]
  congr 1
  norm_num

/-- `1 ≤ ‖1 + t·i‖`. -/
theorem one_le_norm_ex6Factor (t : ℝ) : (1 : ℝ) ≤ ‖ex6Factor t‖ := by
  rw [norm_ex6Factor]
  have h := Real.sqrt_le_sqrt (by nlinarith : (1 : ℝ) ≤ 1 + t ^ 2)
  rwa [Real.sqrt_one] at h

/-- `√(1 + t) - 1 ≤ t` for `t ≥ 0`. -/
theorem sqrt_one_add_sub_one_le (t : ℝ) (ht : 0 ≤ t) : Real.sqrt (1 + t) - 1 ≤ t := by
  have h : Real.sqrt (1 + t) ≤ 1 + t := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  linarith

/-- `‖1 + t·i‖ - 1 ≤ t²`: the estimate that makes `∏ |1 + i/n|` converge. -/
theorem norm_ex6Factor_sub_one_le (t : ℝ) : ‖ex6Factor t‖ - 1 ≤ t ^ 2 := by
  rw [norm_ex6Factor]
  exact sqrt_one_add_sub_one_le (t ^ 2) (by positivity)

/-- `‖(x : ℂ) - 1‖ = x - 1` for `1 ≤ x`. -/
theorem norm_coe_sub_one (x : ℝ) (hx : (1 : ℝ) ≤ x) : ‖(x : ℂ) - 1‖ = x - 1 := by
  have h1 : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  rw [h1, Complex.norm_def, Complex.normSq_ofReal, Real.sqrt_mul_self_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hx)]

/-- Convergent products are unaffected by changing the factors along an equal sequence. -/
theorem prodConverges_congr {f g : ℕ → ℂ} (h : ∀ n, f n = g n) :
    ProdConverges f → ProdConverges g := by
  rintro ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have heq : (fun N ↦ ∏ n ∈ Finset.range N, f n) = (fun N ↦ ∏ n ∈ Finset.range N, g n) := by
    funext N
    exact Finset.prod_congr rfl (fun n _ ↦ h n)
  rw [← heq]
  exact hp

/-- `∏ ‖f n‖` converges whenever `1 ≤ ‖f n‖ < 2` and `∑ (‖f n‖ - 1)` converges: Conway 5.6
applied to `‖f n‖ = 1 + (‖f n‖ - 1)`, as in the solution of Conway VII.5 Exercise 6 (a). -/
theorem prodConverges_norm_of_summable_sub_one {f : ℕ → ℂ}
    (h1 : ∀ n, (1 : ℝ) ≤ ‖f n‖) (hlt : ∀ n, ‖f n‖ - 1 < 1)
    (hf : Summable fun n ↦ ‖f n‖ - 1) : ProdConverges fun n ↦ (‖f n‖ : ℂ) := by
  have hzn : ∀ n, ‖((‖f n‖ : ℝ) : ℂ) - 1‖ = ‖f n‖ - 1 := fun n ↦ norm_coe_sub_one _ (h1 n)
  refine prodConverges_congr (fun n ↦ by ring)
    (prodConverges_of_summable_norm (z := fun n ↦ ((‖f n‖ : ℝ) : ℂ) - 1) ?_ ?_)
  · exact hf.congr (fun n ↦ (hzn n).symm)
  · intro n
    rw [hzn]
    exact hlt n

/-- `∑ 1/(n+1)²` converges, by comparison with the `p`-series. -/
theorem summable_one_div_succ_sq : Summable fun n : ℕ ↦ (1 / (n + 1 : ℝ)) ^ 2 := by
  convert Summable.comp_injective
    (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)) Nat.succ_injective using 1
  funext n
  simp [Nat.cast_add]

/-- Conway VII.5 Exercise 6 (a): the product `∏ |1 + i/n|` converges, because
`‖1 + i/(n+1)‖ - 1 ≤ 1/(n+1)²`. -/
theorem ex75_ex6_abs : ProdConverges fun n : ℕ ↦ (‖ex6Factor (1 / (n + 1 : ℝ))‖ : ℂ) := by
  refine prodConverges_norm_of_summable_sub_one (fun n ↦ one_le_norm_ex6Factor _)
    (fun n ↦ ?_) ?_
  · rw [norm_ex6Factor]
    have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
      refine (div_le_one (by positivity)).mpr ?_
      norm_cast
      omega
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ)) h2
      (by omega : (1 : ℕ) ≤ 2)
    rw [pow_one] at hpow
    have hlt : Real.sqrt (1 + (1 / (n + 1 : ℝ)) ^ 2) < 2 :=
      (Real.sqrt_lt (by positivity) (by positivity)).mpr (by nlinarith)
    linarith
  · refine summable_of_nonneg_of_eventually_le summable_one_div_succ_sq
      (fun n ↦ sub_nonneg.mpr (one_le_norm_ex6Factor _))
      (Filter.Eventually.of_forall fun n ↦
        (norm_ex6Factor_sub_one_le (1 / (n + 1 : ℝ)) :
          ‖ex6Factor (1 / (n + 1 : ℝ))‖ - 1 ≤ (1 / (n + 1 : ℝ)) ^ 2))

/-- The polar form of `1 + t·i` with argument `arctan t`. -/
theorem ex6Factor_polar (t : ℝ) :
    (‖ex6Factor t‖ : ℂ) * Complex.exp (Real.arctan t * Complex.I) = ex6Factor t := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
    Real.sin_arctan, norm_ex6Factor, ex6Factor_eq]
  have hne : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  push_cast
  field_simp [hne]

/-- `t / 2 ≤ arctan t` for `0 ≤ t ≤ 1`: by the mean value theorem, since the derivative of
`arctan` is `1 / (1 + x²) ≥ 1/2` on `[0, 1]`. -/
theorem half_le_arctan {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ Real.arctan t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · simp
  obtain ⟨c, hc, hc'⟩ :=
    exists_deriv_eq_slope Real.arctan ht
      Real.continuous_arctan.continuousOn
      (fun _ _ ↦ (Real.differentiableAt_arctan _).differentiableWithinAt)
  have hc2 : deriv Real.arctan c = 1 / (1 + c ^ 2) := (Real.hasDerivAt_arctan c).deriv
  have hc1 : c ≤ 1 := (hc.2).le.trans ht1
  have hle : (1 : ℝ) / 2 ≤ 1 / (1 + c ^ 2) := by
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    have hc1' : c ^ 2 ≤ 1 := by
      have h₀ : (0 : ℝ) ≤ c := hc.1.le
      nlinarith
    nlinarith
  have h9 : Real.arctan t / t = deriv Real.arctan c := by
    rw [hc']
    simp only [Real.arctan_zero, sub_zero]
  have h10 : Real.arctan t / t ≥ (1 : ℝ) / 2 := by
    rw [h9, hc2]
    exact hle
  have h11 : Real.arctan t ≥ t / 2 := by
    have h12 : (1 / 2) * t ≤ Real.arctan t / t * t :=
      mul_le_mul_of_nonneg_right h10 (by linarith)
    have h13 : Real.arctan t / t * t = Real.arctan t := by
      field_simp [show (t : ℝ) ≠ 0 by linarith]
    linarith
  linarith

/-- The argument `θ n = arctan(1/(n+1))` of the `n`-th factor of `∏ (1 + i/n)`. -/
def ex6Theta (n : ℕ) : ℝ := Real.arctan (1 / (n + 1 : ℝ))

theorem ex6Theta_def (n : ℕ) : ex6Theta n = Real.arctan (1 / (n + 1 : ℝ)) := rfl

/-- The accumulated argument `Φ N = θ 0 + ⋯ + θ (N-1)` of the partial products of
`∏ (1 + i/n)`. -/
def ex6Phi (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, ex6Theta n

theorem ex6Phi_def (N : ℕ) : ex6Phi N = ∑ n ∈ Finset.range N, ex6Theta n := rfl

theorem ex6Theta_nonneg (n : ℕ) : (0 : ℝ) ≤ ex6Theta n :=
  Real.arctan_nonneg.mpr (by positivity)

/-- `1/(n+1) ≤ 1`. -/
theorem one_div_le_one (n : ℕ) : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
  refine (div_le_one (by positivity)).mpr ?_
  norm_cast
  omega

/-- `Φ` is increasing. -/
theorem ex6Phi_mono : Monotone ex6Phi := by
  intro i j hij
  change ∑ n ∈ Finset.range i, ex6Theta n ≤ ∑ n ∈ Finset.range j, ex6Theta n
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr fun x hx ↦ Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx hij)) ?_
  · exact fun _ _ _ ↦ ex6Theta_nonneg _

/-- `Φ (n+1) = Φ n + θ n`: the accumulated argument grows by one argument at a time. -/
theorem ex6Phi_succ (n : ℕ) : ex6Phi (n + 1) = ex6Phi n + ex6Theta n :=
  Finset.sum_range_succ ex6Theta n

/-- `θ n → 0`: the single steps of the accumulated argument tend to zero, because
`θ n = arctan(1/(n+1)) ≤ 1/(n+1)`. -/
theorem tendsto_ex6Theta_zero : Tendsto ex6Theta atTop (𝓝 0) := by
  have h1 : (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    funext n
    field_simp
  have hT : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    rw [h1]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_atTop.mpr fun b ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact ⟨n, fun m hm ↦ by
      have : (b : ℝ) < (m : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast hm)
      linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Filter.Eventually.of_forall fun n ↦ ex6Theta_nonneg n)
    (Filter.Eventually.of_forall fun n ↦ Real.arctan_le_self
      (show (0 : ℝ) ≤ 1 / (n + 1 : ℝ) by positivity))

/-- `θ n ≥ 1/(2(n+1))`: Conway's comparison with the harmonic series. -/
theorem one_div_two_mul_le_ex6Theta (n : ℕ) : (1 / (n + 1 : ℝ)) / 2 ≤ ex6Theta n := by
  exact half_le_arctan (by positivity) (one_div_le_one n)

/-- `Φ N → ∞`: the accumulated arguments of the partial products of `∏ (1 + i/n)` are
unbounded, by comparison with the harmonic series. -/
theorem tendsto_ex6Phi_atTop : Tendsto ex6Phi atTop atTop := by
  have hle : (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) / 2) ≤ ex6Phi := by
    intro n
    change (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) / 2 ≤ ex6Phi n
    have h1 : (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) / 2 =
        ∑ i ∈ Finset.range n, ((1 : ℝ) / (i + 1) / 2) :=
      Finset.sum_div (Finset.range n) (fun i ↦ (1 : ℝ) / (i + 1)) 2
    rw [h1]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact one_div_two_mul_le_ex6Theta i
  have hT : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hT b
  exact ⟨N, fun n hn ↦ (hN n hn).trans (hle n)⟩

/-- The single steps of `Φ` are eventually smaller than any positive `ε`, because
`Φ (n+1) - Φ n = θ n` and `θ n → 0`. -/
theorem eventually_ex6Phi_step (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ex6Phi (n + 1) - ex6Phi n < ε := by
  have hT : Tendsto (fun n : ℕ ↦ ex6Phi (n + 1) - ex6Phi n) atTop (𝓝 0) := by
    convert tendsto_ex6Theta_zero using 1
    funext n
    rw [ex6Phi_succ]
    ring
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT ε hε
  filter_upwards [eventually_atTop.mpr ⟨N, fun _ hn ↦ hn⟩] with n hn
  have h2 : |(ex6Phi (n + 1) - ex6Phi n) - 0| < ε := hN n hn
  rwa [sub_zero, abs_eq_self.mpr
    (sub_nonneg.mpr (ex6Phi_mono (Nat.le_succ n)))] at h2

/-- The crossing lemma: for an increasing sequence `Φ` tending to infinity whose single steps are
eventually small — the accumulated arguments `ex6Phi` of Conway VII.5 Exercise 6 — every large
enough threshold is crossed from below, with a crossing index strictly after `n₀`. -/
theorem ex6_crossing
    (Φ : ℕ → ℝ) (hmono : Monotone Φ) (hT : Tendsto Φ atTop atTop)
    (hstep : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, Φ (n + 1) - Φ n < ε) (n₀ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S, ∀ T' ≥ S, ∃ n, n₀ < n ∧ T' ≤ Φ n ∧ Φ n < T' + ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hstep ε hε)
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp hT (max (Φ n₀) (Φ N₀ + ε) + 1)
  have hm' : max (Φ n₀) (Φ N₀ + ε) + 1 ≤ Φ m := hm m (Nat.le_refl m)
  use max (Φ m) (max (Φ n₀) (Φ N₀ + ε))
  intro T' hT'
  have h1 : Φ m ≤ T' := (le_max_left _ _).trans hT'
  have h2 : max (Φ n₀) (Φ N₀ + ε) ≤ T' := (le_max_right _ _).trans hT'
  have h3' : max (Φ n₀) (Φ N₀ + ε) + 1 ≤ T' := hm'.trans h1
  have hmax : Φ n₀ ≤ max (Φ n₀) (Φ N₀ + ε) := le_max_left _ _
  have hN₀ε : Φ N₀ + ε < T' := by
    have h4 : Φ N₀ + ε ≤ max (Φ n₀) (Φ N₀ + ε) := le_max_right _ _
    linarith
  obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp hT T'
  have hne : ∃ n, T' ≤ Φ n := ⟨k, hk k (Nat.le_refl k)⟩
  classical
  set n₁ : ℕ := Nat.find hne with hn1def
  have hspec : T' ≤ Φ n₁ := Nat.find_spec hne
  have hmin : ∀ k < n₁, ¬ T' ≤ Φ k := fun k hk ↦ Nat.find_min hne hk
  have hn₀ : n₀ < n₁ := by
    by_contra hc
    have h4 : Φ n₁ ≤ Φ n₀ := hmono (by omega)
    linarith
  have hN₀' : N₀ < n₁ := by
    by_contra hc
    have h4 : Φ n₁ ≤ Φ N₀ := hmono (by omega)
    linarith
  have hprev : Φ (n₁ - 1) < T' := by
    have hlt : n₁ - 1 < n₁ := Nat.sub_lt (by omega) (by omega)
    exact not_le.mp (hmin (n₁ - 1) hlt)
  have hstep' : Φ n₁ - Φ (n₁ - 1) < ε := by
    have h5 : Φ ((n₁ - 1) + 1) - Φ (n₁ - 1) < ε := hN₀ (n₁ - 1) (by omega)
    have h6 : (n₁ - 1) + 1 = n₁ := by omega
    rwa [h6] at h5
  have hlt : Φ n₁ < T' + ε := by linarith
  exact ⟨n₁, hn₀, hspec, hlt⟩

/-- `(exp (x·i)).re = cos x`. -/
theorem ex6_exp_mul_I_re (x : ℝ) : (Complex.exp (x * Complex.I)).re = Real.cos x := by
  rw [Complex.exp_re]
  simp

/-- If `2πk ≤ x ≤ 2πk + π/4` the point `exp (x·i)` points to the right. -/
theorem ex6_cos_right {x : ℝ} (k : ℕ) (h1 : 2 * π * ↑k ≤ x) (h2 : x ≤ 2 * π * ↑k + π / 4) :
    Real.cos x ≥ √2 / 2 := by
  have hpos : (0 : ℝ) < 2 * π := by positivity
  have h4 : (↑k : ℝ) * (2 * π) ≤ x := by linarith
  have h5 : x ≤ (↑k : ℝ) * (2 * π) + π / 4 := by linarith
  have hcos : Real.cos (x - ↑k * (2 * π)) ≥ Real.cos (π / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hcos' : Real.cos (x - ↑k * (2 * π)) = Real.cos x := Real.cos_sub_nat_mul_two_pi x k
  have hpi4 : Real.cos (π / 4) = √2 / 2 := Real.cos_pi_div_four
  linarith

/-- If `2πk + π ≤ y ≤ 2πk + 5π/4` the point `exp (y·i)` points to the left. -/
theorem ex6_cos_left {y : ℝ} (k : ℕ) (h1 : 2 * π * ↑k + π ≤ y) (h2 : y ≤ 2 * π * ↑k + 5 * π / 4) :
    Real.cos y ≤ -(√2 / 2) := by
  set s : ℝ := y - ↑k * (2 * π) - π with hs
  have hs0 : (0 : ℝ) ≤ s := by linarith [Real.pi_pos]
  have hs1 : s ≤ π / 4 := by linarith [Real.pi_pos]
  have hcos : Real.cos s ≥ Real.cos (π / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs0 (by linarith [Real.pi_pos]) hs1
  have hcos' : Real.cos y = -Real.cos s := by
    have h6 : y = s + π + ↑k * (2 * π) := by linarith
    rw [h6, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hpi4 : Real.cos (π / 4) = √2 / 2 := Real.cos_pi_div_four
  linarith

/-- Coercing the terms of a real product to `ℂ` commutes with taking the product. -/
theorem ex6_coe_prod (f : ℕ → ℝ) (s : Finset ℕ) :
    (∏ x ∈ s, (f x : ℂ)) = ((∏ x ∈ s, f x : ℝ) : ℂ) := by norm_cast

/-- The product of the unit factors `exp (θ n · i)` is `exp (Φ N · i)`. -/
theorem prod_exp_ex6Theta (N : ℕ) :
    ∏ k ∈ Finset.range N, Complex.exp (ex6Theta k * Complex.I) =
      Complex.exp (ex6Phi N * Complex.I) :=
  calc ∏ k ∈ Finset.range N, Complex.exp (ex6Theta k * Complex.I)
      = Complex.exp (∑ k ∈ Finset.range N, (ex6Theta k : ℂ) * Complex.I) :=
        (Complex.exp_sum _ _).symm
    _ = Complex.exp ((∑ k ∈ Finset.range N, ex6Theta k : ℝ) * Complex.I) := by
        congr 1
        rw [← Finset.sum_mul]
        norm_cast
    _ = Complex.exp (ex6Phi N * Complex.I) := by rw [ex6Phi_def]

/-- The partial products of `∏ (1 + i/n)` in polar form:
`(∏ n < N, (1 + i/(n+1))) = (∏ n < N, ‖1 + i/(n+1)‖) · exp (Φ N · i)`. -/
theorem ex6P_polar (N : ℕ) :
    (∏ n ∈ Finset.range N, ex6Factor (1 / (n + 1 : ℝ))) =
      ((∏ n ∈ Finset.range N, ‖ex6Factor (1 / (n + 1 : ℝ))‖ : ℝ) : ℂ) *
        Complex.exp (ex6Phi N * Complex.I) := by
  have hpolar : ∀ k ∈ Finset.range N,
      ex6Factor (1 / (k + 1 : ℝ)) =
        ((‖ex6Factor (1 / (k + 1 : ℝ))‖ : ℝ) : ℂ) * Complex.exp (ex6Theta k * Complex.I) := by
    intro k _
    rw [ex6Theta_def, ex6Factor_polar]
  calc (∏ k ∈ Finset.range N, ex6Factor (1 / (k + 1 : ℝ)))
      = ∏ k ∈ Finset.range N,
          ((‖ex6Factor (1 / (k + 1 : ℝ))‖ : ℂ) * Complex.exp (ex6Theta k * Complex.I)) :=
        Finset.prod_congr rfl hpolar
    _ = (∏ k ∈ Finset.range N, (‖ex6Factor (1 / (k + 1 : ℝ))‖ : ℂ)) *
        ∏ k ∈ Finset.range N, Complex.exp (ex6Theta k * Complex.I) :=
        Finset.prod_mul_distrib
    _ = ((∏ k ∈ Finset.range N, ‖ex6Factor (1 / (k + 1 : ℝ))‖ : ℝ) : ℂ) *
        ∏ k ∈ Finset.range N, Complex.exp (ex6Theta k * Complex.I) := by
        rw [← ex6_coe_prod]
    _ = ((∏ k ∈ Finset.range N, ‖ex6Factor (1 / (k + 1 : ℝ))‖ : ℝ) : ℂ) *
        Complex.exp (ex6Phi N * Complex.I) := by rw [prod_exp_ex6Theta]

/-- `(exp (x·i)).im = sin x`. -/
theorem ex6_exp_mul_I_im (x : ℝ) : (Complex.exp (x * Complex.I)).im = Real.sin x := by
  rw [Complex.exp_im]
  simp

/-- `((r : ℂ) * exp (x·i)).re = r · cos x`: the real part of a real multiple of a point of the
unit circle. -/
theorem ex6_re_coe_mul_exp (r x : ℝ) :
    ((r : ℂ) * Complex.exp (x * Complex.I)).re = r * Real.cos x := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ex6_exp_mul_I_re, ex6_exp_mul_I_im]
  ring

/-- A complex number whose real part is at least `√2/2` has norm at least `√2/2`. -/
theorem ex6_norm_sub_ge_re (z w : ℂ) (h : √2 / 2 ≤ (z - w).re) : √2 / 2 ≤ ‖z - w‖ :=
  le_trans h (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

/-- Multiplying a non-negative number by something at least `1` keeps any non-negative lower
bound. -/
theorem ex6_lower (r c : ℝ) (hr : (1 : ℝ) ≤ r) (hc : √2 / 2 ≤ c) : √2 / 2 ≤ r * c := by
  have hsqrt : (0 : ℝ) ≤ √2 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ r := zero_le_one.trans hr
  calc √2 / 2 = 1 * (√2 / 2) := (one_mul _).symm
    _ ≤ 1 * c := mul_le_mul (le_refl 1) hc hsqrt zero_le_one
    _ ≤ r * c := mul_le_mul hr (le_refl c) (hsqrt.trans hc) h0

/-- The moduli of the partial products of `∏ (1 + i/n)` are at least `1`. -/
theorem one_le_prod_norm_ex6Factor (N : ℕ) :
    (1 : ℝ) ≤ ∏ k ∈ Finset.range N, ‖ex6Factor (1 / (k + 1 : ℝ))‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ]
      nlinarith [one_le_norm_ex6Factor (1 / (↑N + 1 : ℝ))]

/-- Conway VII.5 Exercise 6 (b), the distance estimate: two partial products whose arguments
point into opposite half-planes, and whose moduli are at least `1`, are at least `√2/2` apart. -/
theorem ex6P_dist (n m : ℕ) (r s : ℝ) (hr : (1 : ℝ) ≤ r) (hs : (1 : ℝ) ≤ s)
    (hn : √2 / 2 ≤ Real.cos (ex6Phi n)) (hm : Real.cos (ex6Phi m) ≤ -(√2 / 2)) :
    ‖((r : ℂ) * Complex.exp (ex6Phi n * Complex.I)) -
        ((s : ℂ) * Complex.exp (ex6Phi m * Complex.I))‖ ≥
      √2 / 2 := by
  refine ex6_norm_sub_ge_re _ _ ?_
  have h1 : (((r : ℂ) * Complex.exp (ex6Phi n * Complex.I)) -
      ((s : ℂ) * Complex.exp (ex6Phi m * Complex.I))).re =
      r * Real.cos (ex6Phi n) - s * Real.cos (ex6Phi m) := by
    rw [Complex.sub_re, ex6_re_coe_mul_exp, ex6_re_coe_mul_exp]
  have h2 : √2 / 2 ≤ r * Real.cos (ex6Phi n) := ex6_lower r _ hr hn
  have h3 : √2 / 2 ≤ -Real.cos (ex6Phi m) := by linarith
  have h4 : √2 / 2 ≤ -(s * Real.cos (ex6Phi m)) := by
    have h4' : √2 / 2 ≤ s * -Real.cos (ex6Phi m) := ex6_lower s _ hs h3
    linarith
  have hsqrt : (0 : ℝ) ≤ √2 / 2 := by positivity
  rw [h1]
  linarith

/-- There are partial products of `∏ (1 + i/n)`, arbitrarily far out, whose arguments point into
opposite half-planes: the oscillation of Conway VII.5 Exercise 6 (b). -/
theorem ex6_oscillation :
    ∀ N₀ : ℕ, ∃ n m : ℕ, N₀ < n ∧ N₀ < m ∧
      ‖(∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ))) -
          ∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ))‖ ≥
        √2 / 2 := by
  intro N₀
  obtain ⟨S, hS⟩ :=
    ex6_crossing ex6Phi ex6Phi_mono tendsto_ex6Phi_atTop eventually_ex6Phi_step
      N₀ (π / 4) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 * π * (k : ℝ)) ≥ S := by
    have hpos : (0 : ℝ) < 2 * π := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt (S / (2 * π))
    have h1 : S / (2 * π) < (k : ℝ) := by exact_mod_cast hk
    have h2 : S < (k : ℝ) * (2 * π) := (div_lt_iff₀ hpos).mp h1
    refine ⟨k, ?_⟩
    have h3 : (k : ℝ) * (2 * π) = 2 * π * (k : ℝ) := by ring
    linarith
  obtain ⟨n, hn, hn1, hn2⟩ := hS (2 * π * (k : ℝ)) hk
  obtain ⟨m, hm, hm1, hm2⟩ := hS (2 * π * (k : ℝ) + π) (by linarith)
  have hre : √2 / 2 ≤ Real.cos (ex6Phi n) := ex6_cos_right k hn1 hn2.le
  have hle : Real.cos (ex6Phi m) ≤ -(√2 / 2) := ex6_cos_left k hm1 (by linarith)
  refine ⟨n, m, hn, hm, ?_⟩
  rw [ex6P_polar, ex6P_polar]
  exact ex6P_dist n m _ _ (one_le_prod_norm_ex6Factor n) (one_le_prod_norm_ex6Factor m) hre hle

/-- Conway VII.5 Exercise 6 (b): `∏ (1 + i/n)` does not converge: its partial products
oscillate, their arguments `Φ N = ∑ n < N arctan(1/(n+1))` tending to infinity with steps
tending to zero, while their moduli stay bounded below by `1`. -/
theorem not_prodConverges_ex75_ex6 :
    ¬ ProdConverges fun n : ℕ ↦ ex6Factor (1 / (n + 1 : ℝ)) := by
  intro hconv
  obtain ⟨p, hp⟩ := hconv
  have h1 : Tendsto (fun N : ℕ ↦
      ‖(∏ n ∈ Finset.range N, ex6Factor (1 / (n + 1 : ℝ))) - p‖) atTop (𝓝 0) := by
    convert (hp.sub_const p).norm using 1
    · simp
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp h1 (√2 / 4) (by positivity)
  obtain ⟨n, m, hn0, hm0, hnd⟩ := ex6_oscillation N₀
  have h2 : ‖∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ)) - p‖ < √2 / 4 := by
    simpa using hN₀ n (by omega)
  have h3 : ‖∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ)) - p‖ < √2 / 4 := by
    simpa using hN₀ m (by omega)
  have h4 : ‖(∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ))) -
      ∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ))‖ < √2 / 2 := by
    have h5 : ‖(∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ))) -
        ∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ))‖ ≤
        ‖∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ)) - p‖ +
          ‖∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ)) - p‖ := by
      have h6 : (∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ))) -
          ∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ)) =
          (∏ k ∈ Finset.range n, ex6Factor (1 / (k + 1 : ℝ)) - p) -
            (∏ k ∈ Finset.range m, ex6Factor (1 / (k + 1 : ℝ)) - p) := by abel
      rw [h6]
      exact norm_sub_le _ _
    linarith
  linarith

/-! ## Exercise 7: the telescoping product ∏ (1 − 1/n²) -/

/-- The factorisation of a difference of reciprocals of squares, in the form used to make the
product of `Conway.ex75_ex7` telescope: `1 - 1/x² = (x - 1)(x + 1)/x²`. -/
theorem one_sub_one_div_sq (x : ℂ) (hx : x ≠ 0) : 1 - 1 / x ^ 2 = (x - 1) * (x + 1) / x ^ 2 := by
  rw [sub_div' (pow_ne_zero 2 hx), one_mul, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]

/-- The partial products of Conway VII.5.7 telescope: `∏ k < N, (1 - 1/(k+2)²) = (N+2)/(2(N+1))`,
which is the reindexed form `∏_{n=2}^{N+1} (1 - 1/n²) = (N+2)/(2(N+1))` of the handwritten
solution.  Consecutive factors cancel because of `Conway.one_sub_one_div_sq`. -/
theorem prod_ex75_ex7 (N : ℕ) :
    ∏ n ∈ Finset.range N, ((1 : ℂ) - 1 / ((n : ℂ) + 2) ^ 2) =
      ((N : ℂ) + 2) / (2 * ((N : ℂ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      have h2 : ((N : ℂ) + 2) ≠ 0 := by norm_cast
      have hstep : ((N : ℂ) + 2) / (2 * ((N : ℂ) + 1)) * (1 - 1 / ((N : ℂ) + 2) ^ 2) =
          ((N + 1 : ℂ) + 2) / (2 * ((N + 1 : ℂ) + 1)) := by
        rw [one_sub_one_div_sq ((N : ℂ) + 2) h2, div_mul_div_comm]
        refine (div_eq_div_iff ?_ ?_).mpr ?_
        · norm_cast
          simp
        · norm_cast
        · ring
      rw [Finset.prod_range_succ, ih, hstep]
      norm_cast

/-- The partial products of Conway VII.5.7 tend to `1/2`: the limit of a quotient of two linear
polynomials in `N` is the quotient of their leading coefficients. -/
theorem tendsto_ex75_ex7 :
    Tendsto (fun N : ℕ ↦ ((N : ℂ) + 2) / (2 * ((N : ℂ) + 1))) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℂ) 2 1 (by norm_num : (2 : ℂ) ≠ 0)
  convert h using 1
  funext N
  congr 1
  · ring
  · ring

/-- **Conway VII.5.7.** The product `∏ (1 - 1/n²)` converges, and its value is `1/2`.

*Proof (the handwritten solution).* The partial products telescope
(`Conway.prod_ex75_ex7`) and their limit is `1/2` (`Conway.tendsto_ex75_ex7`). -/
theorem ex75_ex7 : ProdConverges fun n : ℕ ↦ (1 : ℂ) - 1 / ((n : ℂ) + 2) ^ 2 :=
  ⟨1 / 2, tendsto_ex75_ex7.congr fun _N ↦ (prod_ex75_ex7 _).symm⟩

/-! ## Exercise 8: the two products with the unit circle as natural boundary -/

/-- Conway VII.5 Exercise 8: the product `∏ (1 - zⁿ)` converges for `‖z‖ < 1`, because
`∑ ‖zⁿ‖` converges there (Conway 5.6, via `Conway.prodConverges_of_summable_norm`). -/
theorem ex75_ex8_one (z : ℂ) (hz : ‖z‖ < 1) : ProdConverges fun n : ℕ ↦ (1 : ℂ) - z ^ (n + 1) := by
  have hgeo : Summable fun n : ℕ ↦ ‖z‖ ^ n := summable_geometric_of_lt_one (norm_nonneg z) hz
  have hz' : Summable fun n : ℕ ↦ ‖(-z ^ (n + 1) : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _)
      (fun n ↦ by
        rw [norm_neg, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega : (n : ℕ) ≤ n + 1))
      hgeo
  refine prodConverges_of_summable_norm hz' (fun n ↦ ?_)
  rw [norm_neg, norm_pow]
  exact norm_pow_lt_one hz (by omega : (0 : ℕ) < n + 1)

/-- The telescoping identity behind Conway VII.5 Exercise 8, `(1 - z) ∏ n < N, (1 + z ^ 2 ^ n) =
1 - z ^ 2 ^ N`: a chain of difference-of-squares factorizations. -/
theorem one_sub_mul_prod_one_add_pow_two (z : ℂ) (N : ℕ) :
    (1 - z) * ∏ n ∈ Finset.range N, (1 + z ^ 2 ^ n) = 1 - z ^ 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih]
      have h1 : (1 - z ^ 2 ^ N) * (1 + z ^ 2 ^ N) = 1 - (z ^ 2 ^ N) ^ 2 := by ring
      rw [h1, Nat.pow_succ, pow_mul]

/-- Conway VII.5 Exercise 8: the product `∏ (1 + z ^ 2 ^ n)` converges for `‖z‖ < 1` (the exponents
`2 ^ n` dominate `n`, so `∑ ‖z ^ 2 ^ n‖` converges by comparison with the geometric series). -/
theorem ex75_ex8_two (z : ℂ) (hz : ‖z‖ < 1) : ProdConverges fun n : ℕ ↦ (1 : ℂ) + z ^ 2 ^ n := by
  have hgeo : Summable fun n : ℕ ↦ ‖z‖ ^ n := summable_geometric_of_lt_one (norm_nonneg z) hz
  have hz' : Summable fun n : ℕ ↦ ‖(z ^ 2 ^ n : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _)
      (fun n ↦ by
        rw [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg z) hz.le Nat.lt_two_pow_self.le) hgeo
  refine prodConverges_of_summable_norm hz' (fun n ↦ ?_)
  rw [norm_pow]
  exact norm_pow_lt_one hz Nat.one_le_two_pow

/-- Conway VII.5 Exercise 8: at a root of unity `∏ (1 - zⁿ)` converges trivially to `0`, one factor
vanishing. -/
theorem ex75_ex8_one_trivial (z : ℂ) (hz : ∃ n : ℕ, z ^ (n + 1) = 1) :
    ProdConverges fun n : ℕ ↦ (1 : ℂ) - z ^ (n + 1) :=
  prodConverges_of_exists_eq_zero (by
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, by rw [hn, sub_self]⟩)

/-- Conway VII.5 Exercise 8: if some `z ^ 2 ^ n` equals `-1`, then `∏ (1 + z ^ 2 ^ n)` converges
trivially to `0`, one factor vanishing. -/
theorem ex75_ex8_two_trivial (z : ℂ) (hz : ∃ n : ℕ, z ^ 2 ^ n = -1) :
    ProdConverges fun n : ℕ ↦ (1 : ℂ) + z ^ 2 ^ n :=
  prodConverges_of_exists_eq_zero (by
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, by rw [hn]; ring⟩)

/-- Conway VII.5 Exercise 8: `∏ (1 - zⁿ)` diverges for `‖z‖ > 1`, the norms of the partial products
tending to infinity. -/
theorem ex75_ex8_div_one (z : ℂ) (hz : 1 < ‖z‖) :
    ¬ ProdConverges fun n : ℕ ↦ (1 : ℂ) - z ^ (n + 1) := by
  intro hprod
  obtain ⟨p, hp⟩ := hprod
  have hf0 : ∀ n : ℕ, (1 : ℂ) - z ^ (n + 1) ≠ 0 := by
    intro n h
    rw [sub_eq_zero] at h
    have h1 : (1 : ℝ) < ‖z‖ ^ (n + 1) :=
      calc (1 : ℝ) < ‖z‖ := hz
        _ = ‖z‖ ^ (1 : ℕ) := by rw [pow_one]
        _ ≤ ‖z‖ ^ (n + 1) := pow_le_pow_right₀ hz.le (by omega : (1 : ℕ) ≤ n + 1)
    have h2 : ‖(1 : ℂ)‖ = ‖z ^ (n + 1)‖ := by rw [h]
    rw [norm_one, norm_pow] at h2
    linarith
  obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hz) 3
  have hge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ ‖(1 : ℂ) - z ^ (n + 1)‖ := by
    refine (eventually_ge_atTop (i + 1)).mono fun n hn ↦ ?_
    have h1 : (3 : ℝ) ≤ ‖z‖ ^ (n + 1) := hi (n + 1) (by omega)
    have h2 : ‖z‖ ^ (n + 1) - 1 ≤ ‖(1 : ℂ) - z ^ (n + 1)‖ := by
      have := norm_sub_norm_le (z ^ (n + 1)) (1 : ℂ)
      rwa [norm_one, norm_sub_rev, norm_pow] at this
    linarith
  exact not_tendsto_atTop_norm_of_tendsto hp
    (tendsto_prod_norm_atTop_of_eventually_norm_ge hf0 hge)

/-- For `‖z‖ > 1` the norms `‖1 - z ^ 2 ^ N‖` tend to infinity. -/
theorem tendsto_one_sub_pow_two_pow_norm_atTop {z : ℂ} (hz : 1 < ‖z‖) :
    Tendsto (fun N : ℕ ↦ ‖(1 : ℂ) - z ^ 2 ^ N‖) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hz) (b + 1)
  obtain ⟨N₀, hN₀⟩ :=
    tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) (i : ℝ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 : (b + 1 : ℝ) ≤ ‖z‖ ^ (2 ^ N : ℕ) := hi (2 ^ N) (by exact_mod_cast hN₀ N hN)
  have h2 : ‖z‖ ^ (2 ^ N : ℕ) - 1 ≤ ‖(1 : ℂ) - z ^ 2 ^ N‖ := by
    have := norm_sub_norm_le (z ^ 2 ^ N) (1 : ℂ)
    rwa [norm_one, norm_sub_rev, norm_pow] at this
  linarith [h1, h2]

/-- Conway VII.5 Exercise 8: `∏ (1 + z ^ 2 ^ n)` diverges for `‖z‖ > 1`, by the telescoping identity
`Conway.one_sub_mul_prod_one_add_pow_two`: its partial products have norms
`‖1 - z ^ 2 ^ N‖ / ‖1 - z‖`, which tend to infinity. -/
theorem ex75_ex8_div_two (z : ℂ) (hz : 1 < ‖z‖) :
    ¬ ProdConverges fun n : ℕ ↦ (1 : ℂ) + z ^ 2 ^ n := by
  intro hprod
  obtain ⟨p, hp⟩ := hprod
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h
    have h2 : (1 : ℂ) = z := sub_eq_zero.mp h
    rw [← h2, norm_one] at hz
    linarith
  have hnorm : Tendsto (fun N : ℕ ↦ ‖∏ n ∈ Finset.range N, ((1 : ℂ) + z ^ 2 ^ n)‖) atTop atTop := by
    have h2 : (fun N : ℕ ↦ ‖(1 : ℂ) - z ^ 2 ^ N‖ / ‖(1 : ℂ) - z‖) =
        (fun N : ℕ ↦ ‖∏ n ∈ Finset.range N, ((1 : ℂ) + z ^ 2 ^ n)‖) := by
      funext N
      have h3 := one_sub_mul_prod_one_add_pow_two z N
      rw [← h3, norm_mul]
      exact (div_eq_iff (norm_ne_zero_iff.mpr hz1)).2 (mul_comm _ _)
    rw [← h2]
    exact Tendsto.atTop_div_const (norm_pos_iff.mpr hz1)
      (tendsto_one_sub_pow_two_pow_norm_atTop hz)
  exact not_tendsto_atTop_norm_of_tendsto hp hnorm

end Conway

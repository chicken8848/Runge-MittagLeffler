/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Data.Nat.Pairing
public import Conway.Ex75

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercise 4: Blaschke products

This file formalizes Conway's Exercise 4 of Chapter VII Section 5 (Blaschke products), following
the handwritten solution set (`CA7.pdf`) whose LaTeX version is `pdf/sol75.tex`.  Along the way
Conway's Theorem 5.9 (the Weierstrass M-test for infinite products of holomorphic functions) is
formalized as `Conway.differentiableOn_prodFunLimit`; it is used again in Exercise 10.

* `Conway.prodFun`, `Conway.prodFunLimit`, `Conway.tendstoUniformlyOn_prodFun_of_summable`: the
  partial products `∏ n < N, (1 + w n z)` of Conway VII.5.9 and their limit, which converges
  uniformly on every closed disc on which the factors are dominated by a summable sequence;
* `Conway.differentiableOn_prodFunLimit`: the limit of such a product is holomorphic (5.9);
* `Conway.blaschkeFactor`: the conformal automorphism of the disc which interchanges `a` and `0`,
  with `Conway.norm_blaschkeFactor_le_one` (the Schwarz-Pick estimate) and the key estimate
  `Conway.norm_sub_one_blaschkeFactor_le` of Exercise 4 (a) and (b);
* `Conway.blaschkeProduct`, `Conway.ex75_ex4_b`: `B = ∏ (|aₙ|/aₙ) · (aₙ - z)/(1 - āₙz)` converges
  in `ℋ(ball 0 1)`, `|B| ≤ 1`, and the zeros of `B` are exactly the points of the sequence `a`
  (Conway VII.5.4 (b));
* `Conway.ex4cSeq`, `Conway.ex75_ex4_c`: a sequence `a` in the disc with `∑ (1 - |aₙ|) < ∞` such
  that every point of the unit circle is a limit point of `a` (Conway VII.5.4 (c)).

Mathlib's `HasProd`/`tprod` follow the "net over finsets" convention and are not adapted to the
locally uniform limits of holomorphic functions used in Conway VII.5.9, so the partial products
`Conway.prodFun` and their limit `Conway.prodFunLimit` are stated from scratch: `prodFunLimit w`
is the limit of `prodFun w N` as `N → ∞`, obtained (as in the proof of Conway's Theorem 5.9) by
the telescoping identity `prodFun_eq`.
-/

open Set Filter TopologicalSpace Metric
open scoped Topology BigOperators

@[expose] public section

namespace Conway

noncomputable section

/-- The partial products `∏ n < N, (1 + w n z)` of the infinite product of functions `∏ (1 + w n)`
(Conway VII.5.9). -/
def prodFun (w : ℕ → ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ := ∏ n ∈ Finset.range N, (1 + w n z)

/-- The candidate limit `1 + Σ' k, (∏ n < k, (1 + w n z)) * w k z` of the product `∏ (1 + w n z)`
(Conway VII.5.9): equal to the limit of the partial products `Conway.prodFun` whenever the latter
converges, by the telescoping identity `Conway.prodFun_eq`. -/
def prodFunLimit (w : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  1 + ∑' k, prodFun w k z * w k z

/-- `‖∏ n < k, (1 + w n)‖ ≤ exp (∑ n < k, ‖w n‖)`. -/
theorem norm_prod_one_add_le (w : ℕ → ℂ) (k : ℕ) :
    ‖∏ n ∈ Finset.range k, (1 + w n)‖ ≤ Real.exp (∑ n ∈ Finset.range k, ‖w n‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hsec : ‖(1 : ℂ) + w k‖ ≤ 1 + ‖w k‖ := by
      have := norm_add_le (1 : ℂ) (w k)
      rwa [norm_one] at this
    have hmid : ‖∏ n ∈ Finset.range k, (1 + w n)‖ * ‖(1 : ℂ) + w k‖ ≤
        Real.exp (∑ n ∈ Finset.range k, ‖w n‖) * Real.exp ‖w k‖ :=
      mul_le_mul ih (hsec.trans (by rw [add_comm]; exact Real.add_one_le_exp _))
        (norm_nonneg _) (Real.exp_nonneg _)
    refine le_trans (norm_mul_le _ _) (le_trans hmid ?_)
    exact ((Real.exp_add _ _).symm).le

/-- Telescoping: `∏ n < k, (1 + w n) = 1 + Σ m < k, (∏ n < m, (1 + w n)) * w m`. -/
theorem prod_one_add_eq_one_add_sum (w : ℕ → ℂ) (k : ℕ) :
    ∏ n ∈ Finset.range k, (1 + w n) =
      1 + ∑ m ∈ Finset.range k, (∏ n ∈ Finset.range m, (1 + w n)) * w m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih]
    ring

/-- `exp σ - 1 ≤ σ · exp σ`. -/
theorem exp_sub_one_le (σ : ℝ) : Real.exp σ - 1 ≤ σ * Real.exp σ := by
  have h := Real.add_one_le_exp (-σ)
  have h2 : Real.exp (-σ) = (Real.exp σ)⁻¹ := Real.exp_neg σ
  rw [h2] at h
  have h3 : 1 - (Real.exp σ)⁻¹ ≤ σ := by linarith
  have h4 : (1 - (Real.exp σ)⁻¹) * Real.exp σ ≤ σ * Real.exp σ :=
    mul_le_mul_of_nonneg_right h3 (Real.exp_pos σ).le
  have h5 : (1 - (Real.exp σ)⁻¹) * Real.exp σ = Real.exp σ - 1 := by field_simp
  rw [h5] at h4
  exact h4

/-- `‖∏ n < M, (1 + w n)‖ - 1 ≤ σ · exp σ` where `σ = ∑ n < M, ‖w n‖`: a convergent product of
factors close to `1` is bounded away from `0`. -/
theorem prod_one_add_sub_one_le (w : ℕ → ℂ) (M : ℕ) :
    ‖∏ n ∈ Finset.range M, (1 + w n)‖ - 1 ≤
      (∑ n ∈ Finset.range M, ‖w n‖) * Real.exp (∑ n ∈ Finset.range M, ‖w n‖) := by
  refine le_trans ?_ (exp_sub_one_le _)
  have := norm_prod_one_add_le w M
  linarith

/-- A finite sum of a non-negative summable series is dominated by the infinite sum. -/
theorem sum_range_le_tsum {v : ℕ → ℝ} (hv : Summable v) (h0 : ∀ n, 0 ≤ v n) (k : ℕ) :
    ∑ n ∈ Finset.range k, v n ≤ ∑' n, v n := by
  have h := hv.sum_add_tsum_nat_add k
  have h2 : (0 : ℝ) ≤ ∑' i, v (i + k) :=
    tsum_nonneg (L := SummationFilter.unconditional ℕ) fun n ↦ h0 (n + k)
  linarith

theorem norm_prodFun_le (w : ℕ → ℂ → ℂ) (N z) :
    ‖prodFun w N z‖ ≤ Real.exp (∑ n ∈ Finset.range N, ‖w n z‖) := norm_prod_one_add_le _ _

theorem prodFun_eq (w : ℕ → ℂ → ℂ) (N z) :
    prodFun w N z = 1 + ∑ m ∈ Finset.range N, prodFun w m z * w m z :=
  prod_one_add_eq_one_add_sum (fun k ↦ w k z) N

/-- **The Weierstrass M-test for infinite products** (Conway VII.5.9), on an arbitrary set: if the
factors `w n` are bounded on `K` by a summable sequence `v`, then the partial products
`Conway.prodFun w` converge uniformly to `Conway.prodFunLimit w` on `K`. -/
theorem tendstoUniformlyOn_prodFun_of_summable_on {w : ℕ → ℂ → ℂ} {K : Set ℂ} {v : ℕ → ℝ}
    (hv : Summable v) (hwb : ∀ n z, z ∈ K → ‖w n z‖ ≤ v n) :
    TendstoUniformlyOn (prodFun w) (prodFunLimit w) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact tendstoUniformlyOn_empty
  · have hv0 : ∀ n, 0 ≤ v n := fun n ↦ (norm_nonneg (w n z₀)).trans (hwb n z₀ hz₀)
    have hu : Summable fun k ↦ Real.exp (∑ n ∈ Finset.range k, v n) * v k :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.exp_nonneg _) (hv0 k))
        (fun k ↦ mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (sum_range_le_tsum hv hv0 k)) (hv0 k))
        (Summable.const_smul (Real.exp (∑' n, v n)) hv :
          Summable fun k ↦ Real.exp (∑' n, v n) * v k)
    have hgf : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, prodFun w k z * w k z)
        (fun z ↦ ∑' k, prodFun w k z * w k z) atTop K :=
      tendstoUniformlyOn_tsum_nat hu fun k z hz ↦ by
        have hk : ∀ n, ‖w n z‖ ≤ v n := fun n ↦ hwb n z hz
        have hA : ‖prodFun w k z * w k z‖ ≤ ‖prodFun w k z‖ * ‖w k z‖ := norm_mul_le _ _
        have hB : ‖prodFun w k z‖ * ‖w k z‖ ≤ Real.exp (∑ n ∈ Finset.range k, ‖w n z‖) * v k :=
          mul_le_mul (norm_prodFun_le w k z) (hk k) (norm_nonneg _) (Real.exp_nonneg _)
        have hC : Real.exp (∑ n ∈ Finset.range k, ‖w n z‖) * v k ≤
            Real.exp (∑ n ∈ Finset.range k, v n) * v k :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (Finset.sum_le_sum fun n _ ↦ hk n)) (hv0 k)
        exact le_trans hA (le_trans hB hC)
    have h1 : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, prodFun w k z * w k z + 1)
        (fun z ↦ ∑' k, prodFun w k z * w k z + 1) atTop K :=
      hgf.add (tendsto_const_nhds.tendstoUniformlyOn_const K)
    have h2 : (fun N z ↦ ∑ k ∈ Finset.range N, prodFun w k z * w k z + 1) = prodFun w := by
      ext N z
      rw [prodFun_eq, add_comm]
    have h3 : (fun z ↦ ∑' k, prodFun w k z * w k z + 1) = prodFunLimit w := by
      ext z
      rw [prodFunLimit, add_comm]
    rw [← h2, ← h3]
    exact h1

/-- **The Weierstrass M-test for infinite products** (Conway VII.5.9): if the factors `w n` are
bounded on the closed disc of radius `r` by a summable sequence `v`, then the partial products
`Conway.prodFun w` converge uniformly to `Conway.prodFunLimit w` on that disc. -/
theorem tendstoUniformlyOn_prodFun_of_summable {w : ℕ → ℂ → ℂ} (r : ℝ) {v : ℕ → ℝ}
    (hv : Summable v) (hwb : ∀ n z, ‖z‖ ≤ r → ‖w n z‖ ≤ v n) :
    TendstoUniformlyOn (prodFun w) (prodFunLimit w) atTop (closedBall 0 r) :=
  tendstoUniformlyOn_prodFun_of_summable_on hv fun n z hz ↦ hwb n z (by simpa using hz)

/-- The pointwise version of `Conway.tendstoUniformlyOn_prodFun_of_summable`: at a point `z` where
the factors are summable, the partial products converge to `Conway.prodFunLimit`. -/
theorem tendsto_prodFun_of_summable {w : ℕ → ℂ → ℂ} {z : ℂ}
    (h : Summable fun n ↦ ‖w n z‖) :
    Tendsto (fun N ↦ prodFun w N z) atTop (𝓝 (prodFunLimit w z)) := by
  have h2 : prodFunLimit (fun n _ ↦ w n z) 0 = prodFunLimit w z := by
    unfold prodFunLimit
    congr 1
  have h3 : (fun N ↦ prodFun (fun n _ ↦ w n z) N 0) = fun N ↦ prodFun w N z :=
    funext fun N ↦ rfl
  have h4 := (tendstoUniformlyOn_prodFun_of_summable 0 h (fun n _ _ ↦ le_refl _)).tendsto_at
    (x := (0 : ℂ)) (by simp)
  rw [h2] at h4
  rwa [h3] at h4

/-- **The tail estimate** for `Conway.prodFunLimit`, the quantitative form of Conway VII.5.9: if
the factors at `z` are bounded by a summable sequence `v`, then the difference between the infinite
product `∏ (1 + w n)` and its `m`-th partial product is bounded by the `m`-th tail of the sequence
`exp (Σ' v) * v`.  It follows from the telescoping identity `Conway.prodFun_eq`. -/
theorem norm_prodFunLimit_sub_prodFun_le {w : ℕ → ℂ → ℂ} {v : ℕ → ℝ} {z : ℂ}
    (hv : Summable v) (hwb : ∀ n, ‖w n z‖ ≤ v n) (m : ℕ) :
    ‖prodFunLimit w z - prodFun w m z‖ ≤ Real.exp (∑' n, v n) * ∑' i, v (m + i) := by
  have hvz : Summable fun n ↦ ‖w n z‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hwb hv
  have hexps : ∀ k, Real.exp (∑ n ∈ Finset.range k, ‖w n z‖) ≤ Real.exp (∑' n, v n) := fun k ↦
    Real.exp_le_exp.mpr (le_trans (sum_range_le_tsum hvz (fun n ↦ norm_nonneg _) k)
      (Summable.tsum_le_tsum hwb hvz hv))
  have hbound : ∀ k, ‖prodFun w k z * w k z‖ ≤ Real.exp (∑' n, v n) * v k := fun k ↦
    le_trans (norm_mul_le _ _)
      (mul_le_mul (le_trans (norm_prodFun_le w k z) (hexps k)) (hwb k) (norm_nonneg _)
        (Real.exp_nonneg _))
  have hsa : Summable fun k ↦ prodFun w k z * w k z :=
    Summable.of_norm_bounded (Summable.const_smul (Real.exp (∑' n, v n)) hv) hbound
  have h1 : prodFunLimit w z - prodFun w m z = ∑' i, prodFun w (m + i) z * w (m + i) z := by
    unfold prodFunLimit
    rw [prodFun_eq w m z, ← hsa.sum_add_tsum_nat_add m]
    have hc : (fun i ↦ prodFun w (m + i) z * w (m + i) z) =
        fun i ↦ prodFun w (i + m) z * w (i + m) z :=
      funext fun i ↦ congrArg (fun t ↦ prodFun w t z * w t z) (Nat.add_comm m i)
    simp [hc]
  have hsh : Summable fun i ↦ v (m + i) :=
    Summable.comp_injective hv (by intro a b h; exact Nat.add_left_cancel h)
  have hb2 : Summable fun i ↦ Real.exp (∑' n, v n) * v (m + i) :=
    Summable.const_smul (Real.exp (∑' n, v n)) hsh
  have hn : Summable fun i ↦ ‖prodFun w (m + i) z * w (m + i) z‖ :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ hbound (m + i)) hb2
  calc ‖prodFunLimit w z - prodFun w m z‖
      = ‖∑' i, prodFun w (m + i) z * w (m + i) z‖ := by rw [h1]
    _ ≤ ∑' i, ‖prodFun w (m + i) z * w (m + i) z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i, Real.exp (∑' n, v n) * v (m + i) :=
      Summable.tsum_le_tsum (fun i ↦ hbound (m + i)) hn hb2
    _ = Real.exp (∑' n, v n) * ∑' i, v (m + i) := Summable.tsum_mul_left _ hsh

/-- The partial products of `Conway.prodFun` only depend on the values of the factors at the point
where they are evaluated, so those values may be re-written (and the point moved). -/
theorem prodFun_congr {w v : ℕ → ℂ → ℂ} (N : ℕ) {z z' : ℂ} (h : ∀ n, w n z' = v n z) :
    prodFun w N z' = prodFun v N z := by
  unfold prodFun
  refine Finset.prod_congr rfl fun n _ ↦ congrArg (fun t ↦ 1 + t) (h n)

/-- A summable family of factors stays summable when its values are re-written. -/
theorem summable_of_forall_eq {w v : ℕ → ℂ → ℂ} {z z' : ℂ}
    (hw : Summable fun n ↦ ‖w n z'‖) (h : ∀ n, w n z' = v n z) :
    Summable fun n ↦ ‖v n z‖ :=
  Summable.congr hw fun n ↦ by rw [h n]

/-- The product `Conway.prodFunLimit` only depends on the values of its factors, so that they may
be re-written (and the point of evaluation moved) provided the factors are summable. -/
theorem prodFunLimit_congr {w v : ℕ → ℂ → ℂ} {z z' : ℂ} (h : ∀ n, w n z' = v n z)
    (hw : Summable fun n ↦ ‖w n z'‖) : prodFunLimit w z' = prodFunLimit v z := by
  have hv : Summable fun n ↦ ‖v n z‖ := summable_of_forall_eq hw h
  refine tendsto_nhds_unique (tendsto_prodFun_of_summable hw) ?_
  exact (tendsto_prodFun_of_summable hv).congr fun N ↦ (prodFun_congr N h).symm

/-- The M-test for products on the unit disc `ball 0 1`: locally uniform convergence of the
partial products. -/
theorem tendstoLocallyUniformlyOn_prodFun_of_summable {w : ℕ → ℂ → ℂ}
    (h : ∀ r < (1 : ℝ), ∃ v : ℕ → ℝ, Summable v ∧ ∀ n z, ‖z‖ ≤ r → ‖w n z‖ ≤ v n) :
    TendstoLocallyUniformlyOn (prodFun w) (prodFunLimit w) atTop (ball 0 1) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr ?_
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hK₀
  · exact tendstoUniformlyOn_empty
  · obtain ⟨z₀, hz₀, hmax⟩ :=
      hK.exists_isMaxOn hK₀ (Continuous.continuousOn continuous_norm)
    have hr : ‖z₀‖ < 1 := by simpa using hKU hz₀
    obtain ⟨v, hv, hvb⟩ := h ‖z₀‖ hr
    refine ((tendstoUniformlyOn_prodFun_of_summable ‖z₀‖ hv hvb).mono ?_)
    intro z hz
    simpa using hmax hz

/-- The partial product `Conway.prodFun w N` is holomorphic on `ball 0 1` if the factors are. -/
theorem differentiableOn_prodFun (w : ℕ → ℂ → ℂ) (N : ℕ)
    (h : ∀ n, DifferentiableOn ℂ (w n) (ball 0 1)) :
    DifferentiableOn ℂ (prodFun w N) (ball 0 1) := by
  induction N with
  | zero => exact differentiableOn_const _
  | succ N ih =>
    have h2 : prodFun w (N + 1) = fun z ↦ prodFun w N z * (1 + w N z) := by
      ext z
      unfold prodFun
      rw [Finset.prod_range_succ]
    rw [h2]
    refine DifferentiableOn.mul ih (DifferentiableOn.add (differentiableOn_const _) (h N))

/-- **Conway VII.5.9.** The limit of an infinite product of functions which are dominated, on
every closed disc of the unit disc, by a summable sequence, is holomorphic. -/
theorem differentiableOn_prodFunLimit {w : ℕ → ℂ → ℂ}
    (h1 : ∀ r < (1 : ℝ), ∃ v : ℕ → ℝ, Summable v ∧ ∀ n z, ‖z‖ ≤ r → ‖w n z‖ ≤ v n)
    (h2 : ∀ n, DifferentiableOn ℂ (w n) (ball 0 1)) :
    DifferentiableOn ℂ (prodFunLimit w) (ball 0 1) :=
  (tendstoLocallyUniformlyOn_prodFun_of_summable h1).differentiableOn
    (Eventually.of_forall fun N ↦ differentiableOn_prodFun w N h2) isOpen_ball

/-! ### The M-test for products on an open set -/

/-- `Conway.HypProd G w` is the hypothesis of Conway VII.5 exercise 10: the infinite product
`∏ (1 + w n)` converges in the algebra of functions holomorphic on the open set `G`, that is, on
every compact subset of `G` the factors `w n` are bounded by a summable sequence of constants.  The
equivalent formulation with sup-norms, `Σ n, sup K ‖w n‖ < ∞`, is what Conway's Theorem 5.9 states;
the two forms follow from one another because `K` is compact and the factors are continuous. -/
def HypProd (G : Set ℂ) (w : ℕ → ℂ → ℂ) : Prop :=
  ∀ K, IsCompact K → K ⊆ G → ∃ v : ℕ → ℝ, Summable v ∧ ∀ n z, z ∈ K → ‖w n z‖ ≤ v n

/-- At a point of `G` the factors of a product satisfying `Conway.HypProd` form a summable
family. -/
theorem summable_hypProd {G : Set ℂ} {w : ℕ → ℂ → ℂ} (hv : HypProd G w) (z : ℂ) (hz : z ∈ G) :
    Summable fun n ↦ ‖w n z‖ := by
  obtain ⟨v, hv, hwb⟩ := hv {z} isCompact_singleton (by simpa using hz)
  exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hwb n z (mem_singleton _)) hv

/-- **The Weierstrass M-test for infinite products** (Conway VII.5.9) on an open set: the partial
products of a product satisfying `Conway.HypProd` converge locally uniformly, hence to
`Conway.prodFunLimit`. -/
theorem tendstoLocallyUniformlyOn_prodFun {G : Set ℂ} (hG : IsOpen G) {w : ℕ → ℂ → ℂ}
    (hv : HypProd G w) :
    TendstoLocallyUniformlyOn (prodFun w) (prodFunLimit w) atTop G := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mpr ?_
  intro K hKU hK
  obtain ⟨v, hv, hwb⟩ := hv K hK hKU
  exact tendstoUniformlyOn_prodFun_of_summable_on hv hwb

/-- The partial product `Conway.prodFun w N` is holomorphic on an open set if the factors are: the
general form of `Conway.differentiableOn_prodFun`. -/
theorem differentiableOn_prodFun_on {G : Set ℂ} (w : ℕ → ℂ → ℂ) (N : ℕ)
    (h : ∀ n, DifferentiableOn ℂ (w n) G) : DifferentiableOn ℂ (prodFun w N) G := by
  induction N with
  | zero => exact differentiableOn_const _
  | succ N ih =>
    have h2 : prodFun w (N + 1) = fun z ↦ prodFun w N z * (1 + w N z) := by
      ext z
      unfold prodFun
      rw [Finset.prod_range_succ]
    rw [h2]
    refine DifferentiableOn.mul ih (DifferentiableOn.add (differentiableOn_const _) (h N))

/-- **Conway VII.5.9** on an open set: the product of a family of factors which is
`Conway.HypProd` and holomorphic on `G` is holomorphic on `G`. -/
theorem differentiableOn_prodFunLimit_of_hypProd {G : Set ℂ} (hG : IsOpen G) {w : ℕ → ℂ → ℂ}
    (hv : HypProd G w) (h : ∀ n, DifferentiableOn ℂ (w n) G) :
    DifferentiableOn ℂ (prodFunLimit w) G :=
  (tendstoLocallyUniformlyOn_prodFun hG hv).differentiableOn
    (Eventually.of_forall fun N ↦ differentiableOn_prodFun_on w N h) hG

/-- **Weierstrass's theorem** on locally uniform limits applied to infinite products: the
derivatives of the partial products of a `Conway.HypProd` product converge locally uniformly on
`G` to the derivative of the product. -/
theorem tendstoLocallyUniformlyOn_deriv_prodFun {G : Set ℂ} (hG : IsOpen G) {w : ℕ → ℂ → ℂ}
    (hv : HypProd G w) (h : ∀ n, DifferentiableOn ℂ (w n) G) :
    TendstoLocallyUniformlyOn (fun N ↦ deriv (prodFun w N)) (deriv (prodFunLimit w)) atTop G :=
  (tendstoLocallyUniformlyOn_prodFun hG hv).deriv
    (Eventually.of_forall fun N ↦ differentiableOn_prodFun_on w N h) hG

/-! ### The Blaschke factor (Conway VII.5 Ex. 4) -/

/-- **The Blaschke factor** of `a ∈ ball (0:ℂ) 1`: the conformal automorphism of the unit disc
which interchanges `a` and `0` (Conway VII.5 Ex. 4).  Conway's exercises always assume
`0 < ‖a‖ < 1`; when `a = 0` the definition gives the constant function `0`, because
`(0 : ℂ) / 0 = 0`. -/
def blaschkeFactor (a z : ℂ) : ℂ := (‖a‖ : ℂ) / a * (a - z) / (1 - star a * z)

/-- Complex conjugation preserves the modulus. -/
theorem norm_star (a : ℂ) : ‖star a‖ = ‖a‖ := by
  have h : star a = ⟨a.re, -a.im⟩ := rfl
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, h]
  simp

/-- The algebraic identity `‖1 - ‾a·z‖² - ‖a - z‖² = (1 - ‖a‖²)(1 - ‖z‖²)` in terms of
`Complex.normSq`, which is the basis of the Schwarz-Pick estimate below. -/
theorem blaschke_normSq_sub (a z : ℂ) :
    Complex.normSq ((1 : ℂ) - star a * z) - Complex.normSq (a - z) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The algebraic identity `‖1 - ‾a·z‖² - ‖a - z‖² = (1 - ‖a‖²)(1 - ‖z‖²)` behind the Schwarz-Pick
estimate `Conway.norm_sub_le_norm_one_sub_star_mul` for the Blaschke factor. -/
theorem blaschke_norm_sq_sub (a z : ℂ) :
    ‖(1 : ℂ) - star a * z‖ ^ 2 - ‖a - z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  have h (w : ℂ) : ‖w‖ ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq w).symm
  simp only [h]
  exact blaschke_normSq_sub a z

/-- The denominator of a Blaschke factor does not vanish when `‖star a * z‖ < 1`. -/
theorem one_sub_star_mul_ne_zero (a z : ℂ) (h : ‖star a * z‖ < 1) :
    (1 : ℂ) - star a * z ≠ 0 := by
  intro h₂
  have h₃ : (1 : ℂ) = star a * z := sub_eq_zero.mp h₂
  rw [← h₃] at h
  norm_num at h

/-- The denominator of a Blaschke factor does not vanish on the unit disc. -/
theorem one_sub_star_mul_ne_zero_of_lt (a z : ℂ) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    (1 : ℂ) - star a * z ≠ 0 :=
  one_sub_star_mul_ne_zero a z (by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg z, ha, hz])

/-- `‖star a * z‖ < 1` on the unit disc. -/
theorem norm_star_mul_lt_one (a z : ℂ) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖star a * z‖ < 1 := by
  rw [norm_mul, norm_star]
  nlinarith [norm_nonneg a, norm_nonneg z, ha, hz]

/-- Schwarz-Pick: a Blaschke factor does not increase the pseudo-hyperbolic distance to `0`, i.e.
`‖a - z‖ ≤ ‖1 - ‾a·z‖` inside the closed unit disc. -/
theorem norm_sub_le_norm_one_sub_star_mul (a z : ℂ) (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖a - z‖ ≤ ‖(1 : ℂ) - star a * z‖ := by
  have h1 : ‖a - z‖ ^ 2 ≤ ‖(1 : ℂ) - star a * z‖ ^ 2 := by
    have h2 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      refine mul_nonneg ?_ ?_
      · nlinarith [norm_nonneg a]
      · nlinarith [norm_nonneg z]
    linarith [blaschke_norm_sq_sub a z]
  have h3 : Real.sqrt (‖a - z‖ ^ 2) ≤ Real.sqrt (‖(1 : ℂ) - star a * z‖ ^ 2) :=
    Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

/-- The numerator identity `1 - ‾a·z - (‖a‖/a)·(a - z) = (1 - ‖a‖) + z·(‖a‖/a - ‾a)` which is used
to estimate `‖blaschkeFactor a z - 1‖`. -/
theorem one_sub_blaschkeFactor_num (a z : ℂ) (ha0 : a ≠ 0) :
    (1 : ℂ) - star a * z - (‖a‖ / a) * (a - z) = (1 - ‖a‖) + z * (‖a‖ / a - star a) := by
  have h1 : (‖a‖ / a) * a = ‖a‖ := div_mul_cancel₀ _ ha0
  rw [mul_sub, h1]
  ring

/-- `1 - blaschkeFactor a z = ((1 - ‖a‖) + z·(‖a‖/a - ‾a)) / (1 - ‾a·z)` for `a ≠ 0`. -/
theorem one_sub_blaschkeFactor (a z : ℂ) (ha0 : a ≠ 0) (hz : ‖star a * z‖ < 1) :
    (1 : ℂ) - blaschkeFactor a z =
      ((1 - ‖a‖) + z * (‖a‖ / a - star a)) / (1 - star a * z) := by
  have hd := one_sub_star_mul_ne_zero a z hz
  have h1 : (1 : ℂ) - blaschkeFactor a z =
      ((1 - star a * z) - ‖a‖ / a * (a - z)) / (1 - star a * z) := by
    unfold blaschkeFactor
    rw [sub_div, div_self hd]
  rw [h1, one_sub_blaschkeFactor_num a z ha0]

/-- `‖‖a‖/a - ‾a‖ = 1 - ‖a‖` for `a ≠ 0`: the computation behind
`Conway.norm_sub_one_blaschkeFactor`. -/
theorem norm_blaschkeFactor_num (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) :
    ‖(‖a‖ : ℂ) / a - star a‖ = 1 - ‖a‖ := by
  have hρ2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hρ : 0 < ‖a‖ := by
    apply lt_of_not_ge
    intro h
    apply ha0
    rw [← norm_eq_zero, le_antisymm h (norm_nonneg a)]
  have hstar : star a = ⟨a.re, -a.im⟩ := rfl
  have h1 : ((‖a‖ : ℂ) / a).re = ‖a‖ * a.re / ‖a‖ ^ 2 := by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.normSq_apply]
    rw [← hρ2]
    simp
  have h2 : ((‖a‖ : ℂ) / a).im = -(‖a‖ * a.im) / ‖a‖ ^ 2 := by
    rw [Complex.div_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.normSq_apply]
    rw [← hρ2]
    ring
  have h3 : (star a).re = a.re := by rw [hstar]
  have h4 : (star a).im = -a.im := by rw [hstar]
  have h5 : ((‖a‖ : ℂ) / a - star a).re = ‖a‖ * a.re / ‖a‖ ^ 2 - a.re := by
    rw [Complex.sub_re, h1, h3]
  have h6 : ((‖a‖ : ℂ) / a - star a).im = -(‖a‖ * a.im) / ‖a‖ ^ 2 + a.im := by
    rw [Complex.sub_im, h2, h4, sub_neg_eq_add]
  have h7 : ((‖a‖ : ℂ) / a - star a).re * ((‖a‖ : ℂ) / a - star a).re +
      ((‖a‖ : ℂ) / a - star a).im * ((‖a‖ : ℂ) / a - star a).im = (1 - ‖a‖) * (1 - ‖a‖) := by
    rw [h5, h6]
    have hq : ‖a‖ ≠ 0 := ne_of_gt hρ
    field_simp [hq]
    nlinarith [hρ2 a]
  have h8 : ‖(‖a‖ : ℂ) / a - star a‖ =
      Real.sqrt (((‖a‖ : ℂ) / a - star a).re * ((‖a‖ : ℂ) / a - star a).re +
        ((‖a‖ : ℂ) / a - star a).im * ((‖a‖ : ℂ) / a - star a).im) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    ring
  rw [h8, h7, Real.sqrt_mul_self_eq_abs, abs_eq_self.mpr (by linarith : (0 : ℝ) ≤ 1 - ‖a‖)]

/-- **Conway VII.5 Ex. 4 (b)**: `‖blaschkeFactor a z - 1‖ ≤ (1 - ‖a‖)(1 + ‖z‖)/(1 - ‖a‖·‖z‖)`. -/
theorem norm_sub_one_blaschkeFactor (a z : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖blaschkeFactor a z - 1‖ ≤ (1 - ‖a‖) * (1 + ‖z‖) / (1 - ‖a‖ * ‖z‖) := by
  have hstarz : ‖star a * z‖ < 1 := norm_star_mul_lt_one a z ha hz
  have hd := one_sub_star_mul_ne_zero a z hstarz
  have hden : 1 - ‖a‖ * ‖z‖ ≤ ‖(1 : ℂ) - star a * z‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (star a * z)
    rwa [norm_one, norm_mul, norm_star] at h2
  have hA : (0 : ℝ) ≤ 1 - ‖a‖ := by linarith [norm_nonneg a, ha]
  have hnum : ‖(1 - ‖a‖) + z * (‖a‖ / a - star a)‖ ≤ (1 - ‖a‖) * (1 + ‖z‖) := by
    calc ‖(1 - ‖a‖) + z * (‖a‖ / a - star a)‖
        ≤ ‖(1 - ‖a‖ : ℂ)‖ + ‖z‖ * ‖‖a‖ / a - star a‖ := by
          have := norm_add_le (1 - ‖a‖ : ℂ) (z * (‖a‖ / a - star a))
          rwa [norm_mul] at this
        _ = (1 - ‖a‖) + ‖z‖ * (1 - ‖a‖) := by
          have h2 : (1 : ℂ) - (‖a‖ : ℂ) = ((1 - ‖a‖ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
          have ht : ‖(1 : ℂ) - (‖a‖ : ℂ)‖ = 1 - ‖a‖ := by
            rw [h2, Complex.norm_of_nonneg hA]
          rw [ht, norm_blaschkeFactor_num a ha0 ha]
        _ = (1 - ‖a‖) * (1 + ‖z‖) := by ring
  have hpos : (0 : ℝ) < 1 - ‖a‖ * ‖z‖ := by
    nlinarith [norm_nonneg a, norm_nonneg z, ha, hz]
  have hdp : (0 : ℝ) < ‖(1 : ℂ) - star a * z‖ := by
    refine lt_of_not_ge ?_
    intro h
    have : ‖(1 : ℂ) - star a * z‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [norm_eq_zero] at this
    exact hd this
  rw [norm_sub_rev, one_sub_blaschkeFactor a z ha0 hstarz, norm_div]
  refine (div_le_div_iff₀ hdp hpos).mpr ?_
  exact mul_le_mul hnum hden (le_of_lt hpos)
    (mul_nonneg hA (by linarith [norm_nonneg z] : (0 : ℝ) ≤ 1 + ‖z‖))

/-- **The M-test weight for a Blaschke product** (Conway VII.5 Ex. 4 (b)): on `‖z‖ ≤ r < 1`,
`‖blaschkeFactor a z - 1‖ ≤ (1 - ‖a‖) · (1 + r)/(1 - r)`. -/
theorem norm_sub_one_blaschkeFactor_le (a z : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖blaschkeFactor a z - 1‖ ≤ (1 - ‖a‖) * ((1 + r) / (1 - r)) := by
  refine le_trans (norm_sub_one_blaschkeFactor a z ha0 ha (hz.trans_lt hr)) ?_
  have h1 : (1 : ℝ) + ‖z‖ ≤ 1 + r := by linarith
  have hatz : ‖a‖ * ‖z‖ ≤ r := by
    nlinarith [norm_nonneg a, norm_nonneg z, ha, hz]
  have h2 : 1 - r ≤ 1 - ‖a‖ * ‖z‖ := by linarith
  have hpos : (0 : ℝ) < 1 - ‖a‖ * ‖z‖ := by linarith
  have hr0 : (0 : ℝ) < 1 - r := by linarith
  have hA : (0 : ℝ) ≤ 1 - ‖a‖ := by linarith [norm_nonneg a, ha]
  have h6 : (1 - ‖a‖) * (1 + ‖z‖) / (1 - ‖a‖ * ‖z‖) ≤
      (1 - ‖a‖) * (1 + r) / (1 - ‖a‖ * ‖z‖) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA) ?_
    exact inv_nonneg.mpr (le_of_lt hpos)
  have h7 : (1 - ‖a‖) * (1 + r) / (1 - ‖a‖ * ‖z‖) ≤ (1 - ‖a‖) * (1 + r) / (1 - r) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_le_inv₀ hpos hr0 |>.mpr h2) ?_
    exact mul_nonneg hA (by linarith [norm_nonneg z] : (0 : ℝ) ≤ 1 + r)
  calc (1 - ‖a‖) * (1 + ‖z‖) / (1 - ‖a‖ * ‖z‖)
      ≤ (1 - ‖a‖) * (1 + r) / (1 - r) := le_trans h6 h7
    _ = (1 - ‖a‖) * ((1 + r) / (1 - r)) := mul_div_assoc _ _ _

/-- The Blaschke factor of `a ∈ ball (0:ℂ) 1` maps the unit disc into itself. -/
theorem norm_blaschkeFactor_le_one (a z : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖blaschkeFactor a z‖ ≤ 1 := by
  have hρ : 0 < ‖a‖ := by
    apply lt_of_not_ge
    intro h
    apply ha0
    rw [← norm_eq_zero, le_antisymm h (norm_nonneg a)]
  have hstarz : ‖star a * z‖ < 1 := norm_star_mul_lt_one a z ha hz
  have hd := one_sub_star_mul_ne_zero a z hstarz
  have hden : ‖a - z‖ ≤ ‖(1 : ℂ) - star a * z‖ :=
    norm_sub_le_norm_one_sub_star_mul a z ha (le_of_lt hz)
  have h1 : ‖(‖a‖ : ℂ) / a‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg a), div_self (ne_of_gt hρ)]
  have hdp : (0 : ℝ) < ‖(1 : ℂ) - star a * z‖ := by
    refine lt_of_not_ge ?_
    intro h
    have : ‖(1 : ℂ) - star a * z‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [norm_eq_zero] at this
    exact hd this
  have h2 : ‖blaschkeFactor a z‖ = ‖a - z‖ / ‖(1 : ℂ) - star a * z‖ := by
    unfold blaschkeFactor
    rw [norm_div, norm_mul, h1, one_mul]
  rw [h2]
  exact (div_le_iff₀ hdp).mpr (by rw [one_mul]; exact hden)

/-- A Blaschke factor is holomorphic on the unit disc (Conway VII.5 Ex. 4 (b)). -/
theorem differentiableOn_blaschkeFactor (a : ℂ) (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (blaschkeFactor a) (ball 0 1) := by
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) - star a * z ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hz
    refine one_sub_star_mul_ne_zero a z ?_
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg z, ha, hz]
  unfold blaschkeFactor
  refine DifferentiableOn.div ?_ ?_ hden
  · exact DifferentiableOn.mul (differentiableOn_const _)
      ((differentiableOn_const _).sub differentiableOn_id)
  · exact (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
/-- **Conway VII.5 Ex. 4 (a)**: the estimate `|(a + |a|z)/((1-āz)a)| ≤ (1+r)/(1-r)`. -/
theorem norm_blaschke_a_add (a z : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖(a + (‖a‖ : ℂ) * z) / ((1 - star a * z) * a)‖ ≤ (1 + r) / (1 - r) := by
  have hρ : (0 : ℝ) < ‖a‖ := by
    apply lt_of_not_ge
    intro h
    apply ha0
    rw [← norm_eq_zero, le_antisymm h (norm_nonneg a)]
  have hr0 : (0 : ℝ) < 1 - r := by linarith
  have hrpos : (0 : ℝ) ≤ r := le_trans (norm_nonneg z) hz
  have hA : (0 : ℝ) ≤ 1 + r := by linarith
  have hnum : ‖a + (‖a‖ : ℂ) * z‖ ≤ ‖a‖ * (1 + r) := by
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖(‖a‖ : ℂ) * z‖ ≤ ‖a‖ * r := by
      rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg a)]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg a)
    calc ‖a‖ + ‖(‖a‖ : ℂ) * z‖ ≤ ‖a‖ + ‖a‖ * r := add_le_add (le_refl _) h1
      _ = ‖a‖ * (1 + r) := by ring
  have hden : (1 : ℝ) - r ≤ ‖(1 : ℂ) - star a * z‖ := by
    have h2 : ‖(1 : ℂ)‖ - ‖star a * z‖ ≤ ‖(1 : ℂ) - star a * z‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_mul, norm_star] at h2
    refine le_trans ?_ h2
    have h5 : ‖a‖ * ‖z‖ ≤ r := by nlinarith [norm_nonneg a, norm_nonneg z, ha, hz]
    linarith
  have hdp : (0 : ℝ) < ‖(1 : ℂ) - star a * z‖ := lt_of_lt_of_le hr0 hden
  rw [norm_div, norm_mul]
  refine (div_le_div_iff₀ (mul_pos hdp hρ) hr0).mpr ?_
  calc ‖a + (‖a‖ : ℂ) * z‖ * (1 - r)
      ≤ ‖a‖ * (1 + r) * (1 - r) := mul_le_mul_of_nonneg_right hnum hr0.le
    _ ≤ ‖a‖ * (1 + r) * ‖(1 : ℂ) - star a * z‖ :=
        mul_le_mul_of_nonneg_left hden (mul_nonneg (norm_nonneg a) hA)
    _ = (1 + r) * (‖(1 : ℂ) - star a * z‖ * ‖a‖) := by ring

/-- The partial products of a Blaschke product as `Conway.prodFun`. -/
theorem prodFun_blaschkeFactor (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    prodFun (fun n ↦ blaschkeFactor (a n) - 1) N z =
      ∏ n ∈ Finset.range N, blaschkeFactor (a n) z := by
  unfold prodFun
  refine Finset.prod_congr rfl fun n _ ↦ (add_comm _ _).trans (sub_add_cancel _ _)

/-- **The Blaschke product** `B(z) = ∏ n, (|aₙ|/aₙ)·(aₙ-z)/(1-āₙz)` of a sequence `a` in the unit
disc (Conway VII.5 Ex. 4 (b)); it is defined as the limit `Conway.prodFunLimit` of the partial
products of `Conway.blaschkeFactor`, and converges whenever `Σ (1 - |aₙ|) < ∞`. -/
noncomputable def blaschkeProduct (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  prodFunLimit (fun n ↦ blaschkeFactor (a n) - 1) z

theorem prodFunRange_add (w : ℕ → ℂ → ℂ) (n m : ℕ) (z : ℂ) :
    prodFun w (n + m) z = prodFun w n z * ∏ k ∈ Finset.range m, (1 + w (n + k) z) := by
  unfold prodFun
  exact Finset.prod_range_add (fun i ↦ 1 + w i z) n m

/-- `Conway.prodFunLimit` factorizes into the head `Conway.prodFun` and the shifted tail. -/
theorem prodFunLimit_eq_prod_mul_prodFunLimit {w : ℕ → ℂ → ℂ} (n : ℕ) {z : ℂ}
    (hw : Summable fun k ↦ ‖w k z‖) :
    prodFunLimit w z = prodFun w n z * prodFunLimit (fun k ↦ w (n + k)) z := by
  have hshift : Tendsto (fun m ↦ n + m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h1 : Tendsto (fun m ↦ prodFun w n z * prodFun (fun k ↦ w (n + k)) m z) atTop
      (𝓝 (prodFunLimit w z)) :=
    ((tendsto_prodFun_of_summable hw).comp hshift).congr fun m ↦ prodFunRange_add w n m z
  have hnw : Summable fun k ↦ ‖w (n + k) z‖ :=
    hw.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
  have h3 := (tendsto_prodFun_of_summable hnw).const_mul (prodFun w n z)
  exact tendsto_nhds_unique h1 h3

/-- A product `∏ (1 + w n z)` whose factors are summable with
`Σ ‖w n z‖ < Real.log (3/2)` does not vanish: this is the estimate
`|∏ (1 + w n) - 1| ≤ σ exp σ < 1` behind Conway VII.5.9. -/
theorem prodFunLimit_ne_zero_of_sum_lt {w : ℕ → ℂ → ℂ} {z : ℂ}
    (hw : Summable fun k ↦ ‖w k z‖) (h : ∑' k, ‖w k z‖ < Real.log (3 / 2)) :
    prodFunLimit w z ≠ 0 := by
  set s : ℝ := ∑' k, ‖w k z‖ with hs
  have hlog : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hsum : Summable fun k ↦ Real.exp s * ‖w k z‖ := Summable.mul_left (Real.exp s) hw
  have hle : ∀ k, ‖prodFun w k z * w k z‖ ≤ Real.exp s * ‖w k z‖ := by
    intro k
    have h1 : ‖prodFun w k z‖ ≤ Real.exp s :=
      le_trans (norm_prodFun_le w k z)
        (Real.exp_le_exp.mpr (sum_range_le_tsum hw (fun n ↦ norm_nonneg _) k))
    refine le_trans (norm_mul_le _ _)
      (mul_le_mul h1 (le_refl _) (norm_nonneg _) (Real.exp_nonneg _))
  have h7 : ∑' k, Real.exp s * ‖w k z‖ = Real.exp s * s := by
    rw [tsum_mul_left]
  have h2 : ∑' k, ‖prodFun w k z * w k z‖ ≤ s * Real.exp s := by
    rw [mul_comm s (Real.exp s), ← h7]
    refine Summable.tsum_le_tsum hle ?_ hsum
    exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) hle hsum
  have h4 : ‖prodFunLimit w z - 1‖ ≤ s * Real.exp s := by
    have h6 : ‖prodFunLimit w z - 1‖ = ‖∑' k, prodFun w k z * w k z‖ := by
      rw [prodFunLimit, add_sub_cancel_left]
    rw [h6]
    refine (norm_tsum_le_tsum_norm ?_).trans h2
    exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) hle hsum
  have h5 : s * Real.exp s < (1 : ℝ) := by
    have h6 : s ≤ Real.log (3 / 2) := h.le
    have h7 : Real.exp s ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr h6
    have h8 : Real.log (3 / 2) ≤ 1 / 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
      linarith
    have h9 : s * Real.exp s ≤ Real.log (3 / 2) * (3 / 2) := by
      refine le_trans (mul_le_mul h6 h7 (Real.exp_nonneg _) hlog.le) ?_
      rw [Real.exp_log (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)]
    have h10 : Real.log (3 / 2) * (3 / 2) ≤ (1 / 2) * (3 / 2) :=
      mul_le_mul_of_nonneg_right h8 (by norm_num)
    linarith
  intro h6
  have h7 : ‖prodFunLimit w z - 1‖ = (1 : ℝ) := by rw [h6]; simp
  rw [h7] at h4
  linarith

/-- **Conway VII.5 Ex. 4 (b)**: for `‖z‖ < 1` the tail of the series of the factors
`‖blaschkeFactor (a n) z - 1‖` is summable and uniformly small. -/
theorem summable_blaschkeFactor_sub_one (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1)
    (ha0 : ∀ n, a n ≠ 0) (hsum : Summable fun n ↦ 1 - ‖a n‖) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n ↦ ‖blaschkeFactor (a n) z - 1‖ := by
  have hC : Summable fun n ↦ (1 - ‖a n‖) * ((1 + ‖z‖) / (1 - ‖z‖)) :=
    hsum.mul_right ((1 + ‖z‖) / (1 - ‖z‖))
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) ?_ hC
  intro n
  exact norm_sub_one_blaschkeFactor_le (a n) z (ha0 n) (ha n) (le_refl _) hz

/-- The tail `∑' k, f (i + k)` of a summable series tends to `0` as `i → ∞`
(Conway VII.5 Ex. 4 (b)). -/
theorem tendsto_tsum_nat_add_atTop_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun i ↦ ∑' k, f (i + k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i ↦ (∑' j, f j) - ∑ k ∈ Finset.range i, f k) atTop (𝓝 0) := by
    have h : Tendsto (fun i ↦ (∑' j, f j) - ∑ k ∈ Finset.range i, f k) atTop
        (𝓝 (∑' j, f j - ∑' j, f j)) :=
      tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  refine h1.congr' (Filter.Eventually.of_forall ?_)
  intro i
  have hce : ∑' k, f (i + k) = ∑' k, f (k + i) :=
    tsum_congr fun k ↦ congrArg f (Nat.add_comm i k)
  have h2 : ∑' k, f (k + i) = (∑' j, f j) - ∑ k ∈ Finset.range i, f k := by
    linarith [hf.sum_add_tsum_nat_add i]
  exact (hce.trans h2).symm

/-- Some tail of a summable series is smaller than any prescribed positive number
(Conway VII.5 Ex. 4 (b)). -/
theorem exists_tsum_nat_add_lt {f : ℕ → ℝ} (hf : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∑' k, f (N + k) < ε := by
  have ht := (tendsto_tsum_nat_add_atTop_zero hf).eventually_lt tendsto_const_nhds hε
  exact ht.exists

/-- A Blaschke factor vanishes at its own point `a` (Conway VII.5 Ex. 4 (b)). -/
theorem blaschkeFactor_self (a : ℂ) : blaschkeFactor a a = 0 := by
  unfold blaschkeFactor
  rw [sub_self, mul_zero, zero_div]

/-- The only zero of a Blaschke factor is `a` itself (Conway VII.5 Ex. 4 (b)). -/
theorem blaschkeFactor_ne_zero (a z : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hne : z ≠ a) : blaschkeFactor a z ≠ 0 := by
  have hd : (1 : ℂ) - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_lt a z ha hz
  have hc : (‖a‖ : ℂ) / a ≠ 0 := by
    intro h
    rw [div_eq_zero_iff] at h
    cases h with
    | inl h => exact ha0 (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h))
    | inr h => exact ha0 h
  have hsub : a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hne h.symm
  intro h
  unfold blaschkeFactor at h
  rw [div_eq_zero_iff] at h
  cases h with
  | inl h =>
      rw [mul_eq_zero] at h
      cases h with
      | inl h => exact hc h
      | inr h => exact hsub h
  | inr hden => exact hd hden

/-- **Conway VII.5 Ex. 4 (b)**: every `a n` is a zero of the Blaschke product of `a`. -/
theorem blaschkeProduct_a_eq_zero (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1) (ha0 : ∀ n, a n ≠ 0)
    (hsum : Summable fun n ↦ 1 - ‖a n‖) (n : ℕ) : blaschkeProduct a (a n) = 0 := by
  have hw : Summable fun k ↦ ‖(blaschkeFactor (a k) - 1) (a n)‖ :=
    summable_blaschkeFactor_sub_one a ha ha0 hsum (ha n)
  have h1 : prodFun (fun k ↦ blaschkeFactor (a k) - 1) (n + 1) (a n) = 0 := by
    rw [prodFun_blaschkeFactor]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self n)) ?_
    exact blaschkeFactor_self (a n)
  have h2 := prodFunLimit_eq_prod_mul_prodFunLimit (n + 1) hw
  change prodFunLimit (fun k ↦ blaschkeFactor (a k) - 1) (a n) = 0
  rw [h2, h1, zero_mul]

/-- **Conway VII.5 Ex. 4 (b)**: the zeros of a Blaschke product in the unit disc are exactly the
points `a n`: the head of the product is a finite product which does not vanish as soon as
`z ≠ a n` for every `n`, and the tail does not vanish because it is within
`σ exp σ < 1` of `1` (`Conway.prodFunLimit_ne_zero_of_sum_lt`). -/
theorem blaschkeProduct_eq_zero (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1) (ha0 : ∀ n, a n ≠ 0)
    (hsum : Summable fun n ↦ 1 - ‖a n‖) {z : ℂ} (hz : ‖z‖ < 1) :
    blaschkeProduct a z = 0 ↔ ∃ n, z = a n := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ hn ▸ blaschkeProduct_a_eq_zero a ha ha0 hsum n⟩
  intro hz0
  unfold blaschkeProduct at hz0
  by_contra hne
  have hw : Summable fun n ↦ ‖(blaschkeFactor (a n) - 1) z‖ :=
    summable_blaschkeFactor_sub_one a ha ha0 hsum hz
  have hlog : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_tsum_nat_add_lt hw hlog
  have htail : prodFunLimit (fun k ↦ blaschkeFactor (a (N + k)) - 1) z ≠ 0 :=
    prodFunLimit_ne_zero_of_sum_lt
      (Summable.comp_injective (f := fun n ↦ ‖(blaschkeFactor (a n) - 1) z‖) hw
        fun _ _ h ↦ Nat.add_left_cancel h) hN
  have hhead : prodFun (fun n ↦ blaschkeFactor (a n) - 1) N z ≠ 0 := by
    rw [prodFun_blaschkeFactor, Finset.prod_ne_zero_iff]
    intro n hn
    exact blaschkeFactor_ne_zero (a n) z (ha0 n) (ha n) hz fun haz ↦ hne ⟨n, haz⟩
  have h5 : prodFunLimit (fun n ↦ blaschkeFactor (a n) - 1) z =
      prodFun (fun n ↦ blaschkeFactor (a n) - 1) N z *
        prodFunLimit (fun k ↦ blaschkeFactor (a (N + k)) - 1) z :=
    prodFunLimit_eq_prod_mul_prodFunLimit N hw
  rw [h5] at hz0
  exact mul_ne_zero hhead htail hz0

/-- **Conway VII.5 Ex. 4 (b)**: a Blaschke product is bounded by `1` on the unit disc: each of
the partial products has modulus at most `1` by `Conway.norm_blaschkeFactor_le_one`. -/
theorem norm_blaschkeProduct_le_one (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1) (ha0 : ∀ n, a n ≠ 0)
    (hsum : Summable fun n ↦ 1 - ‖a n‖) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖blaschkeProduct a z‖ ≤ 1 := by
  have hw : Summable fun n ↦ ‖(blaschkeFactor (a n) - 1) z‖ :=
    summable_blaschkeFactor_sub_one a ha ha0 hsum hz
  have h1 : Tendsto (fun N ↦ ‖prodFun (fun n ↦ blaschkeFactor (a n) - 1) N z‖) atTop
      (𝓝 ‖blaschkeProduct a z‖) := (tendsto_prodFun_of_summable hw).norm
  have h2 : ∀ N, ‖prodFun (fun n ↦ blaschkeFactor (a n) - 1) N z‖ ≤ (1 : ℝ) := by
    intro N
    rw [prodFun_blaschkeFactor, norm_prod]
    calc ∏ n ∈ Finset.range N, ‖blaschkeFactor (a n) z‖
        ≤ ∏ n ∈ Finset.range N, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              (fun n _ ↦ norm_blaschkeFactor_le_one (a n) z (ha0 n) (ha n) hz)
      _ = 1 := Finset.prod_const_one
  exact le_of_tendsto_of_tendsto' h1 tendsto_const_nhds h2

/-- **Conway VII.5 Ex. 4 (b)**: the partial products of a Blaschke product converge locally
uniformly on the unit disc, i.e. the product converges in `holo(B(0;1))`; this is the M-test with
the weight `(1 - ‖a n‖) * (1 + r) / (1 - r)` of `Conway.norm_blaschke_a_add`. -/
theorem tendstoLocallyUniformlyOn_blaschkeProduct (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1)
    (ha0 : ∀ n, a n ≠ 0) (hsum : Summable fun n ↦ 1 - ‖a n‖) :
    TendstoLocallyUniformlyOn (prodFun (fun n ↦ blaschkeFactor (a n) - 1))
      (blaschkeProduct a) atTop (ball 0 1) :=
  tendstoLocallyUniformlyOn_prodFun_of_summable fun r hr ↦
    ⟨fun n ↦ (1 - ‖a n‖) * ((1 + r) / (1 - r)), hsum.mul_right _, fun n z hz ↦
      norm_sub_one_blaschkeFactor_le (a n) z (ha0 n) (ha n) hz hr⟩

/-- **Conway VII.5 Ex. 4 (b)**: a Blaschke product is holomorphic on the unit disc. -/
theorem differentiableOn_blaschkeProduct (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1)
    (ha0 : ∀ n, a n ≠ 0) (hsum : Summable fun n ↦ 1 - ‖a n‖) :
    DifferentiableOn ℂ (blaschkeProduct a) (ball 0 1) :=
  differentiableOn_prodFunLimit
    (fun r hr ↦ ⟨fun n ↦ (1 - ‖a n‖) * ((1 + r) / (1 - r)), hsum.mul_right _, fun n z hz ↦
      norm_sub_one_blaschkeFactor_le (a n) z (ha0 n) (ha n) hz hr⟩)
    fun n ↦ (differentiableOn_blaschkeFactor (a n) (ha n)).sub (differentiableOn_const _)

/-- **Conway VII.5, Exercise 4 (b)**: if `0 < |aₙ| < 1` for every `n` and `Σ (1 - |aₙ|) < ∞`,
then the infinite product
`B(z) = ∏ₙ (|aₙ|/aₙ) · (aₙ - z)/(1 - āₙ z)` converges in `holo(B(0;1))`, satisfies
`|B(z)| ≤ 1`, and its zeros in `B(0;1)` are exactly the points `aₙ`.

*Proof (the handwritten solution).* By (a) (namely `Conway.norm_sub_one_blaschkeFactor_le`) the
`n`-th factor differs from `1` by at most `(1 - |aₙ|) · (1 + r)/(1 - r)` on `‖z‖ ≤ r < 1`, which
is summable: the M-test for products (Conway VII.5.9, formalized by
`Conway.tendstoLocallyUniformlyOn_prodFun_of_summable`) gives a holomorphic `B` on the disc, and
`|B| ≤ 1` follows from `|blaschkeFactor a z| ≤ 1` (`Conway.norm_blaschkeFactor_le_one`) on the
partial products. Every `aₙ` is a zero because the `n`-th factor vanishes there, and conversely
`B z ≠ 0` off the `aₙ`: the head `∏ k < N` is a finite non-zero product and, taking `N` so large
that `Σ_{k ≥ N} |blaschkeFactor (a k) z - 1| < log (3/2)`, the tail is within
`σ exp σ < 1` of `1`. -/
theorem ex75_ex4_b (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ < 1) (ha0 : ∀ n, a n ≠ 0)
    (hsum : Summable fun n ↦ 1 - ‖a n‖) :
    AnalyticOn ℂ (blaschkeProduct a) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖blaschkeProduct a z‖ ≤ 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, blaschkeProduct a z = 0 ↔ ∃ n, z = a n :=
  ⟨(differentiableOn_blaschkeProduct a ha ha0 hsum).analyticOn isOpen_ball,
    fun z hz ↦ norm_blaschkeProduct_le_one a ha ha0 hsum
      (by rwa [Metric.mem_ball, dist_eq_norm, sub_zero] at hz), fun z hz ↦
      blaschkeProduct_eq_zero a ha ha0 hsum
        (by rwa [Metric.mem_ball, dist_eq_norm, sub_zero] at hz)⟩

/-- **Conway VII.5 Ex. 4 (c)**: every point of the unit circle is `exp (θ * I)`
for some real `θ`. -/
theorem exists_real_exp_eq_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, Complex.exp (θ * Complex.I) = z := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ :=
    Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨θ, ?_⟩
  rw [← Circle.coe_exp]
  exact congrArg (fun c : Circle => (c : ℂ)) hθ

/-- **Conway VII.5 Ex. 4 (c)**: the sequence `a n := (1 - 2^{-n-2}) exp (2 π i q n)` of the
handwritten solution, where `q n := f (n.unpair.1)` for a surjection `f : ℕ → ℚ`: every rational
number then occurs infinitely often in `q`. -/
noncomputable def ex4cSeq (f : ℕ → ℚ) (n : ℕ) : ℂ :=
  (1 - ((1 / 2 : ℝ) : ℂ) ^ (n + 2)) *
    Complex.exp ((2 * Real.pi * (f (Nat.unpair n).1) : ℝ) * Complex.I)

/-- The estimate `2^{-n-2} ≤ 1/2` used throughout Conway VII.5 Ex. 4 (c). -/
theorem pow_half_le (n : ℕ) : ((1 / 2 : ℝ) ^ (n + 2)) ≤ 1 / 2 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (by omega : (1 : ℕ) ≤ n + 2)
  rwa [pow_one] at h

/-- `|1 - t| = 1 - t` for a real `t ≤ 1`, stated for the complex norm. -/
theorem norm_one_sub_coe {t : ℝ} (ht : t ≤ 1) : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
  have h : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by norm_cast
  rw [h, Complex.norm_of_nonneg (by linarith)]

/-- `‖(1 : ℂ) - x ^ m‖ = 1 - x ^ m` for a real number `0 ≤ x ≤ 1`: the shape in which the
elaborator leaves the first factor of `Conway.ex4cSeq`. -/
theorem norm_one_sub_coe_pow {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    ‖(1 : ℂ) - (x : ℂ) ^ m‖ = 1 - x ^ m := by
  have hmx : x ^ m ≤ 1 := by
    have h := pow_le_pow_of_le_one hx hx1 (Nat.zero_le m)
    rwa [pow_zero] at h
  have h : (x : ℂ) ^ m = ((x ^ m : ℝ) : ℂ) := by norm_cast
  rw [h, norm_one_sub_coe hmx]

/-- The modulus of the sequence of Conway VII.5 Ex. 4 (c): `|a n| = 1 - 2^{-n-2}`. -/
theorem norm_ex4cSeq (f : ℕ → ℚ) (n : ℕ) :
    ‖ex4cSeq f n‖ = 1 - (1 / 2 : ℝ) ^ (n + 2) := by
  have hnorm : ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ) ^ (n + 2)‖ = 1 - (1 / 2 : ℝ) ^ (n + 2) :=
    norm_one_sub_coe_pow (by norm_num) (by norm_num) (n + 2)
  rw [ex4cSeq, norm_mul, hnorm, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The sequence of Conway VII.5 Ex. 4 (c) lies in the unit disc. -/
theorem ex4cSeq_lt_one (f : ℕ → ℚ) (n : ℕ) : ‖ex4cSeq f n‖ < 1 := by
  rw [norm_ex4cSeq]
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := pow_pos (by norm_num) (n + 2)
  linarith

/-- The sequence of Conway VII.5 Ex. 4 (c) never vanishes. -/
theorem ex4cSeq_ne_zero (f : ℕ → ℚ) (n : ℕ) : ex4cSeq f n ≠ 0 := by
  intro h
  have := norm_ex4cSeq f n
  rw [h, norm_zero] at this
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := pow_pos (by norm_num) (n + 2)
  linarith [pow_half_le n]

/-- The sequence of Conway VII.5 Ex. 4 (c) satisfies the Blaschke condition `Σ (1 - |a n|) < ∞`. -/
theorem summable_one_sub_norm_ex4cSeq (f : ℕ → ℚ) : Summable fun n ↦ 1 - ‖ex4cSeq f n‖ := by
  have h1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have h2 : Summable fun n ↦ (1 / 2 : ℝ) ^ (n + 2) :=
    h1.comp_injective (f := fun k ↦ (1 / 2 : ℝ) ^ k) fun _ _ ↦ Nat.add_right_cancel
  convert h2 using 1
  ext n
  rw [norm_ex4cSeq]
  ring

/-- **Conway VII.5 Ex. 4 (c)**: every point of the unit circle is a limit point of the sequence
`Conway.ex4cSeq`: the angles `2 π q` with `q` rational are dense, each of them occurs infinitely
often in the sequence, and the moduli `1 - 2^{-n-2}` tend to `1`. -/
theorem ex4cSeq_dense (f : ℕ → ℚ) (hf : Function.Surjective f) {z : ℂ} (hz : ‖z‖ = 1)
    {ε : ℝ} (hε : 0 < ε) : Filter.Frequently (fun n ↦ ex4cSeq f n ∈ ball z ε) atTop := by
  obtain ⟨θ, hθ⟩ := exists_real_exp_eq_of_norm_one hz
  have h2π : (2 : ℝ) * Real.pi ≠ 0 := by
    intro h
    exact Real.pi_ne_zero (by linarith)
  set t₀ : ℝ := θ / (2 * Real.pi) with ht0
  have hg : Continuous (fun t : ℝ ↦ Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) := by
    refine Complex.continuous_exp.comp ?_
    refine Continuous.mul ?_ continuous_const
    exact Complex.continuous_ofReal.comp (Continuous.mul continuous_const continuous_id)
  obtain ⟨δ, hδ, hgoal⟩ :=
    (Metric.tendsto_nhds_nhds.mp (hg.tendsto t₀)) (ε / 2) (by linarith)
  obtain ⟨q, hq⟩ := exists_rat_near t₀ hδ
  obtain ⟨i, hi⟩ := hf q
  have ht2 : (2 * Real.pi * t₀ : ℝ) = θ := by
    rw [ht0, mul_comm (2 * Real.pi) (θ / (2 * Real.pi)), div_mul_cancel₀ _ h2π]
  have hEq : Complex.exp ((2 * Real.pi * t₀ : ℝ) * Complex.I) = z := by rw [ht2]; exact hθ
  have hq' : dist (q : ℝ) t₀ < δ := by
    rw [Real.dist_eq, abs_sub_comm]
    exact hq
  have hclose : ‖Complex.exp ((2 * Real.pi * (q : ℝ) : ℝ) * Complex.I) - z‖ < ε / 2 := by
    have h2 := hgoal hq'
    rw [hEq] at h2
    simpa only [dist_eq_norm] using h2
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hp (ε / 2) (by linarith)
  refine frequently_atTop.mpr (fun a ↦ ⟨Nat.pair i (a + J), ?_, ?_⟩)
  · have := Nat.right_le_pair i (a + J)
    omega
  · rw [Metric.mem_ball, dist_eq_norm]
    have hJ' : (1 / 2 : ℝ) ^ (Nat.pair i (a + J) + 2) < ε / 2 := by
      have h := hJ (Nat.pair i (a + J) + 2) (by
        have := Nat.right_le_pair i (a + J)
        omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at h
    set E : ℂ := Complex.exp ((2 * Real.pi * (q : ℝ) : ℝ) * Complex.I) with hE
    set u : ℂ := ((1 / 2 : ℝ) : ℂ) ^ (Nat.pair i (a + J) + 2) with hu
    have hseq : ex4cSeq f (Nat.pair i (a + J)) = (1 - u) * E := by
      rw [ex4cSeq]
      simp only [Nat.unpair_pair, hi, ← hu, ← hE]
    have hEn : ‖E‖ = 1 := by
      rw [hE]
      exact Complex.norm_exp_ofReal_mul_I _
    have hun : ‖u‖ = (1 / 2 : ℝ) ^ (Nat.pair i (a + J) + 2) := by
      rw [hu, norm_pow, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    have hmain : ‖(1 - u) * E - E‖ = (1 / 2 : ℝ) ^ (Nat.pair i (a + J) + 2) := by
      rw [show (1 - u) * E - E = -u * E from by ring, norm_mul, norm_neg, hun, hEn, mul_one]
    have hclose' : ‖E - z‖ < ε / 2 := by
      rw [hE]
      exact hclose
    have htri : ‖(1 - u) * E - z‖ ≤ ‖(1 - u) * E - E‖ + ‖E - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle ((1 - u) * E) E z
    rw [hseq]
    refine lt_of_le_of_lt htri ?_
    rw [hmain]
    linarith

/-- **Conway VII.5, Exercise 4 (c)**: there is a sequence `{aₙ}` in `B(0;1)` with
`Σ (1 - |aₙ|) < ∞` such that every point `e^{iθ}` of the unit circle is a limit point of `{aₙ}`:
the sequence `Conway.ex4cSeq` of the handwritten solution, in which every rational number `q`
occurs infinitely often in `2 π q`. -/
theorem ex75_ex4_c :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ < 1) ∧ (∀ n, a n ≠ 0) ∧ (Summable fun n ↦ 1 - ‖a n‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ ε > 0, Filter.Frequently (fun n ↦ a n ∈ ball z ε) atTop := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, Function.Surjective f :=
    countable_iff_exists_surjective.mp inferInstance
  exact ⟨ex4cSeq f, ex4cSeq_lt_one f, ex4cSeq_ne_zero f, summable_one_sub_norm_ex4cSeq f,
    fun z hz ε hε ↦ ex4cSeq_dense f hf hz hε⟩

end

end Conway

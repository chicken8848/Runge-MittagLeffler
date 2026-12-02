/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Conway.Ex75c

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercise 10

This file formalizes Conway's Exercise 10 of Chapter VII Section 5: the series obtained by
differentiating an infinite product of functions which are holomorphic on an open set `G`, and its
behavior at the zeros of the product.

Conway's hypothesis "the product `∏ f n` converges in the algebra `holo G`" is read in the strong
(absolutely convergent, uniformly on compact sets) sense of his Definition 5.5 and Theorem 5.9, and
is formalized by `Conway.HypProd`: on every compact subset of `G` the factors `w n = f n - 1` are
bounded by a summable sequence of constants.  With `f n = 1 + w n`,

* `Conway.prodFun w N` is the partial product `∏ n < N, (1 + w n)`,
* `Conway.prodFunLimit w` is the product `f`,
* `Conway.tailProd w m` is the tail `∏ n ≥ m, (1 + w n)`,
* `Conway.delProd w k` is the product with the `k`-th factor removed,

and the two parts of the exercise become:

* (a) `∑ k, deriv (w k) • Conway.delProd w k` converges locally uniformly on `G` to
  `deriv (Conway.prodFunLimit w)` (`Conway.ex75_ex10_a`);
* (b) on the compact subsets of `G` which avoid the zero set of the product, the logarithmic
  derivatives `∑ k < N, deriv (w k) / (1 + w k)` converge uniformly to
  `deriv f / f` (`Conway.ex75_ex10_b`).

The proof of (a) is the exact Leibniz identity
`∑ k < N, deriv (w k) z • Conway.delProd w k z =
  deriv (Conway.prodFun w N) z * Conway.tailProd w N z`
(`Conway.sum_deriv_smul_delProd_eq`), combined with the two limits
`deriv (Conway.prodFun w N) → deriv (Conway.prodFunLimit w)`, which hold locally uniformly by
Weierstrass's theorem (`Conway.tendstoLocallyUniformlyOn_deriv_prodFun`), and
`Conway.tailProd w N → 1` uniformly on compact sets
(`Conway.tendstoUniformlyOn_tailProd_of_summable_on`).  Part (b) uses the finite factorization
`deriv (Conway.prodFun w N) / Conway.prodFun w N = ∑ k < N, deriv (w k) / (1 + w k)`
(`Conway.div_deriv_prodFun_eq_sum`) and an `ε`-argument for the quotient of two uniformly
convergent sequences of functions (`Conway.tendstoUniformlyOn_div`).

## Implementation notes

Mathlib's `TendstoUniformlyOn.mul` and `.div` are the versions for uniform *groups*, which apply to
the addition and subtraction of complex-valued functions but not to multiplication and division of
their values; the `ε`-arguments which replace them are `Conway.tendstoUniformlyOn_mul_tailProd` and
`Conway.tendstoUniformlyOn_div`, both based on the bound attained by a continuous function on a
compact set (`Conway.IsCompact.exists_forall_norm_le`).
-/

open Set Filter TopologicalSpace Metric
open scoped Topology BigOperators

@[expose] public section

namespace Conway

noncomputable section

variable {w : ℕ → ℂ → ℂ} {K : Set ℂ}

/-! ### The tail of an infinite product -/

/-- The factors of the tail of an infinite product: `Conway.tailFun w m k = w (m + k)`, so that
`Conway.tailProd w m` is the product `∏ k, (1 + w (m + k))`. -/
def tailFun (w : ℕ → ℂ → ℂ) (m : ℕ) : ℕ → ℂ → ℂ := fun k z ↦ w (m + k) z

/-- The tail `∏ n ≥ m, (1 + w n)` of the infinite product `∏ (1 + w n)` (Conway VII.5 Ex. 10):
`Conway.prodFunLimit` applied to the shifted factors `Conway.tailFun`. -/
def tailProd (w : ℕ → ℂ → ℂ) (m : ℕ) : ℂ → ℂ := prodFunLimit (tailFun w m)

/-- The product `Conway.prodFunLimit w` with the factor `1 + w k` removed (Conway VII.5 Ex. 10 (a)):
the `k`-th term of the series of that exercise is `deriv (w k) • Conway.delProd w k`. -/
def delProd (w : ℕ → ℂ → ℂ) (k : ℕ) : ℂ → ℂ := fun z ↦ prodFun w k z * tailProd w (k + 1) z

theorem summable_tailFun {z : ℂ} (hw : Summable fun k ↦ ‖w k z‖) (m : ℕ) :
    Summable fun k ↦ ‖tailFun w m k z‖ :=
  hw.comp_injective fun _ _ h ↦ Nat.add_left_cancel h

@[simp]
theorem prodFun_tailFun_zero (m : ℕ) (z : ℂ) : prodFun (tailFun w m) 0 z = 1 := by
  unfold prodFun tailFun
  simp

@[simp]
theorem prodFun_tailFun_one (m : ℕ) (z : ℂ) : prodFun (tailFun w m) 1 z = 1 + w m z := by
  unfold prodFun tailFun
  simp

/-- The product `Conway.prodFunLimit` factorizes into a head and the tail `Conway.tailProd`. -/
theorem prodFunLimit_eq_prod_mul_tailProd (m : ℕ) {z : ℂ} (hw : Summable fun k ↦ ‖w k z‖) :
    prodFunLimit w z = prodFun w m z * tailProd w m z :=
  prodFunLimit_eq_prod_mul_prodFunLimit m hw

/-- The tail product splits off its first factor: `∏ n ≥ m, (1 + w n) =
(1 + w m) * ∏ n ≥ m + 1, (1 + w n)` (Conway VII.5 Ex. 10). -/
theorem tailProd_eq_one_add_mul (m : ℕ) {z : ℂ} (hw : Summable fun k ↦ ‖w k z‖) :
    tailProd w m z = (1 + w m z) * tailProd w (m + 1) z := by
  have h1 := prodFunLimit_eq_prod_mul_prodFunLimit 1 (summable_tailFun hw m)
  have h2 : (fun k ↦ tailFun w m (1 + k)) = tailFun w (m + 1) := by
    funext k z
    simp only [tailFun]
    congr 1
    omega
  unfold tailProd
  rw [h1, h2, prodFun_tailFun_one]

/-- **The tail of a convergent product is small**: with the bounds `v` of `Conway.HypProd`, the
tail product differs from `1` by at most `exp (Σ' v)` times the `m`-th tail of `v` (Conway VII.5
Ex. 10). -/
theorem norm_one_sub_tailProd_le {v : ℕ → ℝ} (hv : Summable v)
    (hwb : ∀ n z, z ∈ K → ‖w n z‖ ≤ v n) (m : ℕ) {z : ℂ} (hz : z ∈ K) :
    ‖tailProd w m z - 1‖ ≤ Real.exp (∑' n, v n) * ∑' i, v (m + i) := by
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ (norm_nonneg (w n z)).trans (hwb n z hz)
  have hsh : Summable fun n ↦ v (m + n) :=
    hv.comp_injective fun _ _ h ↦ Nat.add_left_cancel h
  have h1 := norm_prodFunLimit_sub_prodFun_le (w := tailFun w m) (v := fun n ↦ v (m + n)) hsh
    (fun n ↦ hwb (m + n) z hz) 0
  have h2 : (fun i ↦ v (m + (0 + i))) = fun i ↦ v (m + i) := by
    funext i
    rw [Nat.zero_add]
  have h3 : ∑' n, v (m + n) ≤ ∑' n, v n := by
    have h4 : ∑' n, v (m + n) = ∑' n, v (n + m) :=
      tsum_congr fun n ↦ congrArg v (Nat.add_comm m n)
    rw [h4]
    have h5 : ∑' n, v (n + m) = ∑' n, v n - ∑ k ∈ Finset.range m, v k := by
      linarith [hv.sum_add_tsum_nat_add m]
    rw [h5]
    exact sub_le_self _ (Finset.sum_nonneg fun k _ ↦ hv0 k)
  have h6 : ‖tailProd w m z - 1‖ = ‖prodFunLimit (tailFun w m) z - prodFun (tailFun w m) 0 z‖ := by
    unfold tailProd
    rw [prodFun_tailFun_zero]
  calc ‖tailProd w m z - 1‖
      = ‖prodFunLimit (tailFun w m) z - prodFun (tailFun w m) 0 z‖ := h6
    _ ≤ Real.exp (∑' n, v (m + n)) * ∑' i, v (m + (0 + i)) := h1
    _ = Real.exp (∑' n, v (m + n)) * ∑' i, v (m + i) := by rw [h2]
    _ ≤ Real.exp (∑' n, v n) * ∑' i, v (m + i) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3)
          (tsum_nonneg fun i ↦ hv0 (m + i))

/-- **The tail of a convergent product tends to `1`**, uniformly on any set on which the factors
are bounded by a summable sequence (Conway VII.5 Ex. 10). -/
theorem tendstoUniformlyOn_tailProd_of_summable_on {v : ℕ → ℝ}
    (hv : Summable v) (hwb : ∀ n z, z ∈ K → ‖w n z‖ ≤ v n) :
    TendstoUniformlyOn (tailProd w) (fun _ ↦ 1) atTop K := by
  refine tendstoUniformlyOn_iff.mpr (fun ε hε ↦ ?_)
  have h2 : Tendsto (fun m ↦ Real.exp (∑' n, v n) * ∑' i, v (m + i)) atTop (𝓝 0) := by
    simpa using Tendsto.const_mul (Real.exp (∑' n, v n)) (tendsto_tsum_nat_add_atTop_zero hv)
  filter_upwards [h2.eventually_lt tendsto_const_nhds hε] with m hm z hz
  simpa [dist_eq_norm, norm_sub_rev] using (norm_one_sub_tailProd_le hv hwb m hz).trans_lt hm

/-- On an open set, the tails of a `Conway.HypProd` product tend to `1` locally uniformly
(Conway VII.5 Ex. 10). -/
theorem tendstoLocallyUniformlyOn_tailProd {G : Set ℂ} (hG : IsOpen G) (hv : HypProd G w) :
    TendstoLocallyUniformlyOn (tailProd w) (fun _ ↦ 1) atTop G :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mpr fun K hKU hK ↦
    let ⟨_, hv, hwb⟩ := hv K hK hKU
    tendstoUniformlyOn_tailProd_of_summable_on hv hwb

/-! ### Bounds on compact sets -/

/-- A function which is continuous on a compact set is bounded there: the extreme value theorem. -/
theorem IsCompact.exists_forall_norm_le {f : ℂ → ℂ} (hK : IsCompact K) (hc : ContinuousOn f K) :
    ∃ C, ∀ z ∈ K, ‖f z‖ ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hK₀
  · exact ⟨0, fun z hz ↦ absurd hz (Set.notMem_empty z)⟩
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hK₀ hc.norm
    exact ⟨‖f x‖, fun z hz ↦ isMaxOn_iff.mp hmax z hz⟩

/-! ### Multiplication and division of uniformly convergent sequences -/

/-- **Multiplication by the tail of a convergent product**: if `F` converges to `f` uniformly on
the compact set `K` and the factors of the product `∏ (1 + w n)` are bounded on `K` by a summable
sequence, then `fun N z ↦ F N z * Conway.tailProd w N z` converges to `f` uniformly on `K` (this
`ε`-argument replaces `TendstoUniformlyOn.mul`, which Mathlib does not have for the product of two
complex-valued functions; a continuous function is bounded on the compact set `K`). -/
theorem tendstoUniformlyOn_mul_tailProd {v : ℕ → ℝ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hv : Summable v) (hwb : ∀ n z, z ∈ K → ‖w n z‖ ≤ v n) (hK : IsCompact K)
    (hf : ContinuousOn f K) (h : TendstoUniformlyOn F f atTop K) :
    TendstoUniformlyOn (fun N z ↦ F N z * tailProd w N z) f atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hK₀
  · exact tendstoUniformlyOn_empty
  · obtain ⟨x₀, hx₀⟩ := hK₀
    obtain ⟨C, hC⟩ := IsCompact.exists_forall_norm_le hK hf
    have hC0 : (0 : ℝ) ≤ C := (norm_nonneg (f x₀)).trans (hC x₀ hx₀)
    set M : ℝ := C + 1 with hMdef
    have hM0 : (0 : ℝ) < M := by
      rw [hMdef]
      linarith
    have hM : ∀ z ∈ K, ‖f z‖ ≤ M := by
      intro z hz
      rw [hMdef]
      linarith [hC z hz]
    have hM2 : (0 : ℝ) < M + 2 := add_pos hM0 (by norm_num : (0 : ℝ) < 2)
    refine tendstoUniformlyOn_iff.mpr (fun ε hε ↦ ?_)
    set η : ℝ := min 1 (ε / (M + 2)) with hη
    have hη0 : (0 : ℝ) < η := lt_min zero_lt_one (div_pos hε hM2)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η ≤ ε / (M + 2) := by rw [hη]; exact min_le_right _ _
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendstoUniformlyOn_iff.mp h η hη0)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tailProd_of_summable_on hv hwb) η hη0)
    filter_upwards [eventually_gt_atTop (max N₁ N₂)] with N hN z hz
    have h1 : ‖F N z - f z‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₁ N (by omega : N₁ ≤ N) z hz
    have h2 : ‖tailProd w N z - 1‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₂ N (by omega : N₂ ≤ N) z hz
    have h3 : ‖tailProd w N z‖ < η + 1 := by
      have h4 : ‖tailProd w N z‖ ≤ ‖tailProd w N z - 1‖ + ‖(1 : ℂ)‖ := by
        calc ‖tailProd w N z‖
            = ‖(tailProd w N z - 1) + (1 : ℂ)‖ := by rw [sub_add_cancel]
          _ ≤ ‖tailProd w N z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      rw [norm_one] at h4
      linarith
    have hcalc : ‖F N z * tailProd w N z - f z‖ < ε := calc
      ‖F N z * tailProd w N z - f z‖
        = ‖(F N z - f z) * tailProd w N z + f z * (tailProd w N z - 1)‖ := by
          congr 1
          ring
      _ ≤ ‖F N z - f z‖ * ‖tailProd w N z‖ + ‖f z‖ * ‖tailProd w N z - 1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ < η * (η + 1) + ‖f z‖ * η := by
        refine add_lt_add_of_lt_of_le ?_ ?_
        · exact (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left h3 hη0)
        · exact mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      _ ≤ η * 2 + M * η := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (by linarith : η + 1 ≤ 2) (le_of_lt hη0)
        · exact mul_le_mul_of_nonneg_right (hM z hz) (le_of_lt hη0)
      _ = η * (M + 2) := by ring
      _ ≤ ε := by
        refine (mul_le_mul_of_nonneg_right hη2 (le_of_lt hM2)).trans ?_
        exact (div_mul_cancel₀ ε hM2.ne').le
    simpa [dist_eq_norm, norm_sub_rev] using hcalc

/-- **The quotient of two uniformly convergent sequences of functions**: if `P` and `Q` converge
uniformly on the compact set `K` to `p` and `q`, and `q` does not vanish on `K`, then `P / Q`
converges uniformly to `p / q` on `K`.  This is the `ε`-argument which replaces the nonexistent
multiplicative version of `TendstoUniformlyOn.div`. -/
theorem tendstoUniformlyOn_div {P Q : ℕ → ℂ → ℂ} {p q : ℂ → ℂ} (hK : IsCompact K)
    (hP : TendstoUniformlyOn P p atTop K) (hQ : TendstoUniformlyOn Q q atTop K)
    (hp : ContinuousOn p K) (hq : ContinuousOn q K) (h0 : ∀ z ∈ K, q z ≠ 0) :
    TendstoUniformlyOn (fun N z ↦ P N z / Q N z) (fun z ↦ p z / q z) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hK₀
  · exact tendstoUniformlyOn_empty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hK₀ hq.norm
    set δ : ℝ := ‖q x₀‖ with hδ
    have hδ0 : (0 : ℝ) < δ := by rw [hδ]; exact norm_pos_iff.mpr (h0 x₀ hx₀)
    have hδz : ∀ z ∈ K, δ ≤ ‖q z‖ := fun z hz ↦ isMinOn_iff.mp hmin z hz
    obtain ⟨C₁, hC₁⟩ := IsCompact.exists_forall_norm_le hK hp
    obtain ⟨C₂, hC₂⟩ := IsCompact.exists_forall_norm_le hK hq
    have hC10 : (0 : ℝ) ≤ C₁ := (norm_nonneg (p x₀)).trans (hC₁ x₀ hx₀)
    set M : ℝ := max C₁ C₂ + 1 with hMdef
    have hM0 : (0 : ℝ) < M := by
      rw [hMdef]
      linarith [le_max_left C₁ C₂, hC10]
    have hMp : ∀ z ∈ K, ‖p z‖ < M := by
      intro z hz
      rw [hMdef]
      exact ((hC₁ z hz).trans (le_max_left _ _)).trans_lt (by linarith)
    have hMq : ∀ z ∈ K, ‖q z‖ < M := by
      intro z hz
      rw [hMdef]
      exact ((hC₂ z hz).trans (le_max_right _ _)).trans_lt (by linarith)
    refine tendstoUniformlyOn_iff.mpr (fun ε hε ↦ ?_)
    set η : ℝ := min (δ / 2) (ε * δ * δ / (4 * M)) with hη
    have hM4 : (0 : ℝ) < 4 * M := mul_pos (by norm_num : (0 : ℝ) < 4) hM0
    have hη0 : (0 : ℝ) < η :=
      lt_min (half_pos hδ0) (div_pos (mul_pos (mul_pos hε hδ0) hδ0) hM4)
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ ε * δ * δ / (4 * M) := by rw [hη]; exact min_le_right _ _
    have hηM : η * (4 * M) ≤ ε * δ * δ := by
      refine (mul_le_mul_of_nonneg_right hη2 (le_of_lt hM4)).trans
        (le_of_eq (div_mul_cancel₀ _ hM4.ne'))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendstoUniformlyOn_iff.mp hP η hη0)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (tendstoUniformlyOn_iff.mp hQ η hη0)
    filter_upwards [eventually_gt_atTop (max N₁ N₂)] with N hN z hz
    have h1 : ‖P N z - p z‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₁ N (by omega : N₁ ≤ N) z hz
    have h2 : ‖Q N z - q z‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₂ N (by omega : N₂ ≤ N) z hz
    have h3 : ‖q z‖ ≤ ‖Q N z‖ + ‖Q N z - q z‖ := by
      have h4 : Q N z - (Q N z - q z) = q z := by abel
      have h5 : ‖Q N z - (Q N z - q z)‖ ≤ ‖Q N z‖ + ‖Q N z - q z‖ := norm_sub_le _ _
      rwa [h4] at h5
    have h5 : δ / 2 ≤ ‖Q N z‖ := by linarith [h3, h2, hδz z hz, hη1]
    have hQ0 : Q N z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ0) h5)
    have hqp : (0 : ℝ) < ‖q z‖ := norm_pos_iff.mpr (h0 z hz)
    have hQp : (0 : ℝ) < ‖Q N z‖ := norm_pos_iff.mpr hQ0
    have hd : (0 : ℝ) < ‖Q N z‖ * ‖q z‖ := mul_pos hQp hqp
    have hden : (0 : ℝ) < δ / 2 * δ := by positivity
    have h6 : δ / 2 * δ ≤ ‖Q N z‖ * ‖q z‖ :=
      (mul_le_mul_of_nonneg_right h5 (le_of_lt hδ0)).trans
        (mul_le_mul_of_nonneg_left (hδz z hz) (norm_nonneg _))
    have h7a : ‖P N z - p z‖ * ‖q z‖ < η * M := by
      calc ‖P N z - p z‖ * ‖q z‖
          ≤ η * ‖q z‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
        _ < η * M := mul_lt_mul_of_pos_left (hMq z hz) hη0
    have h7b : ‖p z‖ * ‖Q N z - q z‖ ≤ M * η := by
      calc ‖p z‖ * ‖Q N z - q z‖
          ≤ ‖p z‖ * η := mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
        _ ≤ M * η := mul_le_mul_of_nonneg_right (hMp z hz).le (le_of_lt hη0)
    have h7 : ‖P N z - p z‖ * ‖q z‖ + ‖p z‖ * ‖Q N z - q z‖ < η * M + M * η :=
      add_lt_add_of_lt_of_le h7a h7b
    have h8 : (0 : ℝ) ≤ η * M + M * η := by positivity
    have hcalc : ‖P N z / Q N z - p z / q z‖ < ε := calc
      ‖P N z / Q N z - p z / q z‖
        = ‖(P N z * q z - p z * Q N z) / (Q N z * q z)‖ := by field_simp [hQ0, h0 z hz]
      _ = ‖P N z * q z - p z * Q N z‖ / (‖Q N z‖ * ‖q z‖) := by rw [norm_div, norm_mul]
      _ ≤ (‖P N z - p z‖ * ‖q z‖ + ‖p z‖ * ‖Q N z - q z‖) / (‖Q N z‖ * ‖q z‖) := by
        refine (div_le_div_iff₀ hd hd).mpr (mul_le_mul_of_nonneg_right ?_ (le_of_lt hd))
        have h9 : P N z * q z - p z * Q N z
            = (P N z - p z) * q z - p z * (Q N z - q z) := by ring
        rw [h9]
        exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ < (η * M + M * η) / (δ / 2 * δ) := by
        refine lt_of_lt_of_le
          ((div_lt_div_iff₀ hd hd).mpr (mul_lt_mul_of_pos_right h7 hd))
          ((div_le_div_iff₀ hd hden).mpr (mul_le_mul_of_nonneg_left h6 h8))
      _ ≤ ε := by
        have h9 : η * M + M * η = 2 * (η * M) := by ring
        have h10 : δ / 2 * δ = δ * δ / 2 := by ring
        rw [h9, h10]
        refine (div_le_iff₀ (by positivity : (0 : ℝ) < δ * δ / 2)).mpr ?_
        have h11 : 2 * (η * M) = η * (4 * M) / 2 := by field_simp; ring
        have h12 : ε * (δ * δ / 2) = ε * δ * δ / 2 := by ring
        rw [h11, h12]
        exact (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).mpr
          (mul_le_mul_of_nonneg_right hηM (by norm_num : (0 : ℝ) ≤ 2))
    simpa [dist_eq_norm, norm_sub_rev] using hcalc

/-! ### The Leibniz identity -/

/-- The partial product `Conway.prodFun w (N + 1)` is the previous one times its last factor. -/
theorem prodFun_succ (N : ℕ) :
    prodFun w (N + 1) = prodFun w N * (fun z ↦ (1 : ℂ) + w N z) := by
  ext z
  rw [Pi.mul_apply]
  unfold prodFun
  rw [Finset.prod_range_succ]

/-- The partial products of a product of functions which are differentiable at `z` are
differentiable at `z`. -/
theorem differentiableAt_prodFun (N : ℕ) {z : ℂ} (h : ∀ n, DifferentiableAt ℂ (w n) z) :
    DifferentiableAt ℂ (prodFun w N) z := by
  induction N with
  | zero => exact differentiableAt_const _
  | succ N ih =>
      rw [prodFun_succ]
      exact ih.mul (DifferentiableAt.add (differentiableAt_const _) (h N))

/-- **The Leibniz identity for Conway VII.5 Ex. 10 (a)**: the derivative of the `N`-th partial
product, multiplied by the tail of the product, is the `N`-th partial sum of the series of the
exercise. -/
theorem sum_deriv_smul_delProd_eq {z : ℂ} (hw : Summable fun k ↦ ‖w k z‖)
    (hd : ∀ n, DifferentiableAt ℂ (w n) z) (N : ℕ) :
    (∑ k ∈ Finset.range N, deriv (w k) z • delProd w k z) =
      deriv (prodFun w N) z * tailProd w N z := by
  induction N with
  | zero =>
      rw [Finset.sum_range_zero]
      have h1 : prodFun w 0 = fun _ ↦ (1 : ℂ) := by
        ext z
        unfold prodFun
        simp
      rw [h1, deriv_const, zero_mul]
  | succ N ih =>
      have hP : DifferentiableAt ℂ (prodFun w N) z := differentiableAt_prodFun N hd
      have hg : DifferentiableAt ℂ (fun x ↦ (1 : ℂ) + w N x) z :=
        DifferentiableAt.add (differentiableAt_const _) (hd N)
      have h1 : tailProd w N z = (1 + w N z) * tailProd w (N + 1) z :=
        tailProd_eq_one_add_mul N hw
      have h2 : deriv (prodFun w (N + 1)) z =
          deriv (prodFun w N) z * (1 + w N z) + prodFun w N z * deriv (w N) z := by
        rw [prodFun_succ N, deriv_mul (c := prodFun w N) (d := fun x ↦ (1 : ℂ) + w N x) hP hg,
          deriv_const_add]
      rw [Finset.sum_range_succ, ih, h1, h2, smul_eq_mul]
      unfold delProd
      ring

/-! ### Part (a) -/

/-- **Conway VII.5, exercise 10 (a)**: the series `∑ k, deriv (w k) • delProd w k` of the
derivatives of the factors times the product with that factor removed converges locally uniformly
on `G` to the derivative of the product. -/
theorem ex75_ex10_a {G : Set ℂ} (hG : IsOpen G) (hw : HypProd G w)
    (hd : ∀ n, DifferentiableOn ℂ (w n) G) :
    TendstoLocallyUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, deriv (w k) z • delProd w k z)
      (deriv (prodFunLimit w)) atTop G := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mpr fun K hKU hK ↦ ?_
  obtain ⟨_, hv, hwb⟩ := hw K hK hKU
  have h1 : TendstoUniformlyOn (fun N z ↦ deriv (prodFun w N) z) (deriv (prodFunLimit w)) atTop K :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mp
      (tendstoLocallyUniformlyOn_deriv_prodFun hG hw hd)) K hKU hK
  have h2 : ContinuousOn (deriv (prodFunLimit w)) K :=
    (((differentiableOn_prodFunLimit_of_hypProd hG hw hd).deriv hG).continuousOn).mono hKU
  have h3 := tendstoUniformlyOn_mul_tailProd hv hwb hK h2 h1
  refine h3.congr (eventually_atTop.2 ⟨0, fun N _ z hz ↦ ?_⟩)
  exact (sum_deriv_smul_delProd_eq (summable_hypProd hw z (hKU hz))
    (fun n ↦ (hd n).differentiableAt (hG.mem_nhds (hKU hz))) N).symm

/-! ### Part (b) -/

/-- The partial product `Conway.prodFun w (N + 1)` evaluated at a point (the pointwise form of
`Conway.prodFun_succ`). -/
theorem prodFun_succ_apply (N : ℕ) (z : ℂ) :
    prodFun w (N + 1) z = prodFun w N z * (1 + w N z) := by
  rw [prodFun_succ, Pi.mul_apply]

/-- A factor of a convergent product which vanishes makes the product vanish: this is the direction
of Conway VII.5 Ex. 10 (b) which says that the logarithmic derivative of the product is defined
wherever the product is. -/
theorem prodFunLimit_eq_zero_of_one_add_w_eq_zero {z : ℂ} (hw : Summable fun k ↦ ‖w k z‖)
    {k : ℕ} (h : 1 + w k z = 0) : prodFunLimit w z = 0 := by
  have h2 : prodFun w (k + 1) z = 0 := by
    rw [prodFun]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) ?_
    exact h
  rw [prodFunLimit_eq_prod_mul_prodFunLimit (k + 1) hw, h2, zero_mul]

/-- The logarithmic derivative of a partial product is the sum of the logarithmic derivatives of
its factors (Conway VII.5 Ex. 10 (b)). -/
theorem div_deriv_prodFun_eq_sum {z : ℂ} (hd : ∀ n, DifferentiableAt ℂ (w n) z)
    (h0 : ∀ n, 1 + w n z ≠ 0) (N : ℕ) :
    deriv (prodFun w N) z / prodFun w N z = ∑ k ∈ Finset.range N, deriv (w k) z / (1 + w k z) := by
  induction N with
  | zero =>
      have h1 : prodFun w 0 = fun _ ↦ (1 : ℂ) := by
        ext z
        unfold prodFun
        simp
      rw [Finset.sum_range_zero, h1, deriv_const]
      simp
  | succ N ih =>
      have hP : DifferentiableAt ℂ (prodFun w N) z := differentiableAt_prodFun N hd
      have hg : DifferentiableAt ℂ (fun x ↦ (1 : ℂ) + w N x) z :=
        DifferentiableAt.add (differentiableAt_const _) (hd N)
      have hne : prodFun w N z ≠ 0 := by
        rw [prodFun]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h0 i
      have h2 : deriv (prodFun w (N + 1)) z
          = deriv (prodFun w N) z * (1 + w N z) + prodFun w N z * deriv (w N) z := by
        rw [prodFun_succ N, deriv_mul (c := prodFun w N) (d := fun x ↦ (1 : ℂ) + w N x) hP hg,
          deriv_const_add]
      rw [prodFun_succ_apply, h2, Finset.sum_range_succ, ← ih]
      field_simp [hne, h0 N]

/-- **Conway VII.5, exercise 10 (b)**: on the compact subsets of `G` which avoid the zero set of
the product `f = ∏ (1 + w n)`, the logarithmic derivatives of the partial products converge
uniformly to `deriv f / f`. -/
theorem ex75_ex10_b {G : Set ℂ} (hG : IsOpen G) (hw : HypProd G w)
    (hd : ∀ n, DifferentiableOn ℂ (w n) G) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ G)
    (h0 : ∀ z ∈ K, prodFunLimit w z ≠ 0) :
    TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, deriv (w k) z / (1 + w k z))
      (fun z ↦ deriv (prodFunLimit w) z / prodFunLimit w z) atTop K := by
  have h1 : TendstoUniformlyOn (fun N z ↦ prodFun w N z) (prodFunLimit w) atTop K :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mp
      (tendstoLocallyUniformlyOn_prodFun hG hw)) K hKU hK
  have h2 : TendstoUniformlyOn (fun N z ↦ deriv (prodFun w N) z) (deriv (prodFunLimit w)) atTop K :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hG).mp
      (tendstoLocallyUniformlyOn_deriv_prodFun hG hw hd)) K hKU hK
  have hc1 : ContinuousOn (prodFunLimit w) K :=
    ((differentiableOn_prodFunLimit_of_hypProd hG hw hd).continuousOn).mono hKU
  have hc2 : ContinuousOn (deriv (prodFunLimit w)) K :=
    (((differentiableOn_prodFunLimit_of_hypProd hG hw hd).deriv hG).continuousOn).mono hKU
  have h3 : TendstoUniformlyOn (fun N z ↦ deriv (prodFun w N) z / prodFun w N z)
      (fun z ↦ deriv (prodFunLimit w) z / prodFunLimit w z) atTop K :=
    tendstoUniformlyOn_div hK h2 h1 hc2 hc1 h0
  refine h3.congr (eventually_atTop.2 ⟨0, fun N _ z hz ↦ ?_⟩)
  have hdz : ∀ n, DifferentiableAt ℂ (w n) z :=
    fun n ↦ (hd n).differentiableAt (hG.mem_nhds (hKU hz))
  have h0z : ∀ n, 1 + w n z ≠ 0 := fun n hn ↦
    h0 z hz (prodFunLimit_eq_zero_of_one_add_w_eq_zero (summable_hypProd hw z (hKU hz)) hn)
  exact div_deriv_prodFun_eq_sum hdz h0z N

end

end Conway

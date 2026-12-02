/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Conway.Ex75c
public import Conway.Weierstrass

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercises 9 to 13

This file continues the formalization of the exercises of Chapter VII Section 5 started in
`Conway.Ex75`, `Conway.Ex75b` and `Conway.Ex75c`, following the handwritten solution set
(`CA7.pdf`) whose LaTeX version is `pdf/sol75.tex`.

* `Conway.exists_ball_forall_apply_eq`, `Conway.noAccumulationIn_range_of_tendsto_norm`: a
  sequence which approaches the unit circle has no accumulation point in the open unit disc;
* `Conway.ex75_ex9`: a function of `ℋ(𝔻)` which is not the restriction to `𝔻` of any function
  holomorphic on a strictly larger region; its zeros are those of Exercise 4 (c), which approach
  every point of `∂𝔻` (Conway VII.5.9).

Contrary to the handwritten solution, the zeros of Exercise 9 cannot be a sequence dense in `𝔻`:
Theorem 5.15 (here `Conway.weierstrassZeros`) asks for a set with *no accumulation point in* `𝔻`,
which is why `Conway.ex75_ex9` starts from `Conway.ex4cSeq`, whose moduli tend to `1`.
-/

open Set Filter TopologicalSpace Metric
open scoped Topology BigOperators

@[expose] public section

namespace Conway

noncomputable section

/-- For every `N` there is a ball around `z` which contains none of the points `a 0, …, a (N-1)`
except possibly `z` itself: the finite-approximation step of
`Conway.noAccumulationIn_range_of_tendsto_norm`. -/
theorem exists_ball_forall_apply_eq {a : ℕ → ℂ} (N : ℕ) (z : ℂ) :
    ∃ δ > (0 : ℝ), ∀ n < N, a n ∈ ball z δ → a n = z := by
  induction N with
  | zero => exact ⟨1, by norm_num, fun n hn _ ↦ absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    rcases em (a N = z) with h | h
    · exact ⟨δ₁, hδ₁, fun n hn hmem ↦ by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with hn' | hn'
        · rw [hn']
          exact h
        · exact h₁ n hn' hmem⟩
    · refine ⟨min δ₁ (‖a N - z‖ / 2), lt_min hδ₁ (half_pos ?_), fun n hn hmem ↦ ?_⟩
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr h)
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with hn' | hn'
        · rw [← hn'] at hmem
          have h2 : dist (a n) z < ‖a n - z‖ / 2 :=
            (Metric.mem_ball.mp hmem).trans_le (min_le_right _ _)
          rw [dist_eq_norm] at h2
          linarith [norm_nonneg (a n - z)]
        · exact h₁ n hn' (ball_subset_ball (min_le_left _ _) hmem)

/-- A sequence of points whose moduli tend to `1` has a range with no accumulation point in the
open unit disc: the hypothesis of the Weierstrass theorem (Conway VII.5.15) as used by
`Conway.ex75_ex9`. -/
theorem noAccumulationIn_range_of_tendsto_norm {a : ℕ → ℂ}
    (ha : Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 1)) :
    NoAccumulationIn (range a) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  set r : ℝ := (1 - ‖z‖) / 2 with hr
  have hr0 : 0 < r := half_pos (sub_pos.mpr hz1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha r hr0
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_ball_forall_apply_eq (max N 1) z
  refine ⟨min r δ₁, lt_min hr0 hδ₁, fun w hw ↦ ?_⟩
  simp only [mem_inter_iff, mem_range] at hw
  obtain ⟨hw, n, rfl⟩ := hw
  have hn : n < max N 1 := by
    rcases Nat.lt_or_ge n (max N 1) with hlt | hge
    · exact hlt
    · exfalso
      have h2 := hN n (le_trans (le_max_left N 1) hge)
      rw [Real.dist_eq, abs_sub_lt_iff] at h2
      have h4 : dist (a n) z ≥ ‖a n‖ - ‖z‖ := by
        rw [dist_eq_norm]
        exact norm_sub_norm_le _ _
      have h5 : dist (a n) z < r := mem_ball.mp (ball_subset_ball (min_le_left r δ₁) hw)
      linarith [h2.1, h2.2, h4, h5, hr]
  exact h₁ n hn (ball_subset_ball (min_le_right r δ₁) hw)

/-- The moduli `1 - 2^{-n-2}` of the sequence of Conway VII.5 Ex. 4 (c) tend to `1`. -/
theorem tendsto_norm_ex4cSeq (f : ℕ → ℚ) : Tendsto (fun n ↦ ‖ex4cSeq f n‖) atTop (𝓝 1) := by
  have hp : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
    refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp ?_
    exact tendsto_atTop_atTop.mpr (fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have h2 : (fun n ↦ ‖ex4cSeq f n‖) = fun n ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (n + 2) :=
    funext fun n ↦ norm_ex4cSeq f n
  rw [h2]
  simpa using tendsto_const_nhds.sub hp

/-- **Conway VII.5 Ex. 9**: there is an `f ∈ ℋ(𝔻)` which is not the restriction to `𝔻` of any
function holomorphic on a strictly larger region.

*Proof (the handwritten solution, corrected).* The zeros prescribed for `f` must have no
accumulation point *in* `𝔻` — this is the hypothesis of Theorem 5.15, and it rules out the dense
sequence `(ℚ + iℚ) ∩ 𝔻` of the handwritten solution — so one takes `a` to be a sequence approaching
the unit circle whose arguments are dense: the sequence of Exercise 4 (c). Every point of `∂𝔻` is
then a limit point of `a`, which is exactly what the identity theorem needs. With `f ∈ ℋ(𝔻)`
vanishing exactly at the `aₙ`, an extension `F ∈ ℋ(G)` to a region `G` which properly contains `𝔻`
has `‖·‖ '' G` an interval containing `0` and some `‖w‖ ≥ 1`, hence containing `1`: some `b ∈ G`
lies on `∂𝔻`. The zeros `aₙ` of `F` accumulate at `b`, so the identity theorem
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure`) makes `F` identically zero, and hence
`f = 0`, contradicting `f 0 ≠ 0`. -/
theorem ex75_ex9 : ∃ f : ℂ → ℂ, AnalyticOn ℂ f (ball (0 : ℂ) 1) ∧
    ∀ (G : Set ℂ), IsOpen G → IsConnected G → ball (0 : ℂ) 1 ⊆ G →
      (∃ w ∈ G, w ∉ ball (0 : ℂ) 1) →
      ¬∃ F : ℂ → ℂ, AnalyticOn ℂ F G ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = f z := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℚ, Function.Surjective q :=
    countable_iff_exists_surjective.mp inferInstance
  set a : ℕ → ℂ := ex4cSeq q
  have hlt : ∀ n, a n ∈ ball (0 : ℂ) 1 := fun n ↦ by simpa using ex4cSeq_lt_one q n
  have hdense : ∀ z, ‖z‖ = 1 → ∀ ε > 0, ∃ᶠ n in atTop, a n ∈ ball z ε :=
    fun z hz ε hε ↦ ex4cSeq_dense q hq hz hε
  classical
  -- Step 1: Theorem 5.15 applied to the order which is `1` on `range a` and `0` elsewhere
  set ord : ℂ → ℕ := fun z ↦ if z ∈ range a then 1 else 0 with hord
  have hsub0 : {z | 0 < ord z} ⊆ range a := by
    intro z hz
    have h2 : 0 < ord z := hz
    simp only [hord] at h2
    rcases em (z ∈ range a) with h | h
    · exact h
    · rw [ite_eq_right h] at h2
      exact absurd h2 (Nat.not_lt_zero 0)
  obtain ⟨f, hf, hfz, _⟩ := exists_forall_analyticOrderAt isOpen_ball
    (Metric.isConnected_ball zero_lt_one) ord
    (NoAccumulationIn.mono_left
      (noAccumulationIn_range_of_tendsto_norm (tendsto_norm_ex4cSeq q)) hsub0)
  refine ⟨f, hf, ?_⟩
  intro G hG hGc hsub hw hF
  obtain ⟨F, hF, hFeq⟩ := hF
  obtain ⟨w, hw, hwnot⟩ := hw
  have hw1 : (1 : ℝ) ≤ ‖w‖ := by simpa using hwnot
  -- Step 2: since `G` properly contains the disc, it meets the unit circle: the image of the
  -- region `G` under `‖·‖` is a connected set of reals, hence an interval
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ G, ‖b‖ = (1 : ℝ) := by
    have h0 : (0 : ℝ) ∈ (‖·‖ : ℂ → ℝ) '' G :=
      ⟨0, hsub (Metric.mem_ball.mpr (by norm_num : dist (0 : ℂ) 0 < 1)), norm_zero⟩
    have hc : IsConnected ((‖·‖ : ℂ → ℝ) '' G) := hGc.image (‖·‖) continuous_norm.continuousOn
    have hIcc : Set.Icc (0 : ℝ) ‖w‖ ⊆ (‖·‖ : ℂ → ℝ) '' G := hc.Icc_subset h0 ⟨w, hw, rfl⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) ‖w‖ := ⟨by linarith, hw1⟩
    obtain ⟨b, hb, hb1⟩ := hIcc h1
    exact ⟨b, hb, hb1⟩
  -- Step 3: the zeros `a n` of `F` accumulate at `b`, and the identity theorem on the region `G`
  -- makes `F` identically zero
  have hclo : b ∈ closure ({z | F z = 0} \ {b}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, _, hn⟩ := (frequently_atTop.mp (hdense b hb1 ε hε)) 0
    have hFn0 : F (a n) = 0 := by
      rw [hFeq (a n) (hlt n), hfz (a n) (hlt n)]
      simp only [hord, ite_eq_left (Set.mem_range_self n)]
      omega
    refine ⟨a n, ⟨?_, ?_⟩, ?_⟩
    · exact hFn0
    · intro hcon
      have h1n : ‖a n‖ < (1 : ℝ) := by
        have h2 := Metric.mem_ball.mp (hlt n)
        rwa [dist_eq_norm, sub_zero] at h2
      rw [hcon, hb1] at h1n
      exact lt_irrefl _ h1n
    · rw [dist_comm]
      exact Metric.mem_ball.mp hn
  have hEq : EqOn F 0 G :=
    (hG.analyticOn_iff_analyticOnNhd.mp hF).eqOn_zero_of_preconnected_of_mem_closure
      hGc.isPreconnected hb hclo
  -- Step 4: `f 0 ≠ 0`, the contradiction
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := Metric.mem_ball.mpr (by norm_num : dist (0 : ℂ) 0 < 1)
  have h0n : (0 : ℂ) ∉ range a := by
    intro h
    obtain ⟨n, hn⟩ := h
    exact ex4cSeq_ne_zero q n hn
  have hfnz : f (0 : ℂ) ≠ 0 := by
    intro hcon
    have h2 : ord (0 : ℂ) ≠ 0 := (hfz 0 h0).mp hcon
    simp only [hord, ite_eq_right h0n] at h2
    exact h2 rfl
  have hC : f (0 : ℂ) = 0 := by
    rw [← hFeq (0 : ℂ) h0]
    exact hEq (hsub h0)
  exact hfnz hC

end

end Conway

/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VIII.1)
-/

module

public import Conway.Exhaustion

/-!
# Conway *Functions of One Complex Variable I*, VIII.1 Exercise 1 (printed p.201)

Conway's Exercise 1 asks for a proof of Corollary 1.14 (Runge's theorem on an open set,
`Conway.runge_open`, which is stated for a pole set `E` that meets every component of `ℂ∞ − G`)
under the weaker hypothesis that *`closure E`* meets every component of `ℂ∞ − G`; the handwritten
(`CA8.pdf`, p.1, LaTeX version `pdf/sol81.tex`) runs the proof of `Conway.runge_open` with the pole
set of the compact-set case `Conway.runge` taken to be `closure E` instead of `E`, and then trades
every pole of `closure E` for a nearby pole in `E`.

Three steps are needed that the handwritten solution leaves out, and the first two are proved here:

* the pole set that `Conway.runge` sees must be **closed**, because a pole `b ∈ closure E` is not a
  generator of `RatAlgOn E atInfinity K`: `Conway.approximable_invSub_of_mem_closure` moves such a
  pole into `E`, and `Conway.approximable_of_mem_RatAlgOn_closure` (weak Runge, i.e.
  `Approximable.trans`) promotes this from the generators to every member of
  `RatAlgOn (closure E) atInfinity K`.  The estimate needs `dist(b, K) > 0` — that is where the
  disjointness of the pole set from `K` is used — and it also needs the approximating poles
  `a ∈ E` to stay away from `K`;
* the component condition is stated for `closure E`, which is the pole set `Conway.runge` is applied
  to; `Conway.meetsComponents_closure` records that the hypothesis of Conway's printed Corollary
  1.14 — the pole set `E` itself meeting the components — implies it, so that `Conway.ex81_1` really
  is the strengthening of `Conway.runge_open` that the exercise asks for;
* the case `∞ ∉ E` of the exercise is the branch `atInfinity = false` of the boolean parameter, and
  there the hypothesis "the pole set meets the component of `ℂ∞ − G` through `∞`" is exactly
  the extra hypothesis `hinf : atInfinity = true ∨ ¬ BoundedSet Gᶜ` of `Conway.runge_open`.
-/

@[expose] public section

open Set Filter TopologicalSpace Metric
open scoped BigOperators

namespace Conway

noncomputable section

variable {K E : Set ℂ} {atInfinity : Bool}

/-- The generator with a pole `q` is a member of the allowed pole algebra `RatAlgOn E atInfinity K`.
-/
theorem RatAlgOn.mem_of_mem {q : ℂ} (hq : q ∈ E) : invSub q K ∈ RatAlgOn E atInfinity K := by
  cases atInfinity with
  | false => rw [RatAlgOn_eq_false]; exact RatAlg.mem_of_mem hq
  | true => rw [RatAlgOn_eq_true]; exact RatAlgInf.mem_of_mem hq

/-- **Moving a pole into the pole set** (Conway VIII.1 Exercise 1): if the pole `b` lies in the
closure of the pole set `E` and no pole — neither `b` nor a point of `E` — lies on the compact set
`K`, then the generator `z ↦ (z - b)⁻¹` is the uniform limit on `K` of generators
`z ↦ (z - a)⁻¹` with `a ∈ E`.

The estimate is the one the handwritten solution uses, now supplied with the lower bounds it omits:
with `δ := min_{z ∈ K} ‖z - b‖ > 0` and `a ∈ E` chosen with `‖a - b‖ < δ / 2`, one has
`|z - a| ≥ δ / 2` and
`|(z - b)⁻¹ - (z - a)⁻¹| = |a - b| / (|z - b| |z - a|) ≤ 2 |a - b| / δ² → 0`. -/
theorem approximable_invSub_of_mem_closure (hK : IsCompact K) {b : ℂ} (hb : b ∈ closure E)
    (hEK : ∀ a ∈ closure E, ∀ z ∈ K, a ≠ z) :
    Approximable (RatAlgOn E atInfinity K) (invSub b K) := by
  rcases eq_empty_or_nonempty K with hK0 | hK0
  · subst hK0
    intro ε ε0
    exact ⟨0, Subalgebra.zero_mem _, fun z => absurd z.2 (Set.mem_empty_iff_false _).mp⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    IsCompact.exists_isMinOn hK hK0
      ((continuousOn_id.sub continuousOn_const).norm) (f := fun x ↦ ‖x - b‖)
  have hx₀b : (x₀ : ℂ) ≠ b := fun h => hEK b hb x₀ hx₀ h.symm
  have hδ : (0 : ℝ) < ‖x₀ - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀b)
  have hmin' : ∀ x ∈ K, ‖x₀ - b‖ ≤ ‖x - b‖ := fun x hx => hmin hx
  intro ε ε0
  obtain ⟨a, haE, ha⟩ :=
    Metric.mem_closure_iff.mp hb (min (‖x₀ - b‖ / 2) (ε * ‖x₀ - b‖ ^ 2 / 3)) (by positivity)
  rw [dist_eq_norm] at ha
  have ha1 : ‖b - a‖ < ‖x₀ - b‖ / 2 := (lt_min_iff.mp ha).1
  have ha2 : ‖b - a‖ < ε * ‖x₀ - b‖ ^ 2 / 3 := (lt_min_iff.mp ha).2
  refine ⟨invSub a K, RatAlgOn.mem_of_mem haE, fun z ↦ ?_⟩
  have hz : (z : ℂ) ∈ K := z.2
  have h4 : (z : ℂ) - b ≠ 0 := fun h => hEK b hb z hz (sub_eq_zero.mp h).symm
  have h5 : (z : ℂ) - a ≠ 0 := fun h => hEK a (subset_closure haE) z hz (sub_eq_zero.mp h).symm
  have h1 : ‖x₀ - b‖ / 2 ≤ ‖(z : ℂ) - a‖ := by
    have h2 : (z - b) - (a - b) = z - a := by abel
    have := norm_sub_norm_le ((z : ℂ) - b) (a - b)
    have h3 : ‖(z : ℂ) - b‖ - ‖a - b‖ ≤ ‖(z : ℂ) - a‖ := by rwa [h2] at this
    linarith [hmin' _ hz, ha1, norm_sub_rev a b]
  have h3 : ((z : ℂ) - b)⁻¹ - ((z : ℂ) - a)⁻¹ = (b - a) / ((z - b) * (z - a)) := by
    field_simp
    abel
  have h6 : ‖x₀ - b‖ * (‖x₀ - b‖ / 2) ≤ ‖(z : ℂ) - b‖ * ‖(z : ℂ) - a‖ :=
    mul_le_mul (hmin' _ hz) h1 (by positivity) (by positivity)
  have h7 : ‖((z : ℂ) - b)⁻¹ - ((z : ℂ) - a)⁻¹‖ ≤ ‖b - a‖ / (‖x₀ - b‖ ^ 2 / 2) := by
    rw [h3, norm_div, norm_mul]
    refine div_le_div₀ (norm_nonneg _) le_rfl (by positivity) ?_
    have key : ‖x₀ - b‖ * (‖x₀ - b‖ / 2) = ‖x₀ - b‖ ^ 2 / 2 := by ring
    rwa [← key]
  have h8 : ‖b - a‖ / (‖x₀ - b‖ ^ 2 / 2) < ε := by
    refine (div_lt_iff₀ (by positivity)).mpr ?_
    nlinarith [sq_nonneg (‖x₀ - b‖ : ℝ)]
  simpa only [invSub] using lt_of_le_of_lt h7 h8

/-- **The pole set may be closed** (Conway VIII.1 Exercise 1): every rational function on `K` whose
poles lie in `closure E ∪ {∞ if atInfinity}` is a uniform limit on `K` of rational functions whose
poles lie in `E ∪ {∞ if atInfinity}`.  This is the step the handwritten solution only sketches: by
the pole-moving lemma `Conway.approximable_invSub_of_mem_closure` the *generators* of
`RatAlgOn (closure E) atInfinity K` are approximable, and because the functions that can be
approximated form a subalgebra (`Conway.approximableSubalgebra`, which is where weak Runge enters)
the same holds for every member of that algebra. -/
theorem approximable_of_mem_RatAlgOn_closure (hK : IsCompact K)
    (hE : ∀ a ∈ closure E, ∀ z ∈ K, a ≠ z) {f : ↥K → ℂ}
    (hf : f ∈ RatAlgOn (closure E) atInfinity K) :
    Approximable (RatAlgOn E atInfinity K) f := by
  have hB : RatAlgOn E atInfinity K ≤ BoundedAlg K :=
    RatAlgOn.le_boundedAlg hK fun a ha hz => hE a (subset_closure ha) _ hz rfl
  have hgen (a : ℂ) (ha : a ∈ closure E) :
      Approximable (RatAlgOn E atInfinity K) (invSub a K) :=
    approximable_invSub_of_mem_closure hK ha hE
  cases atInfinity
  · rw [RatAlgOn_eq_false] at hB hgen hf ⊢
    refine ((Algebra.adjoin_le_iff (S := approximableSubalgebra (RatAlg E K) hB)).mpr
      (Set.image_subset_iff.mpr fun a ha => hgen a ha)) hf
  · rw [RatAlgOn_eq_true] at hB hgen hf ⊢
    refine ((Algebra.adjoin_le_iff (S := approximableSubalgebra (RatAlgInf E K) hB)).mpr
      (Set.union_subset_iff.mpr ⟨Set.image_subset_iff.mpr fun a ha => hgen a ha,
        Set.singleton_subset_iff.mpr (approximable_of_mem _ RatAlgInf.coord_mem)⟩)) hf

/-- The component condition for a pole set passes to its closure: a component that meets the pole
set meets its closure. -/
theorem meetsComponents_closure (hE : MeetsComponents K E atInfinity) :
    MeetsComponents K (closure E) atInfinity := by
  intro w hw
  cases hE w hw with
  | inl h =>
      obtain ⟨z, hz1, hzE⟩ := h
      exact .inl ⟨z, hz1, subset_closure hzE⟩
  | inr h => exact .inr h

/-- **Runge's theorem on an open set, pole set moved off the closure of the components**
(the closure-form of Conway VIII.1 Exercise 1, printed p.201): if `G ⊆ ℂ` is open and *`closure E`*
meets each component of `ℂ∞ − G`, then every function holomorphic on `G` is the limit, uniformly on
compact subsets of `G`, of a sequence of rational functions whose poles lie only in
`E ∪ {∞ if atInfinity}`.  This is the statement whose proof the handwritten solution gives: it is
`Conway.runge_open` run with the *closed* pole set `closure E`, followed by
`Conway.approximable_of_mem_RatAlgOn_closure`, which is the pole-moving argument of that solution in
subalgebra form.  `Conway.ex81_1`, the exercise as printed, is the special case
`Conway.meetsComponents_closure` of the component condition. -/
theorem ex81_1_closure (hG : IsOpen G) (hEG : ∀ a ∈ E, a ∉ G)
    (hinf : atInfinity = true ∨ ¬BoundedSet Gᶜ)
    (hE : MeetsComponents G (closure E) atInfinity) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f G) :
    ∃ R : ℕ → (ℂ → ℂ), (∀ n, R n ∈ RatFun E atInfinity) ∧
      ∀ Ks, IsCompact Ks → Ks ⊆ G → TendstoUniformOn Ks (fun n z ↦ R n z) fun z ↦ f z := by
  have hEc : closure E ⊆ Gᶜ := closure_minimal hEG (isClosed_compl_iff.mpr hG)
  have h1 : ∀ n : ℕ, ∃ g : ℂ → ℂ, g ∈ RatFun E atInfinity ∧
      ∀ z : ↥(exh G n), ‖g z - f z‖ < 1 / ((n : ℝ) + 2) := by
    intro n
    have hEK : ∀ a ∈ closure E, ∀ z ∈ exh G n, a ≠ z := fun a ha z hz hza =>
      absurd (hza ▸ hz) (fun h => (hEc ha) (exh_subset_G h))
    set δ : ℝ := 1 / (2 * ((n : ℝ) + 2)) with hδdef
    have hδ0 : (0 : ℝ) < δ := by
      rw [hδdef]
      positivity
    obtain ⟨x, hx, hx'⟩ :=
      runge' (E := closure E) (isCompact_exh n) isOpen_interior (exh_subset_interior_succ n)
        (fun a ha hxa => hEK a ha _ hxa rfl)
        (meetsComponents_exh (n := n) hinf hE) f
        (hf.mono (interior_subset.trans exh_subset_G)) δ hδ0
    obtain ⟨y, hy, hy'⟩ := approximable_of_mem_RatAlgOn_closure (isCompact_exh n) hEK hx δ hδ0
    obtain ⟨g, hg, hgz⟩ := exists_ratFun_of_mem_RatAlgOn hy
    refine ⟨g, hg, fun z ↦ ?_⟩
    rw [hgz z]
    have h2 : ‖y z - f z‖ ≤ ‖y z - x z‖ + ‖x z - f z‖ := by
      rw [show y z - f z = (y z - x z) + (x z - f z) by abel]
      exact norm_add_le _ _
    have h3 : ‖y z - x z‖ < δ := lt_of_eq_of_lt (norm_sub_rev _ _) (hy' z)
    have h4 : ‖x z - f z‖ < δ := lt_of_eq_of_lt (norm_sub_rev _ _) (hx' z)
    have h5 : δ + δ = 1 / ((n : ℝ) + 2) := by
      rw [hδdef]
      field_simp
      norm_num
    rw [← h5]
    exact lt_of_le_of_lt h2 (add_lt_add h3 h4)
  choose R hRmem hRapp using h1
  refine ⟨R, hRmem, fun Ks hKs hKGs ↦ ?_⟩
  intro ε ε0
  obtain ⟨m, hm⟩ := exists_interior_exh_subset hG hKs hKGs
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ε ε0
  refine ⟨max m N, fun n hn z ↦ lt_of_lt_of_le (hRapp n ⟨(z : ℂ),
    exh_mono (le_trans (Nat.le_max_left m N) hn) (interior_subset (hm z.2))⟩)
    (le_of_lt (hN n (Nat.max_le.mp hn).2))⟩

/-- **Conway VIII.1 Exercise 1** (printed p.201): "Prove Corollary 1.14 if it is only assumed that
`E⁻` meets each component of `ℂ∞ − G`."  Conway's Corollary 1.14 (`Conway.runge_open`) is the case in
which the pole set `E` itself meets each component of `ℂ∞ − G`; the exercise asks for the conclusion
under the weaker hypothesis that the *closure* of the pole set meets them, which is
`Conway.ex81_1_closure`.  Printed as stated (with `E` meeting the components), the exercise is
therefore the following one-liner — the strengthening is where the work of the handwritten solution
goes, and `LaTeX`-version: `pdf/sol81.tex`, Exercise 1. -/
theorem ex81_1 (hG : IsOpen G) (hEG : ∀ a ∈ E, a ∉ G)
    (hinf : atInfinity = true ∨ ¬BoundedSet Gᶜ)
    (hE : MeetsComponents G E atInfinity) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f G) :
    ∃ R : ℕ → (ℂ → ℂ), (∀ n, R n ∈ RatFun E atInfinity) ∧
      ∀ Ks, IsCompact Ks → Ks ⊆ G → TendstoUniformOn Ks (fun n z ↦ R n z) fun z ↦ f z :=
  ex81_1_closure hG hEG hinf (meetsComponents_closure hE) f hf

end
end Conway

/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Conway.Main
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The Weierstrass factorization theorem (Conway, VII Theorem 5.15)

Conway's Exercises VII.5.3, 5.9, 5.11(b) and 5.13 all start from the same input: Theorem 5.15,
which prescribes the zeros of an analytic function on a region.

**Theorem (Weierstrass).** *Let `G` be a region and let `a₁, a₂, …` be a sequence of points of `G`
which has no accumulation point in `G`. Then there is an `f ∈ ℋ(G)` whose zeros are precisely the
`aₖ`, counted with their multiplicities.*

Mathlib proves the *isolated-zeros* half of this story (`analyticOrderAt`, `ENat`, the identity
theorem, `Analysis/Analytic/Order.lean`) but it does not construct analytic functions with
prescribed zeros: the Mittag-Leffler and Weierstrass existence theorems are absent, and both are
usually obtained from Runge approximation with a delicate convergence-acceleration argument.  This
file therefore takes Theorem 5.15 as an axiom, `Conway.weierstrassZeros`, in exactly the form the
exercises use it: the prescribed multiplicities are a function `ord : ℂ → ℕ`, the hypothesis is
that its support has no accumulation point in `G` (the repository's own
`Conway.NoAccumulationIn`, defined in `Conway/Main.lean`), and the conclusion identifies the
vanishing order of the function produced, `analyticOrderAt f z`, with `ord z` at every point of `G`.

Compare the two other axioms of the project, `exists_poleChain_of_sameComponent`
(`Conway/PolePushing.lean`) and `enhancedSeparationLemma` (`Conway/Separation.lean`), which are the
topological inputs to Runge's theorem; the Cousin–Mittag-Leffler theorem
(`Conway.exists_cousin_solution`, `Conway/Main.lean`) is derived from those.

Besides the axiom this file proves the two facts about `NoAccumulationIn` that the exercises need:
unions of two discrete sets are discrete (`NoAccumulationIn.union`), and a non-zero analytic
function on a region has discrete zero set (`Conway.noAccumulationIn_zeroSet`), which is the
identity theorem in the form used by `weierstrassZeros`.

The last section proves the other ingredient the exercises need and which Mathlib also lacks: a
function `f ∈ ℋ(G)` whose vanishing order dominates that of `d` is divisible by `d` in `ℋ(G)`
(`Conway.exists_analyticOn_mul`).  Unlike the local statement, where the normal form of
`AnalyticAt.analyticOrderAt_eq_natCast` divides (`Conway.div_germ`), the global statement needs the
local quotients to be glued, and that uses the identity theorem once more
(`Conway.div_germ_unique`).
-/

open Set Filter
open scoped Topology

@[expose] public section

namespace Conway

variable {G : Set ℂ}

/-- **Weierstrass factorization theorem** (Conway, *Functions of One Complex Variable I*,
Theorem 5.15, p.169): on a region `G` there is an analytic function whose vanishing order at each
point of `G` is the prescribed function `ord : ℂ → ℕ`, provided the set where `ord` is positive has
no accumulation point in `G`.

This is the only input to the exercises of Conway VII.5 that is not available in Mathlib; see the
module docstring of this file.  `analyticOrderAt f z` (`Mathlib/Analysis/Analytic/Order.lean`) is
`⊤` exactly when `f` vanishes identically near `z`, so the conclusion forces `f` to be non-zero on
every component of `G`, and it says in particular that `f z = 0 ↔ 0 < ord z` for `z ∈ G`
(`Conway.exists_forall_analyticOrderAt`). -/
axiom weierstrassZeros (hG : IsOpen G) (hGc : IsConnected G) (ord : ℂ → ℕ)
    (hord : NoAccumulationIn {z | 0 < ord z} G) :
    ∃ f : ℂ → ℂ, AnalyticOn ℂ f G ∧ ∀ z ∈ G, analyticOrderAt f z = (ord z : ℕ∞)

/-- The function produced by `weierstrassZeros`, stated with its zero set made explicit. -/
theorem exists_forall_analyticOrderAt (hG : IsOpen G) (hGc : IsConnected G) (ord : ℂ → ℕ)
    (hord : NoAccumulationIn {z | 0 < ord z} G) :
    ∃ f : ℂ → ℂ, AnalyticOn ℂ f G ∧ (∀ z ∈ G, f z = 0 ↔ ord z ≠ 0) ∧
      (∀ z ∈ G, analyticOrderAt f z = (ord z : ℕ∞)) := by
  obtain ⟨f, hf, hordf⟩ := weierstrassZeros hG hGc ord hord
  refine ⟨f, hf, ?_, hordf⟩
  intro z hz
  have haz : AnalyticAt ℂ f z := (hG.analyticOn_iff_analyticOnNhd.mp hf) z hz
  rw [← haz.analyticOrderAt_ne_zero, hordf z hz]
  simp

/-- Two sets with no accumulation point in `G` have a union with no accumulation point in `G`. -/
theorem NoAccumulationIn.union {P Q : Set ℂ} (hP : NoAccumulationIn P G)
    (hQ : NoAccumulationIn Q G) : NoAccumulationIn (P ∪ Q) G := by
  intro z hz
  obtain ⟨δ₁, hδ₁, h₁⟩ := hP z hz
  obtain ⟨δ₂, hδ₂, h₂⟩ := hQ z hz
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
  rcases hw with ⟨hball, hPw | hQw⟩
  · exact h₁ ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hball (min_le_left _ _)), hPw⟩
  · exact h₂ ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hball (min_le_right _ _)), hQw⟩

/-- Taking a subset of the polar set: `NoAccumulationIn` is monotone in the first argument. -/
theorem NoAccumulationIn.mono_left {P Q G : Set ℂ} (hP : NoAccumulationIn P G) (hQ : Q ⊆ P) :
    NoAccumulationIn Q G :=
  fun z hz ↦ let ⟨δ, δ0, hδ⟩ := hP z hz; ⟨δ, δ0, (inter_subset_inter_right _ hQ).trans hδ⟩

/-- **The identity theorem, in the form `analyticOrderAt f z ≠ ⊤`.** An analytic function on a
region which is not identically zero has finite vanishing order at every point of the region:
`analyticOrderAt f z = ⊤` means "`f` vanishes on a neighbourhood of `z`"
(`analyticOrderAt_eq_top`), and by the identity theorem
(`AnalyticOnNhd.exists_analyticOrderAt_ne_top_iff_forall`) this happens at one point of a region
exactly when it happens at every point, i.e. exactly when `f` vanishes identically. -/
theorem analyticOrderAt_ne_top (hG : IsOpen G) (hGc : IsConnected G) {f : ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) (hfnz : ∃ z ∈ G, f z ≠ 0) : ∀ z ∈ G, analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨y, hy, hyf⟩ := hfnz
  have hNhd : AnalyticOnNhd ℂ f G := hG.analyticOn_iff_analyticOnNhd.mp hf
  have hall : ∃ u : G, analyticOrderAt f u ≠ ⊤ := by
    refine ⟨⟨y, hy⟩, fun htop ↦ absurd ?_ hyf⟩
    refine Filter.Eventually.self_of_nhds (p := fun w => f w = 0) ?_
    exact analyticOrderAt_eq_top.mp htop
  exact fun z hz ↦ (hNhd.exists_analyticOrderAt_ne_top_iff_forall hGc).mp hall ⟨z, hz⟩

/-- **The local form of the identity theorem.** If `f` is analytic near every point of `G` and does
not vanish identically near any of them, then the zeros of `f` have no accumulation point *in* `G`:
around every point of `G` there is a ball in which `z` is the only zero of `f`.  The zeros off `G`
are isolated too, because `f` is analytic in a whole neighbourhood of `G`, which is why `G` does not
intersect the zero set below.  This is `AnalyticAt.analyticOrderAt_eq_natCast`, the local normal
form `f w = (w - z)ⁿ • g w` with `g` analytic and `g z ≠ 0`. -/
theorem noAccumulationIn_zeroSet_of_analyticOrderAt {f : ℂ → ℂ} {G : Set ℂ}
    (hNhd : AnalyticOnNhd ℂ f G) (hfnt : ∀ z ∈ G, analyticOrderAt f z ≠ ⊤) :
    NoAccumulationIn (f ⁻¹' {0}) G := by
  intro z hz
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfnt z hz)
  obtain ⟨g, hgz, hgz0, hEv⟩ := (hNhd z hz).analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff_ball.mp hEv
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hgz.continuousAt.eventually_ne hgz0)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw ↦ ?_⟩
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_preimage, Set.mem_singleton_iff] at hw ⊢
  obtain ⟨hball, hwf⟩ := hw
  have h2 : (w - z) ^ n • g w = 0 := by
    rw [← h₁ w (Metric.mem_ball.mpr (lt_of_lt_of_le hball (min_le_left _ _)))]
    exact hwf
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · rw [hn0, pow_zero, one_smul] at h2
    exact absurd h2 (h₂ w (Metric.mem_ball.mpr (lt_of_lt_of_le hball (min_le_right _ _))))
  · rcases smul_eq_zero.mp h2 with h3 | h4
    · exact eq_of_sub_eq_zero (eq_zero_of_pow_eq_zero h3)
    · exact absurd h4 (h₂ w (Metric.mem_ball.mpr (lt_of_lt_of_le hball (min_le_right _ _))))

/-- **The identity theorem, in the form used by `weierstrassZeros`.** If `f` is analytic on the
region `G` and does not vanish identically there, then the zero set of `f` *in* `G` has no
accumulation point in `G`.

This is `Conway.noAccumulationIn_zeroSet_of_analyticOrderAt` together with
`Conway.analyticOrderAt_ne_top`, which rules out `f` being locally zero anywhere on the region `G`
once it is locally zero nowhere. -/
theorem noAccumulationIn_zeroSet (hG : IsOpen G) (hGc : IsConnected G) {f : ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) (hfnz : ∃ z ∈ G, f z ≠ 0) :
    NoAccumulationIn (G ∩ f ⁻¹' {0}) G :=
  NoAccumulationIn.mono_left
    (noAccumulationIn_zeroSet_of_analyticOrderAt (hG.analyticOn_iff_analyticOnNhd.mp hf)
      (analyticOrderAt_ne_top hG hGc hf hfnz))
    inter_subset_right

/-! ## Dividing an analytic function by a prescribed factor

The exercises which use `weierstrassZeros` (Conway VII.5.3, 5.11(b)) all need the same textbook
step: if `d` and `f` are analytic on the region `G` and `d` vanishes to no higher order than `f`
at every point of `G`, then the quotient `f/d` extends to a function in `ℋ(G)`.

Mathlib formalizes the local normal form of an analytic function at a point
(`AnalyticAt.analyticOrderAt_eq_natCast`) but it has no meromorphic/analytic division theorem for
functions of a complex variable with *several* prescribed zeros, because the local quotients have
to be glued. The three lemmas below do exactly that: `Conway.div_germ` divides two germs,
`Conway.div_germ_unique` shows that a germ of a quotient is unique (the identity theorem), and
`Conway.exists_analyticOn_mul` patches the local quotients on a region into one analytic
function. -/

section Division
variable {z w : ℂ} {f g d u₁ u₂ : ℂ → ℂ} {G : Set ℂ}

/-- An identity that holds near `z` holds at `z`. -/
theorem eventuallyEq_at (h : f =ᶠ[𝓝 z] g) : f z = g z := by
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact hε z (Metric.mem_ball.mpr (by simpa using ε0))

/-- An identity that holds near `z` holds near every point sufficiently close to `z`. This is what
makes the local quotients below into an open condition. -/
theorem eventuallyEq_nhds_ball (h : f =ᶠ[𝓝 z] g) : ∀ᶠ w in 𝓝 z, f =ᶠ[𝓝 w] g := by
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [Metric.ball_mem_nhds z ε0] with w hw
  refine Metric.eventually_nhds_iff_ball.mpr ⟨ε - dist w z, sub_pos.mpr hw, fun y hy ↦ ?_⟩
  refine hε y (lt_of_le_of_lt (dist_triangle y w z) ?_)
  have h2 := Metric.mem_ball.mp hy
  linarith

/-- The algebraic identity behind `Conway.div_germ`: after cancelling the common factor `a ^ k` of
`a ^ k * y` and `a ^ n * x` the remaining factor `a ^ (n - k)` divides `a ^ n * x`. -/
theorem div_alg {a x y : ℂ} (hy : y ≠ 0) (hk : k ≤ n) :
    (a ^ k * y) * (a ^ (n - k) * x * y⁻¹) = a ^ n * x := by
  field_simp [hy]
  rw [mul_assoc, mul_comm x, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

/-- **Division of two germs.** If `f` vanishes to at least the order of `d` at `z`, then
`f/d` is a germ of an analytic function at `z`: this is the local case of
`Conway.exists_analyticOn_mul`.

The quotients of the normal forms `f = (· - z) ^ n • F`, `d = (· - z) ^ k • D` from
`AnalyticAt.analyticOrderAt_eq_natCast` are `(· - z) ^ (n - k) * F * D⁻¹`, analytic because
`D z ≠ 0`. -/
theorem div_germ (hf : AnalyticAt ℂ f z) (hd : AnalyticAt ℂ d z)
    (hdord : analyticOrderAt d z ≠ ⊤) (hord : analyticOrderAt d z ≤ analyticOrderAt f z) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ f =ᶠ[𝓝 z] fun x ↦ d x * u x := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hdord
  rcases Decidable.em (analyticOrderAt f z = ⊤) with htop | hfnt
  · have hfev : f =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := analyticOrderAt_eq_top.mp htop
    refine ⟨fun _ ↦ 0, analyticAt_const, hfev.trans ?_⟩
    exact Filter.Eventually.of_forall fun x ↦ by simp
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfnt
    obtain ⟨F, hF, hF0, hfev⟩ := hf.analyticOrderAt_eq_natCast.mp hn.symm
    obtain ⟨D, hD, hD0, hdev⟩ := hd.analyticOrderAt_eq_natCast.mp hk.symm
    have hk' : k ≤ n := by
      rw [← ENat.natCast_le_natCast, hk, hn]
      exact hord
    refine ⟨fun x ↦ (x - z) ^ (n - k) * F x * (D x)⁻¹, ?_, ?_⟩
    · exact ((analyticAt_id.sub analyticAt_const).pow (n - k)).mul hF |>.mul (hD.inv hD0)
    · filter_upwards [hfev, hdev, hD.continuousAt.eventually_ne hD0] with x hx1 hx2 hx3
      show f x = d x * ((x - z) ^ (n - k) * F x * (D x)⁻¹)
      rw [hx1, hx2]
      simp only [smul_eq_mul]
      exact (div_alg hx3 hk').symm

/-- **A quotient of two germs is unique.** Two analytic germs `u₁`, `u₂` which both divide `f` by
the same non-zero-divisor germ `d` agree near `w`: this is the identity theorem
(`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`) applied to `u₁ - u₂`, in the form
`AnalyticAt.frequently_zero_iff_eventually_zero`. -/
theorem div_germ_unique (hd : AnalyticAt ℂ d w) (hdord : analyticOrderAt d w ≠ ⊤)
    (h₁ : AnalyticAt ℂ u₁ w) (h₂ : AnalyticAt ℂ u₂ w)
    (hf₁ : f =ᶠ[𝓝 w] fun x ↦ d x * u₁ x) (hf₂ : f =ᶠ[𝓝 w] fun x ↦ d x * u₂ x) :
    ∀ᶠ x in 𝓝 w, u₁ x = u₂ x := by
  have hmul : ∀ᶠ x in 𝓝[≠] w, d x * (u₁ x - u₂ x) = 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (by
      have h2 : ∀ᶠ x in 𝓝 w, d x * u₁ x = d x * u₂ x := hf₁.symm.trans hf₂
      filter_upwards [h2] with x hx
      have h3 : d x * u₁ x - d x * u₂ x = 0 := sub_eq_zero.mpr hx
      rwa [← mul_sub] at h3)
  rcases (h₁.sub h₂).eventually_eq_zero_or_eventually_ne_zero with hvev | hv
  · filter_upwards [hvev] with x hx using sub_eq_zero.mp hx
  · rcases hd.eventually_eq_zero_or_eventually_ne_zero with hdz | hdp
    · exact absurd (analyticOrderAt_eq_top.mpr hdz) hdord
    · have h2' : ∀ᶠ x in 𝓝[≠] w, (fun y ↦ u₁ y - u₂ y) x = 0 := by
        filter_upwards [hmul, hdp, hv] with x hx hx' hx''
        exact (mul_eq_zero.mp hx).resolve_left hx'
      have h3 : ∀ᶠ x in 𝓝 w, (fun y ↦ u₁ y - u₂ y) x = 0 :=
        (h₁.sub h₂).frequently_zero_iff_eventually_zero.mp h2'.frequently
      filter_upwards [h3] with x hx using sub_eq_zero.mp hx

/-- **Division on a region (Conway VII.5.3, VII.5.11(b)).** If `d` and `f` are analytic on the open
set `G` and `d` vanishes to no higher order than `f` at every point of `G`, then `f/d` is analytic
on `G`: there is `q ∈ ℋ(G)` with `f = d·q` on `G`.

`Conway.div_germ` supplies a quotient near each point of `G`, `Conway.div_germ_unique` makes any
two of them agree on the overlap of their neighbourhoods, and the remaining patching is a choice
(`Classical.choose`) of one local quotient per point: `q z` is the value at `z` of the quotient
chosen at `z`, which is analytic at `z` because it is eventually equal to it. -/
theorem exists_analyticOn_mul (hG : IsOpen G) (hd : AnalyticOn ℂ d G) (hf : AnalyticOn ℂ f G)
    (hdord : ∀ z ∈ G, analyticOrderAt d z ≠ ⊤)
    (hord : ∀ z ∈ G, analyticOrderAt d z ≤ analyticOrderAt f z) :
    ∃ q : ℂ → ℂ, AnalyticOn ℂ q G ∧ ∀ z ∈ G, f z = d z * q z := by
  have mlocal : ∀ z ∈ G, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ f =ᶠ[𝓝 z] fun x ↦ d x * u x :=
    fun z hz ↦ div_germ (hf.analyticAt (hG.mem_nhds hz)) (hd.analyticAt (hG.mem_nhds hz))
      (hdord z hz) (hord z hz)
  have uniq : ∀ (w : ℂ), w ∈ G → ∀ u₁ u₂ : ℂ → ℂ, AnalyticAt ℂ u₁ w → AnalyticAt ℂ u₂ w →
      f =ᶠ[𝓝 w] (fun x ↦ d x * u₁ x) → f =ᶠ[𝓝 w] (fun x ↦ d x * u₂ x) →
      ∀ᶠ x in 𝓝 w, u₁ x = u₂ x :=
    fun w hw u₁ u₂ h₁ h₂ hf₁ hf₂ ↦ div_germ_unique (hd.analyticAt (hG.mem_nhds hw)) (hdord w hw)
      h₁ h₂ hf₁ hf₂
  have step : ∀ (z : ℂ) (u : ℂ → ℂ), z ∈ G → AnalyticAt ℂ u z →
      f =ᶠ[𝓝 z] (fun x ↦ d x * u x) →
      ∀ᶠ w in 𝓝 z, w ∈ G ∧ AnalyticAt ℂ u w ∧ f =ᶠ[𝓝 w] (fun x ↦ d x * u x) := by
    intro z u hz hu hfev
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp (hG.mem_nhds hz)
    filter_upwards [Metric.ball_mem_nhds z δ0, AnalyticAt.eventually_analyticAt hu,
      eventuallyEq_nhds_ball hfev] with w hwG hw hfevw
    exact ⟨hδ (Metric.mem_ball.mpr hwG), hw, hfevw⟩
  -- choose one local quotient at every point of the plane (`0` away from `G`)
  have key : ∀ z : ℂ, ∃ u : ℂ → ℂ, z ∈ G → (AnalyticAt ℂ u z ∧ f =ᶠ[𝓝 z] fun x ↦ d x * u x) := by
    intro z
    rcases em (z ∈ G) with hz | hz
    · obtain ⟨u, hu⟩ := mlocal z hz
      exact ⟨u, fun h ↦ hu⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hz⟩
  let e : ℂ → (ℂ → ℂ) := fun z ↦ Classical.choose (key z)
  have es : ∀ z, z ∈ G → (AnalyticAt ℂ (e z) z ∧ f =ᶠ[𝓝 z] fun x ↦ d x * e z x) :=
    fun z ↦ Classical.choose_spec (key z)
  -- the diagonal of these quotients is the global quotient
  let q : ℂ → ℂ := fun z ↦ e z z
  have hq : ∀ z ∈ G, AnalyticAt ℂ q z := by
    intro z hz
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ G ∧ AnalyticAt ℂ (e z) w ∧ f =ᶠ[𝓝 w] (fun x ↦ d x * e z x) :=
      step z (e z) hz (es z hz).1 (es z hz).2
    have h2' : ∀ᶠ w in 𝓝 z, q w = e z w := by
      filter_upwards [h1] with w hw
      have hu := uniq w hw.1 (e z) (e w) hw.2.1 (es w hw.1).1 hw.2.2 (es w hw.1).2
      exact show e w w = e z w from (eventuallyEq_at hu).symm
    have h2 : q =ᶠ[𝓝 z] e z := h2'
    exact AnalyticAt.congr (es z hz).1 h2.symm
  refine ⟨q, ?_, ?_⟩
  · exact (hG.analyticOn_iff_analyticOnNhd).mpr fun z hz ↦ hq z hz
  · intro z hz
    exact eventuallyEq_at (es z hz).2

end Division

end Conway

/-
Copyright (c) 2026 MA5217 formalization project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MA5217 formalization project (Conway, Chapter VII §5)
-/

module

public import Conway.Weierstrass
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Conway *Functions of One Complex Variable I*, VII.5, exercise 11

This file formalizes Conway's exercise on the ideals of the algebra `ℋ(G)` of functions analytic on
a region `G`, following the handwritten solution set (`CA7.pdf`) whose LaTeX version is
`pdf/sol75.tex`.  The exercise is an exercise in the *ring* `ℋ(G)`, so the file first introduces the
vocabulary of the question: `Conway.holo` (`ℋ(G)`), `Conway.DividesOn` (`f ∣ g`), `Conway.ZerLe`
(`Zer f ⊂ Zer g`, counting multiplicities), `Conway.IsIdeal`/`IsProperIdeal`/`IsMaximalIdeal`/
`IsPrimeIdeal`, `Conway.vanishingIdeal` (`𝐈(A)`) and `Conway.IsGcdOn`.  The answers are

* `Conway.dividesOn_iff_zerLe`: (a) `f ∣ g ↔ Zer f ⊂ Zer g`;
* `Conway.isGcdOn_iff_zerOrder` and `Conway.exists_isGcdOn`: (b) `f = g.c.d. 𝓥 ↔
  Zer f = Zer 𝓥`, and every set `𝓥 ⊂ ℋ(G)` has a g.c.d.;
* `Conway.isIdeal_vanishingIdeal`, `Conway.mem_vanishingIdeal_of_tendstoUniformlyOn` and
  `Conway.vanishingIdeal_eq_zeroHolo_iff`: (c) `𝐈(A)` is a closed ideal, and it is `{0}` exactly
  when `A` has a limit point in `G`;
* `Conway.isMaximalIdeal_vanishingIdeal_singleton`: (d) `𝐈({a})` is maximal;
* `Conway.isPrimeIdeal_of_isMaximalIdeal`: (e) maximal ideals are prime;
* `Conway.not_isPrimeIdeal_orderTwoIdeal`: (f) `{f ∈ ℋ(G) : ord(f,a) ≥ 2}` is an ideal which is not
  prime.

Three points differ from the handwritten solution.  In (b) the handwriting proves only that
`Zer f = Zer 𝓥` *as sets*, by applying the definition of g.c.d. to `z ↦ z - b`; the multiplicities
need the divisor `z ↦ (z - b) ^ (ord(f,b) + 1)`, which is what the `≥` direction of
`Conway.isGcdOn_iff_zerOrder` does.  In (b) the handwriting also takes `min {ord(g,a) | g ∈ 𝓥}` over
the non-zero `g`, which is empty when `𝓥 = ∅`: `Conway.zerOrder` takes the infimum over all of `𝓥`
(`zerOrder G ∅ a = ⊤`), and `Conway.exists_isGcdOn` treats the all-zero case on its own.  And in (c)
`𝐈(A)` is written
`Conway.vanishingIdeal G A = {f ∈ ℋ(G) | A ∩ G ⊂ f ⁻¹' {0}}`, which does not depend on `A` outside
`G`, where the functions of `ℋ(G)` say nothing (Conway's `𝐈(A)` for `A ⊂ G` is recovered by
intersecting with `G`), and "closed" is the compact-open topology of `ℋ(G)`, i.e. closed under
locally uniform limits (`Conway.mem_vanishingIdeal_of_tendstoUniformlyOn`).

The only input which is not in Mathlib is the Weierstrass factorization theorem
(`Conway.weierstrassZeros`), used in (b) to construct the g.c.d. and in (c) to show that
`𝐈(A) ≠ {0}` when `A` has no limit point in `G`; as in the handwritten solution, everything
else is the identity theorem and the theory of vanishing orders
(`Mathlib/Analysis/Analytic/Order.lean`).
-/

open Set Filter BigOperators ENat
open scoped Topology

noncomputable section

@[expose] public section

namespace Conway

variable {G : Set ℂ}

section Preliminaries

/-- Every neighbourhood of a point of an open set contains a second point of that set: no open set
of `ℂ` is a singleton. -/
theorem IsOpen.exists_ptne (hG : IsOpen G) (z : ℂ) (hz : z ∈ G) : ∃ w ∈ G, w ≠ z := by
  obtain ⟨δ, δ0, hδ⟩ := IsOpen.exists_ball_subset hG z hz
  have hδ2 : ‖(δ / 2 : ℂ)‖ < δ := by
    have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [Complex.norm_div, Complex.norm_of_nonneg (le_of_lt δ0), h2]
    linarith [half_pos δ0]
  have hne : (δ / 2 : ℂ) ≠ 0 := by
    refine div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) ?_
    norm_num
  refine ⟨z + (δ / 2 : ℂ), hδ (Metric.mem_ball.mpr ?_), ?_⟩
  · exact Metric.mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hδ2)
  · intro h
    exact hne ((add_right_inj z).mp (h.trans (add_zero z).symm))

/-- A point of an open set which is different from a given point and close to it. -/
theorem IsOpen.exists_ptne_ball (hG : IsOpen G) (z : ℂ) (hz : z ∈ G) (δ : ℝ) (δ0 : 0 < δ) :
    ∃ w ∈ G, w ≠ z ∧ dist w z < δ := by
  obtain ⟨δ', hδ', hball⟩ := IsOpen.exists_ball_subset hG z hz
  set η : ℝ := min δ δ' with hη
  have hη0 : 0 < η := lt_min δ0 hδ'
  have hlt : ‖((η / 2 : ℝ) : ℂ)‖ < η := by
    rw [Complex.norm_of_nonneg (le_of_lt (half_pos hη0))]
    exact half_lt_self hη0
  refine ⟨z + ((η / 2 : ℝ) : ℂ), hball (Metric.mem_ball.mpr ?_), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hlt (min_le_right _ _)
  · intro h
    have h2 : ((η / 2 : ℝ) : ℂ) = 0 := (add_right_inj z).mp (h.trans (add_zero z).symm)
    rw [Complex.ofReal_eq_zero] at h2
    linarith
  · have h3 : dist (z + ((η / 2 : ℝ) : ℂ)) z < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    exact Metric.mem_ball.mpr h3

/-- The constant map `1` of `ℋ(G)`, written `1` by Conway. -/
theorem analyticOn_one (G : Set ℂ) : AnalyticOn ℂ (1 : ℂ → ℂ) G :=
  analyticOn_const (v := 1) (s := G)

/-- `z ↦ z - a` is analytic on every set. -/
theorem analyticOn_sub (a : ℂ) (G : Set ℂ) : AnalyticOn ℂ (fun z : ℂ => z - a) G :=
  AnalyticOn.sub (s := G) (analyticOn_id (s := G)) (analyticOn_const (v := a) (s := G))

/-- `z ↦ (z - a) ^ n` is analytic on every set. -/
theorem analyticOn_sub_pow (a : ℂ) (G : Set ℂ) (n : ℕ) :
    AnalyticOn ℂ (fun z : ℂ => (z - a) ^ n) G :=
  AnalyticOn.pow (analyticOn_sub a G) n

/-- Sums of two analytic functions scaled by complex numbers: the `ℂ`-linear span of `ℋ(G)`, which
is the condition (i) of Conway VII.5.11. -/
theorem analyticOn_lin (f g : ℂ → ℂ) (G : Set ℂ) (α β : ℂ)
    (hf : AnalyticOn ℂ f G) (hg : AnalyticOn ℂ g G) :
    AnalyticOn ℂ (fun z => α * f z + β * g z) G :=
  AnalyticOn.add (s := G)
    (AnalyticOn.mul (s := G) (analyticOn_const (v := α) (s := G)) hf)
    (AnalyticOn.mul (s := G) (analyticOn_const (v := β) (s := G)) hg)

/-- The vanishing order of `z ↦ (z - a) ^ n` at `a`, in the `fun`-notation used here. -/
theorem analyticOrderAt_sub_pow (a : ℂ) (n : ℕ) :
    analyticOrderAt (fun z : ℂ => (z - a) ^ n) a = n :=
  analyticOrderAt_centeredMonomial (z₀ := a) (n := n)

/-- Off `a` the function `z ↦ (z - a) ^ n` does not vanish, so its order is `0`. -/
theorem analyticOrderAt_sub_pow_of_ne (a z : ℂ) (n : ℕ) (h : z ≠ a) :
    analyticOrderAt (fun w : ℂ => (w - a) ^ n) z = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero n (sub_ne_zero.mpr h)))

/-- `f` vanishes identically near `a` if it vanishes on the open set `G` containing `a`. -/
theorem analyticOrderAt_eq_top_of_mem {f : ℂ → ℂ} (hG : IsOpen G) (f0 : ∀ z ∈ G, f z = 0)
    (ha : a ∈ G) : analyticOrderAt f a = ⊤ :=
  analyticOrderAt_eq_top.mpr (eventually_of_mem (IsOpen.mem_nhds hG ha) f0)

/-- Multiplying by a constant can only raise the vanishing order; this is the only step in the
closure of an ideal under `α • f + β • g` which is not a one-liner in Mathlib. -/
theorem le_analyticOrderAt_const_mul (f : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a) (c : ℂ) :
    analyticOrderAt f a ≤ analyticOrderAt (fun z => c * f z) a := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    have h1 : (fun z : ℂ => (0 : ℂ) * f z) = fun _ => (0 : ℂ) := by ext z; simp
    have h2 : analyticOrderAt (fun _ : ℂ => (0 : ℂ)) a = ⊤ :=
      analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall fun _ => rfl)
    rw [h1, h2]
    exact le_top
  · have h := analyticOrderAt_mul (f := fun _ : ℂ => c) analyticAt_const hf
    have h0 : analyticOrderAt (fun _ : ℂ => c) a = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hc)
    rw [h0, zero_add] at h
    exact h.symm.le

/-- The constant `0` function has vanishing order `⊤` at every point. -/
theorem analyticOrderAt_const_zero (a : ℂ) : analyticOrderAt (fun _ : ℂ => (0 : ℂ)) a = ⊤ :=
  analyticOrderAt_zero

end Preliminaries

section Holo

/-- The algebra `ℋ(G)` of Conway VII.5.11: the set of functions analytic on `G`.  Conway writes
`f ∈ ℋ(G)` for `f : ℂ → ℂ` analytic on `G`, which is how functions are coded here. -/
def holo (G : Set ℂ) : Set (ℂ → ℂ) := {f | AnalyticOn ℂ f G}

theorem mem_holo {f : ℂ → ℂ} : f ∈ holo G ↔ AnalyticOn ℂ f G := Iff.rfl

/-- The zero of `ℋ(G)`, written `{0}` or `≡ 0` by Conway.  Since the elements of `ℋ(G)`
are functions `ℂ → ℂ` and not germs, `f ≡ 0` has to mean that `f` vanishes *on `G`*. -/
def zeroHolo (G : Set ℂ) : Set (ℂ → ℂ) := {f ∈ holo G | ∀ z ∈ G, f z = 0}

theorem mem_zeroHolo {f : ℂ → ℂ} :
    f ∈ zeroHolo G ↔ (AnalyticOn ℂ f G ∧ ∀ z ∈ G, f z = 0) := Iff.rfl

/-- Conway's `f ∣ g` in `ℋ(G)`: `g` is `f` multiplied by a function of `ℋ(G)`, on `G`. -/
def DividesOn (G : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  ∃ h, AnalyticOn ℂ h G ∧ ∀ z ∈ G, g z = f z * h z

/-- `Zer f ⊂ Zer g` (Conway VII.5.11): inclusion of the zero sets *counting multiplicities*, i.e.
`ord(f,a) ≤ ord(g,a)` at every point `a` of `G`. -/
def ZerLe (G : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  ∀ a ∈ G, analyticOrderAt f a ≤ analyticOrderAt g a

end Holo

section PartA

/-- (a) If `f ∣ g` in `ℋ(G)`, then `Zer f ⊂ Zer g`: `ord(g,a) = ord(f,a) + ord(h,a)`. -/
theorem zerLe_of_dividesOn (hG : IsOpen G) {f g : ℂ → ℂ} (hf : AnalyticOn ℂ f G)
    (h : DividesOn G f g) : ZerLe G f g := by
  obtain ⟨q, hq, hqe⟩ := h
  intro a ha
  have hfa : AnalyticAt ℂ f a := (hG.analyticOn_iff_analyticOnNhd.mp hf) a ha
  have hqa : AnalyticAt ℂ q a := (hG.analyticOn_iff_analyticOnNhd.mp hq) a ha
  have hev : g =ᶠ[𝓝 a] fun z => f z * q z := by
    filter_upwards [IsOpen.mem_nhds hG ha] with z hz using hqe z hz
  have hord : analyticOrderAt g a = analyticOrderAt f a + analyticOrderAt q a :=
    (analyticOrderAt_congr hev).trans (analyticOrderAt_mul hfa hqa)
  rw [hord]
  exact le_self_add

/-- (a) conversely: if `Zer f ⊂ Zer g` then `g/f ∈ ℋ(G)`, by `Conway.exists_analyticOn_mul`, which
patches the local quotients of `Conway.div_germ`.  When `f` vanishes identically on `G` the
hypothesis forces `g` to vanish identically too, and the quotient is then `0`. -/
theorem dividesOn_of_zerLe (hG : IsOpen G) (hGc : IsConnected G) {f g : ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) (hg : AnalyticOn ℂ g G) (h : ZerLe G f g) : DividesOn G f g := by
  rcases em (∃ z ∈ G, f z ≠ 0) with hfnz | hfnz
  · obtain ⟨q, hq, hqe⟩ :=
      exists_analyticOn_mul hG hf hg (analyticOrderAt_ne_top hG hGc hf hfnz) fun a ha => h a ha
    exact ⟨q, hq, hqe⟩
  · refine ⟨fun _ => 0, analyticOn_const (v := 0) (s := G), fun a ha => ?_⟩
    have h0 : ∀ z ∈ G, f z = 0 := fun z hz => by
      rcases eq_or_ne (f z) 0 with hz0 | hz0
      · exact hz0
      · exact absurd (Exists.intro z (And.intro hz hz0)) hfnz
    have h1 : (⊤ : ℕ∞) ≤ analyticOrderAt g a := by
      rw [← analyticOrderAt_eq_top_of_mem hG h0 ha]
      exact h a ha
    rw [eventuallyEq_at (analyticOrderAt_eq_top.mp (le_antisymm le_top h1))]
    simp

/-- **Conway VII.5.11 (a)**: `f ∣ g` in `ℋ(G)` iff `Zer f ⊂ Zer g`, counting multiplicities. -/
theorem dividesOn_iff_zerLe (hG : IsOpen G) (hGc : IsConnected G) {f g : ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) (hg : AnalyticOn ℂ g G) :
    DividesOn G f g ↔ ZerLe G f g :=
  ⟨fun h => zerLe_of_dividesOn hG hf h, fun h => dividesOn_of_zerLe hG hGc hf hg h⟩

end PartA

section PartB

/-- `zerOrder G 𝓥 a` is the multiplicity of `a` in `Zer 𝓥 = ⋂ {Zer f : f ∈ 𝓥}` of Conway VII.5.11:
the *infimum* of the vanishing orders at `a` of the members of `𝓥 ⊂ ℋ(G)`, which is what "the zeros
are counted according to their multiplicity" means for an intersection of multisets. -/
def zerOrder (_G : Set ℂ) (𝓥 : Set (ℂ → ℂ)) (a : ℂ) : ℕ∞ := ⨅ g ∈ 𝓥, analyticOrderAt g a

/-- The infimum of the orders of `𝓥` bounds the order of every member of `𝓥` from above. -/
theorem le_zerOrder (G : Set ℂ) {𝓥 : Set (ℂ → ℂ)} {a : ℂ} {g : ℂ → ℂ} (hg : g ∈ 𝓥) :
    zerOrder G 𝓥 a ≤ analyticOrderAt g a := biInf_le (fun g => analyticOrderAt g a) hg

/-- The infimum of the orders of `𝓥` is the greatest lower bound of the orders of `𝓥`. -/
theorem le_zerOrder_of_le (G : Set ℂ) {𝓥 : Set (ℂ → ℂ)} {a : ℂ} {m : ℕ∞}
    (h : ∀ g ∈ 𝓥, m ≤ analyticOrderAt g a) : m ≤ zerOrder G 𝓥 a := le_iInf₂ h

/-- Conway's convention that `⋂ ∅` is the *largest* multiset: `zerOrder G ∅ a = ⊤`. -/
theorem zerOrder_empty (a : ℂ) : zerOrder G (∅ : Set (ℂ → ℂ)) a = ⊤ := by simp [zerOrder]

/-- `f` is a greatest common divisor of `𝓥 ⊂ ℋ(G)` (Conway VII.5.11 (b)): `f` belongs to `ℋ(G)`, it
divides every member of `𝓥`, and every common divisor of `𝓥` divides `f`.  The convention that the
zero function is a g.c.d. of `∅` (see `Conway.zerOrder_empty`) is Conway's `Zer ⋂ ∅ = ⊤`. -/
def IsGcdOn (G : Set ℂ) (f : ℂ → ℂ) (𝓥 : Set (ℂ → ℂ)) : Prop :=
  AnalyticOn ℂ f G ∧ (∀ g ∈ 𝓥, DividesOn G f g) ∧
    ∀ h : ℂ → ℂ, AnalyticOn ℂ h G → (∀ g ∈ 𝓥, DividesOn G h g) → DividesOn G h f

/-- **Conway VII.5.11 (b)**, the characterization of the g.c.d.: a function of `ℋ(G)` is a g.c.d. of
`𝓥 ⊂ ℋ(G)` iff its vanishing order is `zerOrder G 𝓥` at every point of `G`, i.e. iff
`Zer f = Zer 𝓥` counting multiplicities.

The direction `⟸` only uses (a).  In `⟹` the multiplicity estimate
`zerOrder ≤ ord(f,a)` is where the handwritten solution is too quick: it applies the
definition of g.c.d. to `z ↦ z - b`, which only gives the *support* of `Zer 𝓥`.  Here the
divisor `z ↦ (z - a) ^ (k + 1)`, where `k` is the order of `f` at `a`, is used; its quotient
by any member of `𝓥` exists because `k + 1 ≤ zerOrder G 𝓥 a` bounds the order of every
member of `𝓥` at `a`. -/
theorem isGcdOn_iff_zerOrder (hG : IsOpen G) (hGc : IsConnected G) {f : ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) {𝓥 : Set (ℂ → ℂ)} (h𝓥 : ∀ g ∈ 𝓥, AnalyticOn ℂ g G) :
    IsGcdOn G f 𝓥 ↔ (∀ a ∈ G, analyticOrderAt f a = zerOrder G 𝓥 a) := by
  refine ⟨fun hgcd a ha => le_antisymm (le_zerOrder_of_le G ?_) ?_, fun heq =>
    ⟨hf, fun g hg => (dividesOn_iff_zerLe hG hGc hf (h𝓥 g hg)).mpr fun a ha =>
      (heq a ha).le.trans (le_zerOrder G hg), fun h hh hdiv =>
      ((dividesOn_iff_zerLe hG hGc hh hf).mpr fun a ha =>
        ((le_zerOrder_of_le G fun g hg => ((dividesOn_iff_zerLe hG hGc hh (h𝓥 g hg)).mp
          (hdiv g hg)) a ha)).trans ((heq a ha).symm).le)⟩⟩
  · exact fun g hg => ((dividesOn_iff_zerLe hG hGc hf (h𝓥 g hg)).mp (hgcd.2.1 g hg)) a ha
  · refine le_of_not_gt (fun hgt => ?_)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f a :=
      ENat.ne_top_iff_exists.mp fun htop => not_top_lt (by rw [← htop]; exact hgt)
    rw [← hk] at hgt
    have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ zerOrder G 𝓥 a := by
      rcases em (zerOrder G 𝓥 a = ⊤) with htop | htop
      · exact le_trans le_top (le_of_eq htop.symm)
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
        rw [← hn] at hgt ⊢
        exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hgt))
    have hd : AnalyticOn ℂ (fun z : ℂ => (z - a) ^ (k + 1)) G := analyticOn_sub_pow a G (k + 1)
    have hdz : ∀ g ∈ 𝓥, ZerLe G (fun z : ℂ => (z - a) ^ (k + 1)) g := fun g hg => by
      intro b hb
      by_cases hab : b = a
      · subst hab
        rw [analyticOrderAt_sub_pow]
        exact hsucc.trans (le_zerOrder G hg)
      · rw [analyticOrderAt_sub_pow_of_ne a b (k + 1) hab]
        exact zero_le
    have hzer := zerLe_of_dividesOn hG hd
      (hgcd.2.2 _ hd fun g hg => dividesOn_of_zerLe hG hGc hd (h𝓥 g hg) (hdz g hg))
    have hcontra : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f a := by
      have h2 := hzer a ha
      rwa [analyticOrderAt_sub_pow] at h2
    rw [← hk] at hcontra
    exact absurd (ENat.natCast_le_natCast.mp hcontra) (Nat.not_succ_le_self _)

/-- **Conway VII.5.11 (b)**, the existence of the g.c.d.: every `𝓥 ⊂ ℋ(G)` has a g.c.d. in `ℋ(G)`.

Conway's proof is Theorem 5.15 (`Conway.weierstrassZeros`) applied to the order
`a ↦ zerOrder G 𝓥 a`; that is only a function into `ℕ` because a member of `𝓥` which is
not `≡ 0` has finite order everywhere on the region `G` (`Conway.analyticOrderAt_ne_top`),
and the zeros of that
member keep `zerOrder G 𝓥 a` non-zero only on a set with no accumulation point in `G`.  If every
member of `𝓥` is `≡ 0` on `G` — the case `𝓥 = ∅` included, where `zerOrder G 𝓥 a = ⊤` — then `≡ 0`
itself is the g.c.d. -/
theorem exists_isGcdOn (hG : IsOpen G) (hGc : IsConnected G) (𝓥 : Set (ℂ → ℂ))
    (h𝓥 : ∀ g ∈ 𝓥, AnalyticOn ℂ g G) : ∃ f, IsGcdOn G f 𝓥 := by
  rcases em (∃ g ∈ 𝓥, ∃ z ∈ G, g z ≠ 0) with hnz | hnz
  · obtain ⟨g₀, hg₀, w, hwG, hwne⟩ := hnz
    have htop : ∀ a ∈ G, zerOrder G 𝓥 a ≠ ⊤ := fun a ha heq =>
      (analyticOrderAt_ne_top hG hGc (h𝓥 g₀ hg₀) ⟨w, hwG, hwne⟩ a ha)
        (le_antisymm le_top (by rw [← heq]; exact le_zerOrder G hg₀))
    classical
    set ordfun : ℂ → ℕ := fun a => if a ∈ G then (zerOrder G 𝓥 a).toNat else 0
    have hif : ∀ a : ℂ, ordfun a = if a ∈ G then (zerOrder G 𝓥 a).toNat else 0 := fun a => rfl
    have hsub : {a | 0 < ordfun a} ⊆ G ∩ g₀ ⁻¹' {0} := by
      intro a ha
      have h1 : 0 < ordfun a := ha
      rw [hif] at h1
      by_cases haG : a ∈ G
      · rw [ite_eq_left haG] at h1
        refine ⟨haG, ?_⟩
        rcases eq_or_ne (g₀ a) 0 with h2 | h2
        · exact h2
        · have hle : zerOrder G 𝓥 a = 0 :=
            le_antisymm ((le_zerOrder G hg₀).trans
              ((analyticOrderAt_eq_zero.mpr (Or.inr h2) : analyticOrderAt g₀ a = 0).le)) zero_le
          rw [hle, ENat.toNat_zero] at h1
          exact absurd h1 (Nat.lt_irrefl 0)
      · rw [ite_eq_right haG] at h1
        exact absurd h1 (Nat.lt_irrefl 0)
    obtain ⟨f, hf, hfz, hford⟩ := exists_forall_analyticOrderAt hG hGc ordfun
      (NoAccumulationIn.mono_left
        (noAccumulationIn_zeroSet hG hGc (h𝓥 g₀ hg₀) ⟨w, hwG, hwne⟩) hsub)
    refine ⟨f, isGcdOn_iff_zerOrder hG hGc hf h𝓥 |>.mpr fun a ha => ?_⟩
    have h2 : (ordfun a : ℕ∞) = zerOrder G 𝓥 a := by
      rw [hif, ite_eq_left ha, ENat.natCast_toNat_eq_self.mpr (htop a ha)]
    exact (hford a ha).trans h2
  · refine ⟨fun _ => 0, analyticOn_const (v := 0) (s := G), ?_, ?_⟩
    · intro g hg
      have h0 : ∀ x ∈ G, g x = 0 := fun x hx => by
        rcases eq_or_ne (g x) 0 with hx0 | hx0
        · exact hx0
        · exact absurd ⟨x, hx, hx0⟩ fun hex => hnz ⟨g, hg, hex⟩
      refine ⟨fun _ => 0, analyticOn_const (v := 0) (s := G), fun z hz => ?_⟩
      rw [h0 z hz]
      simp
    · intro h _ _
      refine ⟨fun _ => 0, analyticOn_const (v := 0) (s := G), fun z hz => ?_⟩
      simp

end PartB

section Ideals

/-- Conway's definition of an ideal of the algebra `ℋ(G)` (VII.5.11): `J ⊂ ℋ(G)` is closed under the
linear combinations `α f + β g` of two of its members (his (i)) and under multiplication by members
of `ℋ(G)` (his (ii)).  The extra conjuncts say that `J` is a set of functions analytic on `G` and
that it contains `0`: Conway's `J ⊂ ℋ(G)` and his "proper ideal `J ≠ {0}`" both presume that `J` is
non-empty, which with (i) is the same as `0 ∈ J`. -/
def IsIdeal (G : Set ℂ) (J : Set (ℂ → ℂ)) : Prop :=
  (∀ f ∈ J, AnalyticOn ℂ f G) ∧ ((fun _ : ℂ => (0 : ℂ)) ∈ J) ∧
    (∀ f g : ℂ → ℂ, f ∈ J → g ∈ J → ∀ α β : ℂ, (fun z => α * f z + β * g z) ∈ J) ∧
    (∀ f ∈ J, ∀ g : ℂ → ℂ, AnalyticOn ℂ g G → (fun z => f z * g z) ∈ J)

theorem IsIdeal.mem_analytic {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J) {f : ℂ → ℂ} (hf : f ∈ J) :
    AnalyticOn ℂ f G := hJ.1 f hf

theorem IsIdeal.zero_mem {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J) : (fun _ : ℂ => (0 : ℂ)) ∈ J :=
  hJ.2.1

theorem IsIdeal.linear {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J) {f g : ℂ → ℂ} (hf : f ∈ J)
    (hg : g ∈ J) (α β : ℂ) : (fun z => α * f z + β * g z) ∈ J := hJ.2.2.1 f g hf hg α β

theorem IsIdeal.mul_right {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J) {f : ℂ → ℂ} (hf : f ∈ J)
    {g : ℂ → ℂ} (hg : AnalyticOn ℂ g G) : (fun z => f z * g z) ∈ J := hJ.2.2.2 f hf g hg

/-- The sum of two members of an ideal: Conway's (i) with `α = β = 1`, written without scalars. -/
theorem IsIdeal.add_mem {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J) {f g : ℂ → ℂ} (hf : f ∈ J)
    (hg : g ∈ J) : (fun z => f z + g z) ∈ J := by
  have h := hJ.linear hf hg 1 1
  have hEq : (fun z => (1 : ℂ) * f z + (1 : ℂ) * g z) = fun z => f z + g z := by
    ext z
    simp
  rwa [hEq] at h

/-- `𝐈(A)`, Conway VII.5.11 (c): the functions of `ℋ(G)` which vanish on `A`.  Since the members of
`ℋ(G)` are only defined on `G`, `A` may be any subset of `ℂ` and only `A ∩ G` matters. -/
def vanishingIdeal (G A : Set ℂ) : Set (ℂ → ℂ) :=
  {f | AnalyticOn ℂ f G ∧ ∀ z ∈ A ∩ G, f z = 0}

theorem mem_vanishingIdeal {A : Set ℂ} {f : ℂ → ℂ} :
    f ∈ vanishingIdeal G A ↔ (AnalyticOn ℂ f G ∧ ∀ z ∈ A ∩ G, f z = 0) := Iff.rfl

/-- `𝐈(A)` is an ideal of `ℋ(G)` (Conway VII.5.11 (c)): `α f + β g` vanishes wherever `f` and `g`
do, and so does `f g`. -/
theorem isIdeal_vanishingIdeal (G A : Set ℂ) : IsIdeal G (vanishingIdeal G A) :=
  ⟨fun f hf => hf.1, ⟨analyticOn_const (v := 0) (s := G), fun _ hz => rfl⟩,
    fun f g hf hg α β =>
      ⟨analyticOn_lin f g G α β hf.1 hg.1, fun z hz => by
        change α * f z + β * g z = 0
        rw [hf.2 z hz, hg.2 z hz]
        simp⟩,
    fun f hf g hg =>
      ⟨AnalyticOn.mul (s := G) hf.1 hg, fun z hz => by
        change f z * g z = 0
        rw [hf.2 z hz]
        simp⟩⟩

/-- `𝐈(A)` is *closed* in `ℋ(G)` (Conway VII.5.11 (c)): the limit of a sequence of functions of
`𝐈(A)` which converges uniformly on the compact subsets of `G` still vanishes on `A`, because
convergence in `ℋ(G)` is pointwise.  Conway's "closed" is the compact-open topology of `ℋ(G)`, so a
limit *in* `ℋ(G)` is meant, which is the hypothesis `hf`. -/
theorem mem_vanishingIdeal_of_tendstoUniformlyOn {A : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ}
    (hf : AnalyticOn ℂ f G) (hF : ∀ n, F n ∈ vanishingIdeal G A)
    (hfl : TendstoUniformlyOn F f atTop G) : f ∈ vanishingIdeal G A := by
  refine ⟨hf, fun z hz => ?_⟩
  have h1 : Tendsto (fun n => F n z) atTop (𝓝 (f z)) := hfl.tendsto_at (inter_subset_right hz)
  have h2 : (fun n => F n z) = fun _ => (0 : ℂ) := by
    ext n
    exact (mem_vanishingIdeal.mp (hF n)).2 z hz
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- The characteristic order `1` on `A ∩ G` and `0` elsewhere gives, by `Conway.weierstrassZeros`, a
member of `𝐈(A)` which is not identically zero whenever `A` has no limit point in `G`. -/
theorem exists_mem_vanishingIdeal_of_noAccumulationIn {A : Set ℂ} (hG : IsOpen G)
    (hGc : IsConnected G) (hdisc : NoAccumulationIn (A ∩ G) G) :
    ∃ f ∈ vanishingIdeal G A, ∃ z ∈ G, f z ≠ 0 := by
  classical
  obtain ⟨f, hf, hfz, hford⟩ :=
    exists_forall_analyticOrderAt hG hGc (fun z => if z ∈ A ∩ G then (1 : ℕ) else 0)
      (NoAccumulationIn.mono_left hdisc fun z hz => by
        by_cases hzA : z ∈ A ∩ G
        · exact hzA
        · refine absurd hz ?_
          change ¬(0 < (if z ∈ A ∩ G then (1 : ℕ) else 0))
          rw [ite_eq_right hzA]
          exact Nat.not_lt_zero 0)
  refine ⟨f, ⟨hf, fun x hx => (hfz x (inter_subset_right hx)).mpr (by simp [hx])⟩, ?_⟩
  by_contra h
  push Not at h
  have hnz : ¬(∀ z ∈ G, f z = 0) := by
    intro hfy
    obtain ⟨y, hyG⟩ := hGc.nonempty
    have htop : analyticOrderAt f y = ⊤ :=
      analyticOrderAt_eq_top.mpr (eventually_of_mem (IsOpen.mem_nhds hG hyG) hfy)
    rw [hford y hyG] at htop
    exact absurd htop (ENat.natCast_ne_top _)
  exact hnz h

/-- **Conway VII.5.11 (c)**: `𝐈(A) = {0}` iff `A` has a limit point in `G`.  Both directions are the
identity theorem and Theorem 5.15: `𝐈(A) ≠ {0}` is the non-zero function with `Zer f = A` when `A`
is discrete in `G`, and the identity theorem is the converse. -/
theorem vanishingIdeal_eq_zeroHolo_iff {A : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G) :
    vanishingIdeal G A = zeroHolo G ↔ ¬ NoAccumulationIn (A ∩ G) G := by
  refine ⟨fun heq hdisc => ?_, fun hnd => Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨f, hf, w, hwG, hwne⟩ := exists_mem_vanishingIdeal_of_noAccumulationIn hG hGc hdisc
    rw [heq] at hf
    exact hwne (hf.2 w hwG)
  · intro f hf
    refine ⟨hf.1, fun z hzG => ?_⟩
    rcases em (∃ y ∈ G, f y ≠ 0) with hfnz | hfnz
    · have hsubAG : (A ∩ G) ⊆ G ∩ f ⁻¹' {0} := by
        intro x hx
        refine Set.mem_inter ?_ ?_
        · exact hx.2
        · exact hf.2 x hx
      refine absurd (NoAccumulationIn.mono_left (noAccumulationIn_zeroSet hG hGc hf.1 hfnz)
        hsubAG) hnd
    · rcases eq_or_ne (f z) 0 with hz0 | hz0
      · exact hz0
      · exact absurd ⟨z, hzG, hz0⟩ hfnz
  · intro f hf
    exact ⟨hf.1, fun z hz => hf.2 z hz.2⟩

/-- `𝐈({a})` is not `{0}`: `z ↦ z - a` vanishes at `a` and nowhere else, and every neighbourhood of
`a` has a second point of `G` (`Conway.IsOpen.exists_ptne`). -/
theorem vanishingIdeal_singleton_ne_zeroHolo (hG : IsOpen G) (a : ℂ) (ha : a ∈ G) :
    vanishingIdeal G ({a} : Set ℂ) ≠ zeroHolo G := by
  intro h
  obtain ⟨w, hwG, hwne⟩ := IsOpen.exists_ptne hG a ha
  have hmem : (fun z : ℂ => z - a) ∈ vanishingIdeal G {a} :=
    ⟨analyticOn_sub a G, fun z hz => sub_eq_zero_of_eq hz.1⟩
  rw [h] at hmem
  exact hwne (sub_eq_zero.mp (hmem.2 w hwG))

/-- If the constant `1` of `ℋ(G)` belongs to an ideal then the ideal contains all of `ℋ(G)`. -/
theorem holo_subset_of_one_mem {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J)
    (h1 : (fun _ : ℂ => (1 : ℂ)) ∈ J) : holo G ⊆ J := by
  intro f hf
  have hfa : AnalyticOn ℂ f G := hf
  have h2 : (fun z : ℂ => (fun _ : ℂ => (1 : ℂ)) z * f z) ∈ J := hJ.mul_right h1 hfa
  rwa [show (fun z : ℂ => (fun _ : ℂ => (1 : ℂ)) z * f z) = f from by ext z; simp] at h2

/-- If the constant `1` of `ℋ(G)` belongs to an ideal then the ideal is all of `ℋ(G)`. -/
theorem eq_holo_of_one_mem {J : Set (ℂ → ℂ)} (hJ : IsIdeal G J)
    (h1 : (fun _ : ℂ => (1 : ℂ)) ∈ J) : J = holo G :=
  Set.Subset.antisymm (fun _ hf => hJ.mem_analytic hf) (holo_subset_of_one_mem hJ h1)

/-- A proper ideal of Conway VII.5.11: an ideal which is neither `{0}` nor all of `ℋ(G)`. -/
def IsProperIdeal (G : Set ℂ) (J : Set (ℂ → ℂ)) : Prop :=
  IsIdeal G J ∧ J ≠ zeroHolo G ∧ J ≠ holo G

/-- A maximal ideal of Conway VII.5.11: a proper ideal which is maximal among the ideals of `ℋ(G)`
up to `ℋ(G)` itself. -/
def IsMaximalIdeal (G : Set ℂ) (J : Set (ℂ → ℂ)) : Prop :=
  IsProperIdeal G J ∧
    ∀ I : Set (ℂ → ℂ), IsIdeal G I → J ⊆ I → J = I ∨ I = holo G

/-- A prime ideal of Conway VII.5.11: an ideal `J` such that `fg ∈ J` implies `f ∈ J` or `g ∈ J`. -/
def IsPrimeIdeal (G : Set ℂ) (J : Set (ℂ → ℂ)) : Prop :=
  IsIdeal G J ∧ ∀ f g : ℂ → ℂ, AnalyticOn ℂ f G → AnalyticOn ℂ g G →
    (fun z => f z * g z) ∈ J → f ∈ J ∨ g ∈ J

/-- **Conway VII.5.11 (d)**: `𝐈({a}) = {f ∈ ℋ(G) | f(a) = 0}` is a maximal ideal.  The proof is the
one of the handwritten solution: an ideal `𝐉` which properly contains it contains `f` with
`f(a) ≠ 0`, hence `f - f(a)`, hence the constant `f(a)`, hence `1`, hence all of `ℋ(G)`
(`Conway.holo_subset_of_one_mem`). -/
theorem isMaximalIdeal_vanishingIdeal_singleton (hG : IsOpen G) (a : ℂ) (ha : a ∈ G) :
    IsMaximalIdeal G (vanishingIdeal G {a}) := by
  refine ⟨⟨isIdeal_vanishingIdeal G {a}, vanishingIdeal_singleton_ne_zeroHolo hG a ha, ?_⟩,
    ?_⟩
  · intro h
    have h1 : (1 : ℂ → ℂ) ∈ vanishingIdeal G {a} := by
      rw [h]
      exact analyticOn_one G
    have h2 : (1 : ℂ) = 0 := by simpa using h1.2 a (Set.mem_inter (Set.mem_singleton a) ha)
    exact one_ne_zero h2
  · intro I hI hsub
    rcases em ((vanishingIdeal G {a} : Set (ℂ → ℂ)) = I) with heq | hne
    · exact Or.inl heq
    · refine Or.inr (Set.Subset.antisymm (fun f hf => hI.mem_analytic hf) ?_)
      rcases em (∀ f ∈ I, f ∈ vanishingIdeal G {a}) with hall | hex
      · exact absurd (Set.Subset.antisymm hsub hall) hne
      push Not at hex
      obtain ⟨f, hfI, hfn⟩ := hex
      have h0 : f a ≠ 0 := by
        intro hfa
        refine hfn ⟨hI.mem_analytic hfI, fun z hz => ?_⟩
        have hza : z = a := hz.1
        rw [hza]
        exact hfa
      have h1 : (fun _ : ℂ => f a) ∈ I := by
        have hg : (fun z : ℂ => f z - f a) ∈ vanishingIdeal G {a} := by
          refine ⟨AnalyticOn.sub (s := G) (hI.mem_analytic hfI)
            (analyticOn_const (v := f a) (s := G)), fun z hz => ?_⟩
          have hza : z = a := hz.1
          change f z - f a = 0
          rw [hza, sub_self]
        have h2 : (fun z : ℂ => (1 : ℂ) * f z + (-1 : ℂ) * (fun w : ℂ => f w - f a) z) ∈ I :=
          hI.linear hfI (hsub hg) 1 (-1)
        rwa [show (fun z : ℂ => (1 : ℂ) * f z + (-1 : ℂ) * (fun w : ℂ => f w - f a) z) =
          (fun _ : ℂ => f a) from by ext z; ring] at h2
      have h3 : (fun _ : ℂ => (1 : ℂ)) ∈ I := by
        have h5 : (fun z : ℂ => (fun _ : ℂ => f a) z * (fun _ : ℂ => (f a)⁻¹) z) ∈ I :=
          hI.mul_right h1 (analyticOn_const (v := (f a)⁻¹) (s := G))
        rwa [show (fun z : ℂ => (fun _ : ℂ => f a) z * (fun _ : ℂ => (f a)⁻¹) z) =
          (fun _ : ℂ => (1 : ℂ)) from by ext z; field_simp [h0]] at h5
      exact holo_subset_of_one_mem hI h3

/-- `𝐉 + (f)` of Conway VII.5.11 (e): the ideal generated by `𝐉` and `f`, written as its coset
decomposition `{u + f v | u ∈ 𝐉, v ∈ ℋ(G)}`. -/
def idealAddMul (G : Set ℂ) (J : Set (ℂ → ℂ)) (f : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {h | ∃ u ∈ J, ∃ v, AnalyticOn ℂ v G ∧ h = fun z => u z + f z * v z}

theorem mem_idealAddMul {J : Set (ℂ → ℂ)} {f h : ℂ → ℂ} :
    h ∈ idealAddMul G J f ↔ (∃ u ∈ J, ∃ v, AnalyticOn ℂ v G ∧ h = fun z => u z + f z * v z) :=
  Iff.rfl

/-- The ideal `𝐉 + (f)` of Conway VII.5.11 (e) is an ideal; the algebraic identities used here are
`α (u₁ + f v₁) + β (u₂ + f v₂) = (α u₁ + β u₂) + f (α v₁ + β v₂)` and
`(u + f v) g = u g + f (v g)`. -/
theorem isIdeal_idealAddMul {J : Set (ℂ → ℂ)} {f : ℂ → ℂ} (hJ : IsIdeal G J)
    (hf : AnalyticOn ℂ f G) : IsIdeal G (idealAddMul G J f) :=
  ⟨fun h hh => by
      obtain ⟨u, hu, v, hv, rfl⟩ := hh
      exact AnalyticOn.add (s := G) (hJ.mem_analytic hu) (AnalyticOn.mul (s := G) hf hv),
    ⟨0, hJ.zero_mem, 0, analyticOn_const (v := 0) (s := G), by ext z; simp⟩,
    fun h₁ h₂ hh₁ hh₂ α β => by
      obtain ⟨u₁, hu₁, v₁, hv₁, he₁⟩ := hh₁
      obtain ⟨u₂, hu₂, v₂, hv₂, he₂⟩ := hh₂
      refine ⟨fun z => α * u₁ z + β * u₂ z, hJ.linear hu₁ hu₂ α β, fun z => α * v₁ z + β * v₂ z,
        analyticOn_lin v₁ v₂ G α β hv₁ hv₂, ?_⟩
      rw [he₁, he₂]
      ext z
      ring,
    fun h hh g hg => by
      obtain ⟨u, hu, v, hv, he⟩ := hh
      refine ⟨fun z => u z * g z, hJ.mul_right hu hg, fun z => v z * g z,
        AnalyticOn.mul (s := G) hv hg, ?_⟩
      rw [he]
      ext z
      ring⟩

/-- **Conway VII.5.11 (e)**: a maximal ideal of `ℋ(G)` is a prime ideal.  If `f g ∈ 𝐉` with `f ∉ 𝐉`
then `𝐉 + (f) = ℋ(G)`, so `1 = u + f v` with `u ∈ 𝐉`, and `g = u g + (f g) v ∈ 𝐉`
(`Conway.IsIdeal.add_mem`). -/
theorem isPrimeIdeal_of_isMaximalIdeal {J : Set (ℂ → ℂ)} (hJ : IsMaximalIdeal G J) :
    IsPrimeIdeal G J := by
  obtain ⟨hJI, _, _⟩ := hJ.1
  obtain ⟨_, hmax⟩ := hJ
  refine ⟨hJI, fun f g hf hg hfg => ?_⟩
  rcases em (f ∈ J) with hfJ | hfnJ
  · exact Or.inl hfJ
  · refine Or.inr ?_
    have hK : IsIdeal G (idealAddMul G J f) := isIdeal_idealAddMul hJI hf
    have hsub : J ⊆ idealAddMul G J f := fun u hu => ⟨u, hu, 0,
      analyticOn_const (v := 0) (s := G), by ext z; simp⟩
    have hne : J ≠ (idealAddMul G J f : Set (ℂ → ℂ)) := by
      intro heq
      exact hfnJ (heq ▸ ⟨0, hJI.zero_mem, 1, analyticOn_one G, by ext z; simp⟩)
    rcases hmax (idealAddMul G J f) hK hsub with heq | hKeq
    · exact absurd heq hne
    · obtain ⟨u, hu, v, hv, heq⟩ :
        (fun _ : ℂ => (1 : ℂ)) ∈ idealAddMul G J f := by
          rw [hKeq]
          exact analyticOn_one G
      have h2 : g = fun z => u z * g z + (f z * g z) * v z := by
        ext z
        have hz1 : (1 : ℂ) = u z + f z * v z := congrFun heq z
        have h3 : u z * g z + (f z * g z) * v z = g z * (u z + f z * v z) := by ring
        rw [h3, ← hz1, mul_one]
      have h4a : (fun z => u z * g z) ∈ J := hJI.mul_right hu hg
      have h4b : (fun z => (f z * g z) * v z) ∈ J := hJI.mul_right hfg hv
      rw [h2]
      exact hJI.add_mem h4a h4b

/-- The ideal generated by `(z - a) ^ 2` in `ℋ(G)`, the example of a non-prime ideal of Conway
VII.5.11 (f): `{f ∈ ℋ(G) | ord(f,a) ≥ 2}`.  Conway's `{f | f(a) = f'(a) = 0}`. -/
def orderTwoIdeal (G : Set ℂ) (a : ℂ) : Set (ℂ → ℂ) :=
  {f | AnalyticOn ℂ f G ∧ (2 : ℕ∞) ≤ analyticOrderAt f a}

theorem mem_orderTwoIdeal {a : ℂ} {f : ℂ → ℂ} :
    f ∈ orderTwoIdeal G a ↔ (AnalyticOn ℂ f G ∧ (2 : ℕ∞) ≤ analyticOrderAt f a) := Iff.rfl

/-- Conway VII.5.11 (f): `{f ∈ ℋ(G) | ord(f,a) ≥ 2}` is an ideal of `ℋ(G)`: orders add under
multiplication and a linear combination vanishes to at least the smaller order.  Here `a ∈ G` is
needed, so that the order at `a` of a function of `ℋ(G)` means what Conway says it means. -/
theorem isIdeal_orderTwoIdeal (hG : IsOpen G) (a : ℂ) (ha : a ∈ G) :
    IsIdeal G (orderTwoIdeal G a) :=
  ⟨fun f hf => hf.1,
    ⟨analyticOn_const (v := 0) (s := G), by
      rw [analyticOrderAt_const_zero]
      exact le_top⟩,
    fun f g hf hg α β => by
      have hfa : AnalyticAt ℂ f a := (hG.analyticOn_iff_analyticOnNhd.mp hf.1) a ha
      have hga : AnalyticAt ℂ g a := (hG.analyticOn_iff_analyticOnNhd.mp hg.1) a ha
      refine ⟨analyticOn_lin f g G α β hf.1 hg.1, ?_⟩
      refine le_trans (le_min (le_trans hf.2 (le_analyticOrderAt_const_mul f a hfa α))
        (le_trans hg.2 (le_analyticOrderAt_const_mul g a hga β))) le_analyticOrderAt_add,
    fun f hf g hg => by
      have hfa : AnalyticAt ℂ f a := (hG.analyticOn_iff_analyticOnNhd.mp hf.1) a ha
      have hga : AnalyticAt ℂ g a := (hG.analyticOn_iff_analyticOnNhd.mp hg) a ha
      refine ⟨AnalyticOn.mul (s := G) hf.1 hg, ?_⟩
      refine le_trans hf.2 (le_trans ?_ ((analyticOrderAt_mul hfa hga).ge))
      exact le_self_add⟩

/-- **Conway VII.5.11 (f)**: the ideal `(z - a) ^ 2 ℋ(G)` is *not* prime: `z - a` is not in it, but
its square is. -/
theorem not_isPrimeIdeal_orderTwoIdeal (a : ℂ) :
    ¬ IsPrimeIdeal G (orderTwoIdeal G a) := by
  intro h
  obtain ⟨_, hprime⟩ := h
  have hd : AnalyticOn ℂ (fun z : ℂ => z - a) G := analyticOn_sub a G
  have hbase : (2 : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (z - a) * (z - a)) a := by
    have hsq : (fun z : ℂ => (z - a) * (z - a)) = fun z : ℂ => (z - a) ^ 2 := by
      ext z
      exact (pow_two (z - a)).symm
    rw [hsq]
    exact le_of_eq (analyticOrderAt_centeredMonomial (z₀ := a) (n := 2)).symm
  have hmem : (fun z : ℂ => (fun w : ℂ => w - a) z * (fun w : ℂ => w - a) z) ∈
      orderTwoIdeal G a :=
    ⟨AnalyticOn.mul (s := G) hd hd, hbase⟩
  have hdnot : (fun z : ℂ => z - a) ∉ orderTwoIdeal G a := by
    intro hmem2
    have h2 : (2 : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => z - a) a := hmem2.2
    rw [analyticOrderAt_id_sub_const_self] at h2
    exact absurd h2 (by norm_num)
  rcases hprime (fun z : ℂ => z - a) (fun z : ℂ => z - a) hd hd hmem with h1 | h2
  · exact hdnot h1
  · exact hdnot h2

end Ideals

end Conway

/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Complex.Basic
import DLMFMathlib.Analysis.Integral.HilbertKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.OddSymmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The principal-value Hilbert transform on the line

For `f : ℝ → E`, `E` a real normed space, the synopsis's Hilbert transform is the principal
value
$$Hf(x) = \frac1\pi\,\mathrm{p.v.}\int_{\mathbb R}\frac{f(y)}{x-y}\,dy
  = \lim_{\varepsilon\to0+}\frac1\pi\int_{|x-y|>\varepsilon}\frac{f(y)}{x-y}\,dy,$$
with the kernel `1/(π(x - y))` (Grafakos, *Classical Fourier Analysis*, Definition 5.1.1,
(5.1.1) and (5.1.5), pp. 314–315; King, *Hilbert Transforms*, Vol. 1, (1.2), p. 2).

* `SFIT.Hilbert.hilbertTruncated f ε x` is the truncated integral `H^{(ε)} f (x)`, a Bochner
  integral (junk value `0` where `y ↦ f y / (x - y)` is not integrable off the
  `ε`-neighbourhood of `x`; for `f ∈ Lᵖ`, `1 ≤ p < ∞`, it always converges absolutely, see
  `integrableOn_inv_sub_smul_of_memLp`).
* `SFIT.Hilbert.HasHilbertTransformAt f L x` says that the principal value at `x` exists and
  equals `L`.
* `SFIT.Hilbert.hilbertTransform f x` is the principal value where it exists and `0`
  otherwise. Value statements are therefore stated with `HasHilbertTransformAt`.

The truncation uses the strict inequality `ε < |x - y|`, as lean-DLMF does; the closed version
`ε ≤ |x - y|` differs by a null set and gives the same values.

## Main results

* `integrableOn_inv_sub_smul_of_memLp`: absolute convergence of the truncated integrals on
  `Lᵖ`, `1 ≤ p < ∞` (GAPS entry 8.1(a)).
* `hilbertTruncated_eq_integral_Ioi`: the symmetric-difference form
  `H^{(ε)} f (x) = π⁻¹ ∫_ε^∞ (f(x - t) - f(x + t))/t dt`.
* `hilbertTruncated_comp_sub`, `hilbertTruncated_comp_mul_left`, `hilbertTruncated_comp_neg`
  and the corresponding `HasHilbertTransformAt` lemmas: commutation with translations and
  dilations, anticommutation with the reflection (GAPS entry 8.9).

The integrability lemma rests on lean-DLMF's `MeasureTheory.integrableOn_Ioi_div_of_memLp`
(module `DLMFMathlib.Analysis.Integral.HilbertKernel`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Real Topology ENNReal

namespace SFIT.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Definitions -/

/-- The truncated Hilbert integral `H^{(ε)} f (x) = π⁻¹ ∫_{|x - y| > ε} f(y)/(x - y) dy` with the
synopsis kernel `1/(π(x - y))`. It is a Bochner integral: its junk value is `0` when
`y ↦ (x - y)⁻¹ • f y` is not integrable on `{y | ε < |x - y|}`. Synopsis 8.1; Grafakos,
(5.1.5), p. 315. GAPS 8.1. -/
@[expose]
def hilbertTruncated (f : ℝ → E) (ε x : ℝ) : E :=
  π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y

/-- The defining formula of `hilbertTruncated`. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_def (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated f ε x = π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y :=
  rfl

/-- `HasHilbertTransformAt f L x`: the principal value defining the Hilbert transform of `f`
exists at `x` and equals `L`, i.e. `H^{(ε)} f (x) → L` as `ε → 0+`. Synopsis 8.1; Grafakos,
Definition 5.1.1, p. 314. GAPS 8.1. -/
@[expose]
def HasHilbertTransformAt (f : ℝ → E) (L : E) (x : ℝ) : Prop :=
  Tendsto (fun ε => hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L)

/-- The defining property of `HasHilbertTransformAt`. GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_iff {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε => hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

open Classical in
/-- The principal-value Hilbert transform `Hf(x) = π⁻¹ p.v.∫ f(y)/(x - y) dy`, defined as the
limit of `hilbertTruncated f ε x` as `ε → 0+` where it exists, and `0` where it does not.
Because of this junk value, a statement `hilbertTransform f x = L` carries information only
together with the existence of the principal value; value statements use
`HasHilbertTransformAt`. Synopsis 8.1; Grafakos, Definition 5.1.1, p. 314. GAPS 8.1. -/
@[expose]
def hilbertTransform (f : ℝ → E) (x : ℝ) : E :=
  if h : ∃ L, HasHilbertTransformAt f L x then h.choose else 0

/-- The defining formula of `hilbertTransform`. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTransform_def (f : ℝ → E) (x : ℝ) [Decidable (∃ L, HasHilbertTransformAt f L x)] :
    hilbertTransform f x = if h : ∃ L, HasHilbertTransformAt f L x then h.choose else 0 := by
  unfold hilbertTransform
  congr

/-- The doubly truncated Hilbert integral `π⁻¹ ∫_{ε < |x - y| ≤ R} f(y)/(x - y) dy`, used for
bounded oscillatory functions such as `cos(a ·)`, whose truncated integrals over the unbounded
set `{ε < |x - y|}` do not converge absolutely (the Bochner integral is then the junk `0`).
Synopsis 8.15; King, *Hilbert Transforms*, Vol. 1, (3.105)–(3.115), pp. 102–103. GAPS 8.15. -/
@[expose]
def hilbertTruncatedSymm (f : ℝ → E) (ε R x : ℝ) : E :=
  π⁻¹ • ∫ y in {y : ℝ | ε < |x - y| ∧ |x - y| ≤ R}, (x - y)⁻¹ • f y

/-- The defining formula of `hilbertTruncatedSymm`. GAPS 8.15, Synopsis 8.15. -/
theorem hilbertTruncatedSymm_def (f : ℝ → E) (ε R x : ℝ) :
    hilbertTruncatedSymm f ε R x =
      π⁻¹ • ∫ y in {y : ℝ | ε < |x - y| ∧ |x - y| ≤ R}, (x - y)⁻¹ • f y :=
  rfl

/-- `HasHilbertTransformAtSymm f L x`: the Hilbert transform of `f` at `x` exists as the double
limit `ε → 0+`, `R → ∞` of the doubly truncated integrals, with value `L`. This is the sense in
which `H(cos a·) = sin a·` holds. Synopsis 8.15. GAPS 8.15. -/
@[expose]
def HasHilbertTransformAtSymm (f : ℝ → E) (L : E) (x : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ => hilbertTruncatedSymm f p.1 p.2 x) (𝓝[>] 0 ×ˢ atTop) (𝓝 L)

/-- The defining property of `HasHilbertTransformAtSymm`. GAPS 8.15, Synopsis 8.15. -/
theorem hasHilbertTransformAtSymm_iff {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAtSymm f L x ↔
      Tendsto (fun p : ℝ × ℝ => hilbertTruncatedSymm f p.1 p.2 x) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) :=
  Iff.rfl

/-- The doubly truncated limit is unique. GAPS 8.15, Synopsis 8.15. -/
theorem HasHilbertTransformAtSymm.unique {f : ℝ → E} {L M : E} {x : ℝ}
    (hL : HasHilbertTransformAtSymm f L x) (hM : HasHilbertTransformAtSymm f M x) : L = M :=
  tendsto_nhds_unique hL hM

/-! ### Elementary API of the principal value -/

/-- The principal value is unique. GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.unique {f : ℝ → E} {L M : E} {x : ℝ}
    (hL : HasHilbertTransformAt f L x) (hM : HasHilbertTransformAt f M x) : L = M :=
  tendsto_nhds_unique hL hM

/-- Elimination lemma: where the principal value exists, `hilbertTransform` is its value.
GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.hilbertTransform_eq {f : ℝ → E} {L : E} {x : ℝ}
    (h : HasHilbertTransformAt f L x) : hilbertTransform f x = L := by
  have hex : ∃ L, HasHilbertTransformAt f L x := ⟨L, h⟩
  rw [hilbertTransform, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- Introduction lemma: if the principal value exists, it is `hilbertTransform f x`.
GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_hilbertTransform {f : ℝ → E} {x : ℝ}
    (h : ∃ L, HasHilbertTransformAt f L x) :
    HasHilbertTransformAt f (hilbertTransform f x) x := by
  obtain ⟨L, hL⟩ := h
  rwa [hL.hilbertTransform_eq]

/-- The principal value exists at `x` iff `hilbertTransform f x` is its value.
GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_hilbertTransform_iff {f : ℝ → E} {x : ℝ} :
    HasHilbertTransformAt f (hilbertTransform f x) x ↔ ∃ L, HasHilbertTransformAt f L x :=
  ⟨fun h => ⟨_, h⟩, hasHilbertTransformAt_hilbertTransform⟩

/-- `HasHilbertTransformAt f L x` iff the principal value exists and `hilbertTransform f x = L`.
GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_iff_exists_and_eq {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAt f L x ↔
      (∃ M, HasHilbertTransformAt f M x) ∧ hilbertTransform f x = L :=
  ⟨fun h => ⟨⟨L, h⟩, h.hilbertTransform_eq⟩,
    fun ⟨h, he⟩ => he ▸ hasHilbertTransformAt_hilbertTransform h⟩

/-- The junk value: where the principal value does not exist, `hilbertTransform f x = 0`.
GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTransform_eq_zero_of_not_exists {f : ℝ → E} {x : ℝ}
    (h : ¬ ∃ L, HasHilbertTransformAt f L x) : hilbertTransform f x = 0 := by
  rw [hilbertTransform, dite_eq_right_of_eq_false (eq_false h)]

/-- An eventually equal family of truncations has the same principal value.
GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.congr_hilbertTruncated {f g : ℝ → E} {L : E} {x : ℝ}
    (h : HasHilbertTransformAt f L x)
    (hfg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hilbertTruncated f ε x = hilbertTruncated g ε x) :
    HasHilbertTransformAt g L x :=
  Tendsto.congr' hfg h

/-- Changing `f` on a null set does not change the truncated integrals. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_congr_ae {f g : ℝ → E} (hfg : f =ᵐ[volume] g) (ε x : ℝ) :
    hilbertTruncated f ε x = hilbertTruncated g ε x := by
  rw [hilbertTruncated, hilbertTruncated]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae (hfg.mono fun y hy => ?_))
  simp only [hy]

/-- Changing `f` on a null set does not change the principal value. GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_congr_ae {f g : ℝ → E} (hfg : f =ᵐ[volume] g) {L : E} {x : ℝ} :
    HasHilbertTransformAt f L x ↔ HasHilbertTransformAt g L x := by
  simp only [HasHilbertTransformAt, hilbertTruncated_congr_ae hfg]

/-- Changing `f` on a null set does not change `hilbertTransform f`, at any point.
GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTransform_congr_ae {f g : ℝ → E} (hfg : f =ᵐ[volume] g) :
    hilbertTransform f = hilbertTransform g := by
  funext x
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · obtain ⟨L, hL⟩ := h
    rw [hL.hilbertTransform_eq, ((hasHilbertTransformAt_congr_ae hfg).1 hL).hilbertTransform_eq]
  · rw [hilbertTransform_eq_zero_of_not_exists h, hilbertTransform_eq_zero_of_not_exists]
    simpa only [hasHilbertTransformAt_congr_ae hfg] using h

/-! ### Linearity -/

/-- The truncations of the zero function vanish. GAPS 8.1, Synopsis 8.1. -/
@[simp]
theorem hilbertTruncated_zero (ε x : ℝ) : hilbertTruncated (0 : ℝ → E) ε x = 0 := by
  simp [hilbertTruncated]

/-- The principal value of the zero function is `0`. GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_zero (x : ℝ) : HasHilbertTransformAt (0 : ℝ → E) 0 x := by
  simp only [HasHilbertTransformAt, hilbertTruncated_zero]
  exact tendsto_const_nhds

/-- The Hilbert transform of the zero function is `0`. GAPS 8.1, Synopsis 8.1. -/
@[simp]
theorem hilbertTransform_zero : hilbertTransform (0 : ℝ → E) = 0 := by
  funext x
  exact (hasHilbertTransformAt_zero x).hilbertTransform_eq

/-- The truncations are odd in `f`. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_neg (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (-f) ε x = -hilbertTruncated f ε x := by
  simp only [hilbertTruncated, Pi.neg_apply, smul_neg, integral_neg]

/-- The principal value of `-f` is the negative of that of `f`. GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.neg {f : ℝ → E} {L : E} {x : ℝ}
    (h : HasHilbertTransformAt f L x) : HasHilbertTransformAt (-f) (-L) x := by
  simpa only [HasHilbertTransformAt, hilbertTruncated_neg] using Tendsto.neg h

/-- The truncations commute with scalar multiplication (no integrability needed).
GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (c • f) ε x = c • hilbertTruncated f ε x := by
  simp only [hilbertTruncated, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- The principal value of `c • f` is `c` times that of `f`. GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) {f : ℝ → E} {L : E} {x : ℝ}
    (h : HasHilbertTransformAt f L x) : HasHilbertTransformAt (c • f) (c • L) x := by
  simpa only [HasHilbertTransformAt, hilbertTruncated_const_smul] using Tendsto.const_smul h c

/-- Additivity of the truncations when both truncated integrals converge absolutely.
GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_add {f g : ℝ → E} {ε x : ℝ}
    (hf : IntegrableOn (fun y => (x - y)⁻¹ • f y) {y | ε < |x - y|})
    (hg : IntegrableOn (fun y => (x - y)⁻¹ • g y) {y | ε < |x - y|}) :
    hilbertTruncated (f + g) ε x = hilbertTruncated f ε x + hilbertTruncated g ε x := by
  simp only [hilbertTruncated, Pi.add_apply, smul_add, integral_add hf hg]

/-- Additivity of the principal value, when the truncated integrals of `f` and `g` converge
absolutely for all small `ε > 0` (for instance for `f, g ∈ Lᵖ`, `1 ≤ p < ∞`).
GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.add {f g : ℝ → E} {L M : E} {x : ℝ}
    (hf : HasHilbertTransformAt f L x) (hg : HasHilbertTransformAt g M x)
    (hfi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun y => (x - y)⁻¹ • f y) {y | ε < |x - y|})
    (hgi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun y => (x - y)⁻¹ • g y) {y | ε < |x - y|}) :
    HasHilbertTransformAt (f + g) (L + M) x := by
  refine (Tendsto.add hf hg).congr' ?_
  filter_upwards [hfi, hgi] with ε h₁ h₂
  exact (hilbertTruncated_add h₁ h₂).symm

/-! ### The truncations as convolution integrals -/

/-- The set `{y | ε < |x - y|}` is measurable. GAPS 8.1, Synopsis 8.1. -/
theorem measurableSet_lt_abs_sub (ε x : ℝ) : MeasurableSet {y : ℝ | ε < |x - y|} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The truncated integral as a convolution with the truncated kernel
`k_ε(t) = t⁻¹ 𝟙_{|t| > ε}`. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_eq_integral (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated f ε x =
      π⁻¹ • ∫ y, ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (x - y)) • f y := by
  rw [hilbertTruncated, ← integral_indicator (measurableSet_lt_abs_sub ε x)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases h : ε < |x - y| <;> simp [Set.indicator, h]

/-- The truncated kernel is odd. GAPS 8.9, Synopsis 8.9. -/
theorem indicator_inv_neg (ε t : ℝ) :
    {t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (-t) =
      -{t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) t := by
  by_cases h : ε < |t| <;> simp [Set.indicator, h, abs_neg]

/-- Scaling of the truncated kernel: `k_ε(u / a) = a • k_{aε}(u)` for `a > 0`.
GAPS 8.9, Synopsis 8.9. -/
theorem indicator_inv_div {a : ℝ} (ha : 0 < a) (ε u : ℝ) :
    {t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (u / a) =
      a * {t : ℝ | a * ε < |t|}.indicator (fun t => t⁻¹) u := by
  have hiff : ε < |u / a| ↔ a * ε < |u| := by
    rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha, mul_comm]
  by_cases h : a * ε < |u|
  · rw [Set.indicator_of_mem (show u / a ∈ {t : ℝ | ε < |t|} from hiff.2 h),
      Set.indicator_of_mem (show u ∈ {t : ℝ | a * ε < |t|} from h), inv_div, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem (show u / a ∉ {t : ℝ | ε < |t|} from mt hiff.1 h),
      Set.indicator_of_notMem (show u ∉ {t : ℝ | a * ε < |t|} from h), mul_zero]

/-! ### Translations, dilations and reflection (GAPS entry 8.9) -/

/-- The truncations commute with translations:
`H^{(ε)}[f(· - a)](x) = H^{(ε)} f (x - a)`. GAPS 8.9, Synopsis 8.9. -/
theorem hilbertTruncated_comp_sub (f : ℝ → E) (a ε x : ℝ) :
    hilbertTruncated (fun y => f (y - a)) ε x = hilbertTruncated f ε (x - a) := by
  rw [hilbertTruncated_eq_integral, hilbertTruncated_eq_integral]
  congr 1
  have h := integral_sub_right_eq_self
    (μ := volume) (fun y => ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (x - a - y)) • f y) a
  simp only [sub_sub_sub_cancel_right] at h
  exact h

/-- Synopsis 8.9: the Hilbert transform commutes with translations,
`H[f(· - a)](x) = Hf(x - a)`, pointwise at points of existence. King, *Hilbert Transforms*,
Vol. 1, (4.64), p. 155. GAPS 8.9. -/
theorem HasHilbertTransformAt.comp_sub {f : ℝ → E} {L : E} {a x : ℝ}
    (h : HasHilbertTransformAt f L (x - a)) :
    HasHilbertTransformAt (fun y => f (y - a)) L x := by
  simpa only [HasHilbertTransformAt, hilbertTruncated_comp_sub] using h

/-- The truncations under a dilation `a > 0`:
`H^{(ε)}[f(a ·)](x) = H^{(aε)} f (a x)`. GAPS 8.9, Synopsis 8.9. -/
theorem hilbertTruncated_comp_mul_left (f : ℝ → E) {a : ℝ} (ha : 0 < a) (ε x : ℝ) :
    hilbertTruncated (fun y => f (a * y)) ε x = hilbertTruncated f (a * ε) (a * x) := by
  rw [hilbertTruncated_eq_integral, hilbertTruncated_eq_integral]
  congr 1
  have h := Measure.integral_comp_mul_left
    (fun u => ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (x - u / a)) • f u) a
  have hx (y : ℝ) : x - a * y / a = x - y := by field_simp
  have hk (u : ℝ) : x - u / a = (a * x - u) / a := by field_simp
  simp only [hx] at h
  rw [h]
  have he (u : ℝ) : ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (x - u / a)) • f u =
      a • (({t : ℝ | a * ε < |t|}.indicator (fun t => t⁻¹) (a * x - u)) • f u) := by
    rw [hk, indicator_inv_div ha, mul_smul]
  simp_rw [he]
  rw [integral_smul, smul_smul, abs_inv, abs_of_pos ha, inv_mul_cancel₀ ha.ne', one_smul]

/-- Synopsis 8.9: the Hilbert transform commutes with dilations `a > 0`,
`H[f(a ·)](x) = Hf(a x)`, pointwise at points of existence. King, *Hilbert Transforms*,
Vol. 1, (4.70), p. 156. GAPS 8.9. -/
theorem HasHilbertTransformAt.comp_mul_left {f : ℝ → E} {L : E} {a x : ℝ} (ha : 0 < a)
    (h : HasHilbertTransformAt f L (a * x)) :
    HasHilbertTransformAt (fun y => f (a * y)) L x := by
  have hlim : Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul a |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos ha hε
  have h' := h.comp hlim
  simp only [Function.comp_def] at h'
  simpa only [HasHilbertTransformAt, hilbertTruncated_comp_mul_left f ha] using h'

/-- The truncations anticommute with the reflection: `H^{(ε)}[f(-·)](x) = -H^{(ε)} f (-x)`.
GAPS 8.9, Synopsis 8.9. -/
theorem hilbertTruncated_comp_neg (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (fun y => f (-y)) ε x = -hilbertTruncated f ε (-x) := by
  rw [hilbertTruncated_eq_integral, hilbertTruncated_eq_integral, ← smul_neg, ← integral_neg]
  congr 1
  have h := integral_neg_eq_self
    (fun y => ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (x + y)) • f y) volume
  simp only [← sub_eq_add_neg] at h
  rw [h]
  congr 1
  funext y
  rw [show x + y = -(-x - y) by ring, indicator_inv_neg, neg_smul]

/-- Synopsis 8.9: the Hilbert transform anticommutes with the reflection,
`H[f(-·)](x) = -Hf(-x)`, pointwise at points of existence. King, *Hilbert Transforms*, Vol. 1,
(4.75), p. 156. GAPS 8.9. -/
theorem HasHilbertTransformAt.comp_neg {f : ℝ → E} {L : E} {x : ℝ}
    (h : HasHilbertTransformAt f L (-x)) :
    HasHilbertTransformAt (fun y => f (-y)) (-L) x := by
  simpa only [HasHilbertTransformAt, hilbertTruncated_comp_neg] using Tendsto.neg h

/-! ### Absolute convergence of the truncations on `Lᵖ` (GAPS entry 8.1(a)) -/

/-- For `g ∈ Lᵖ`, `1 ≤ p < ∞`, and `ε > 0`, the function `t ↦ t⁻¹ • g t` is integrable on
`(ε, ∞)`. GAPS 8.1, Synopsis 8.1. -/
theorem integrableOn_Ioi_inv_smul_of_memLp {g : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hg : MemLp g p) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => t⁻¹ • g t) (Ioi ε) := by
  have h := MeasureTheory.integrableOn_Ioi_div_of_memLp (K := ℝ) hp hp' hg.norm hε
  refine h.mono' (measurable_inv.aestronglyMeasurable.smul hg.aestronglyMeasurable).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε < t)
  have ht0 : 0 < t := hε.trans ht
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, div_eq_inv_mul]
  simp

/-- The truncated kernel splits into its two half-line parts, the negative one written through
the reflection `t ↦ -t`. GAPS 8.1, Synopsis 8.1. -/
theorem indicator_inv_smul_eq (g : ℝ → E) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) t) • g t =
      (Ioi ε).indicator (fun s => s⁻¹ • g s) t -
        (Ioi ε).indicator (fun s => s⁻¹ • g (-s)) (-t) := by
  rcases lt_or_ge ε t with ht | ht
  · have h1 : ε < |t| := ht.trans_le (le_abs_self t)
    have h2 : -t ∉ Ioi ε := by simp only [mem_Ioi, not_lt]; linarith
    rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ε < |t|} from h1),
      Set.indicator_of_mem (show t ∈ Ioi ε from ht), Set.indicator_of_notMem h2, sub_zero]
  rcases lt_or_ge t (-ε) with ht' | ht'
  · have h1 : ε < |t| := by rw [abs_of_neg (by linarith)]; linarith
    have h2 : -t ∈ Ioi ε := by simp only [mem_Ioi]; linarith
    rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ε < |t|} from h1),
      Set.indicator_of_notMem (show t ∉ Ioi ε from not_lt.2 ht), Set.indicator_of_mem h2,
      neg_neg, inv_neg, neg_smul, zero_sub, neg_neg]
  · have h1 : ¬ ε < |t| := not_lt.2 (abs_le.2 ⟨ht', ht⟩)
    have h2 : -t ∉ Ioi ε := by simp only [mem_Ioi, not_lt]; linarith
    rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε < |t|} from h1),
      Set.indicator_of_notMem (show t ∉ Ioi ε from not_lt.2 ht), Set.indicator_of_notMem h2,
      zero_smul, sub_zero]

/-- For `g ∈ Lᵖ`, `1 ≤ p < ∞`, and `ε > 0`, `t ↦ k_ε(t) • g t` is integrable, where
`k_ε(t) = t⁻¹ 𝟙_{|t| > ε}`. GAPS 8.1, Synopsis 8.1. -/
theorem integrable_indicator_inv_smul_of_memLp {g : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hg : MemLp g p) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun t => ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) t) • g t := by
  have hneg : MemLp (fun s => g (-s)) p :=
    hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h₁ := (integrableOn_Ioi_inv_smul_of_memLp hp hp' hg hε).integrable_indicator
    measurableSet_Ioi
  have h₂ := ((integrableOn_Ioi_inv_smul_of_memLp hp hp' hneg hε).integrable_indicator
    measurableSet_Ioi).comp_neg
  simp only [indicator_inv_smul_eq g hε.le]
  exact h₁.sub h₂

/-- The indicator of the truncation set, as a convolution with the truncated kernel.
GAPS 8.1, Synopsis 8.1. -/
theorem indicator_lt_abs_sub_eq (f : ℝ → E) (ε x y : ℝ) :
    {y : ℝ | ε < |x - y|}.indicator (fun y => (x - y)⁻¹ • f y) y =
      ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) (x - y)) • f y := by
  by_cases h : ε < |x - y| <;> simp [Set.indicator, h]

/-- Synopsis 8.1(a): for `f ∈ Lᵖ(ℝ, E)`, `1 ≤ p < ∞`, `ε > 0` and every `x`, the function
`y ↦ f(y)/(x - y)` is integrable on `{y | ε < |x - y|}`; so the truncated integrals converge
absolutely. GAPS entry 8.1; Grafakos, Remark 5.1.2, p. 315. -/
theorem integrableOn_inv_sub_smul_of_memLp {f : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} := by
  rw [← integrable_indicator_iff (measurableSet_lt_abs_sub ε x)]
  have hsub : MemLp (fun t => f (x - t)) p :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have h := (integrable_indicator_inv_smul_of_memLp hp hp' hsub hε).comp_sub_left x
  simp only [sub_sub_cancel] at h
  exact h.congr (Eventually.of_forall fun y => (indicator_lt_abs_sub_eq f ε x y).symm)

/-- The case `p = 1` of `integrableOn_inv_sub_smul_of_memLp`. GAPS 8.1, Synopsis 8.1. -/
theorem integrableOn_inv_sub_smul_of_integrable {f : ℝ → E} (hf : Integrable f) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
  integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hf)
    x hε

/-- Additivity of the principal value on `Lᵖ`, `1 ≤ p < ∞`. GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.add_of_memLp {f g : ℝ → E} {L M : E} {x : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hq : 1 ≤ q) (hq' : q ≠ ∞) (hfp : MemLp f p) (hgq : MemLp g q)
    (hf : HasHilbertTransformAt f L x) (hg : HasHilbertTransformAt g M x) :
    HasHilbertTransformAt (f + g) (L + M) x := by
  refine hf.add hg ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  · exact integrableOn_inv_sub_smul_of_memLp hp hp' hfp x hε
  · exact integrableOn_inv_sub_smul_of_memLp hq hq' hgq x hε

/-- The symmetric-difference form of the truncations: for `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `ε > 0`,
`H^{(ε)} f (x) = π⁻¹ ∫_ε^∞ (f(x - t) - f(x + t))/t dt`. Grafakos, (5.1.5), p. 315.
GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_eq_integral_Ioi {f : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    hilbertTruncated f ε x = π⁻¹ • ∫ t in Ioi ε, t⁻¹ • (f (x - t) - f (x + t)) := by
  set g : ℝ → E := fun t => f (x - t)
  have hg : MemLp g p := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hneg : MemLp (fun s => g (-s)) p :=
    hg.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h₁ := integrableOn_Ioi_inv_smul_of_memLp hp hp' hg hε
  have h₂ := integrableOn_Ioi_inv_smul_of_memLp hp hp' hneg hε
  rw [hilbertTruncated_eq_integral]
  congr 1
  have hconv := integral_sub_left_eq_self
    (fun t => ({t : ℝ | ε < |t|}.indicator (fun t => t⁻¹) t) • g t) (μ := volume) x
  have hgx (y : ℝ) : g (x - y) = f y := by simp only [g, sub_sub_cancel]
  simp only [hgx] at hconv
  rw [hconv]
  simp only [indicator_inv_smul_eq g hε.le]
  rw [integral_sub (h₁.integrable_indicator measurableSet_Ioi)
      ((h₂.integrable_indicator measurableSet_Ioi).comp_neg),
    integral_neg_eq_self (fun t => (Ioi ε).indicator (fun s => s⁻¹ • g (-s)) t),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    ← integral_sub h₁ h₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [g, smul_sub, sub_neg_eq_add]

/-! ### Multiplication by powers of the variable (GAPS entry 8.9, synopsis 8.10) -/

/-- For integrable `f`, the integrals of `f` over the truncation sets `{y | ε < |x - y|}` tend
to `∫ f` as `ε → 0+`. GAPS 8.1, Synopsis 8.1. -/
theorem tendsto_setIntegral_lt_abs_sub {f : ℝ → E} (hf : Integrable f) (x : ℝ) :
    Tendsto (fun ε => ∫ y in {y : ℝ | ε < |x - y|}, f y) (𝓝[>] 0) (𝓝 (∫ y, f y)) := by
  simp only [← integral_indicator (measurableSet_lt_abs_sub _ x)]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun ε =>
      hf.aestronglyMeasurable.indicator (measurableSet_lt_abs_sub ε x)
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun y =>
      norm_indicator_le_norm_self _ _
  · filter_upwards [Measure.ae_ne volume x] with y hy
    have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hy))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε
    exact (Set.indicator_of_mem (show y ∈ {y : ℝ | ε < |x - y|} from hε) f).symm

/-- The truncations of `y • f y`: for integrable `f` and `ε > 0`,
`H^{(ε)}[y f](x) = x H^{(ε)} f (x) - π⁻¹ ∫_{|x - y| > ε} f`. GAPS 8.9, Synopsis 8.10. -/
theorem hilbertTruncated_smul_id {f : ℝ → E} (hf : Integrable f) (x : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    hilbertTruncated (fun y => y • f y) ε x =
      x • hilbertTruncated f ε x - π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, f y := by
  have hS := measurableSet_lt_abs_sub ε x
  have h₁ : IntegrableOn (fun y => x • ((x - y)⁻¹ • f y)) {y : ℝ | ε < |x - y|} :=
    (integrableOn_inv_sub_smul_of_integrable hf x hε).smul x
  have key : ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • y • f y =
      ∫ y in {y : ℝ | ε < |x - y|}, (x • ((x - y)⁻¹ • f y) - f y) := by
    refine setIntegral_congr_fun hS fun y (hy : ε < |x - y|) => ?_
    have hxy : x - y ≠ 0 := fun h => by simp [h] at hy; linarith
    have hc : (x - y)⁻¹ * y = x * (x - y)⁻¹ - 1 := by field_simp; ring
    rw [smul_smul, smul_smul, hc, sub_smul, one_smul]
  rw [hilbertTruncated, hilbertTruncated, key, integral_sub h₁ hf.integrableOn, integral_smul,
    smul_sub, smul_comm x π⁻¹]

/-- Synopsis 8.10, first moment rule: if `f` is integrable and `Hf(x)` exists, then so does
`H[y f](x)`, and `H[y f](x) = x Hf(x) - π⁻¹ ∫ f`. The source assumes in addition `f, x f ∈ Lᵖ`;
pointwise only the integrability of `f` is needed. King, *Hilbert Transforms*, Vol. 1,
(4.111), p. 160. GAPS 8.9. -/
theorem HasHilbertTransformAt.smul_id {f : ℝ → E} {L : E} {x : ℝ} (hf : Integrable f)
    (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun y => y • f y) (x • L - π⁻¹ • ∫ y, f y) x := by
  refine ((Tendsto.const_smul h x).sub
    ((tendsto_setIntegral_lt_abs_sub hf x).const_smul π⁻¹)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hilbertTruncated_smul_id hf x hε).symm

/-- Synopsis 8.10, higher moment rule: if `t ↦ tᵐ f(t)` is integrable for every `m < n` and
`Hf(x)` exists, then `H[tⁿ f](x) = xⁿ Hf(x) - π⁻¹ ∑_{k<n} xᵏ ∫ t^{n-1-k} f(t) dt`.
King, *Hilbert Transforms*, Vol. 1, (4.113), p. 161. GAPS 8.9. -/
theorem HasHilbertTransformAt.pow_smul {f : ℝ → E} {L : E} {x : ℝ} {n : ℕ}
    (hf : ∀ m < n, Integrable fun t => t ^ m • f t) (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun t => t ^ n • f t)
      (x ^ n • L - π⁻¹ • ∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have ih' := (ih fun m hm => hf m (hm.trans n.lt_succ_self)).smul_id
      (hf n n.lt_succ_self)
    have hfun : (fun t : ℝ => t • t ^ n • f t) = fun t => t ^ (n + 1) • f t := by
      funext t; rw [smul_smul, pow_succ']
    rw [hfun] at ih'
    convert ih' using 1
    simp only [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_smul]
    rw [show (∑ k ∈ Finset.range n, x ^ (k + 1) • ∫ t, t ^ (n - (k + 1)) • f t) =
        x • ∑ k ∈ Finset.range n, x ^ k • ∫ t, t ^ (n - 1 - k) • f t by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [smul_smul, pow_succ', Nat.sub_sub, add_comm 1 k]]
    module

/-! ### The maximal Hilbert transform -/

/-- The maximal Hilbert transform `H^{(*)} f (x) = sup_{ε > 0} |H^{(ε)} f (x)|`, extended-valued
so that the supremum carries no junk value. Synopsis 8.2; Grafakos, (5.1.31), p. 323. GAPS 8.2. -/
@[expose]
def maximalHilbertTransform (f : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  ⨆ ε > (0 : ℝ), ‖hilbertTruncated f ε x‖ₑ

/-- The defining formula of `maximalHilbertTransform`. GAPS 8.2, Synopsis 8.2. -/
theorem maximalHilbertTransform_def (f : ℝ → E) (x : ℝ) :
    maximalHilbertTransform f x = ⨆ ε > (0 : ℝ), ‖hilbertTruncated f ε x‖ₑ :=
  rfl

/-- Each truncation is bounded by the maximal Hilbert transform. GAPS 8.2, Synopsis 8.2. -/
theorem eNorm_hilbertTruncated_le_maximalHilbertTransform (f : ℝ → E) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : ‖hilbertTruncated f ε x‖ₑ ≤ maximalHilbertTransform f x :=
  le_iSup₂ (f := fun ε (_ : 0 < ε) => ‖hilbertTruncated f ε x‖ₑ) ε hε

/-- At a point where the principal value exists, it is bounded by the maximal Hilbert
transform. GAPS 8.2, Synopsis 8.2. -/
theorem HasHilbertTransformAt.eNorm_le_maximalHilbertTransform {f : ℝ → E} {L : E} {x : ℝ}
    (h : HasHilbertTransformAt f L x) : ‖L‖ₑ ≤ maximalHilbertTransform f x := by
  exact le_of_tendsto (Tendsto.eNorm h) (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) =>
    eNorm_hilbertTruncated_le_maximalHilbertTransform f hε x)

/-! ### Finite sums, reflection and parity -/

/-- The principal value of a finite sum is the sum of the principal values, when each truncated
integral converges absolutely for all small `ε > 0`. GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E}
    {L : ι → E} {x : ℝ} (hH : ∀ i ∈ s, HasHilbertTransformAt (f i) (L i) x)
    (hI : ∀ i ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|}) :
    HasHilbertTransformAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, L i) x := by
  refine (tendsto_finsetSum s hH).congr' ?_
  filter_upwards [(Finset.eventually_all s).2 hI] with ε hε
  simp only [hilbertTruncated, Finset.smul_sum, integral_finsetSum s hε]

/-- Reflection anticommutes with the principal value, in both directions:
`H[f(-·)](x) = -L` iff `Hf(-x) = L`. GAPS 8.9, Synopsis 8.9; King, *Hilbert Transforms*,
Vol. 1, (4.75), p. 156. -/
theorem hasHilbertTransformAt_comp_neg_iff {f : ℝ → E} {L : E} {x : ℝ} :
    HasHilbertTransformAt (fun y => f (-y)) (-L) x ↔ HasHilbertTransformAt f L (-x) := by
  simp only [HasHilbertTransformAt, hilbertTruncated_comp_neg]
  exact ⟨fun h => by simpa only [neg_neg] using h.neg, fun h => h.neg⟩

/-- An even function has an odd Hilbert transform, at points of existence.
GAPS 8.9, Synopsis 8.9. -/
theorem hasHilbertTransformAt_even_neg_iff {f : ℝ → E} (heven : Function.Even f) {L : E}
    {x : ℝ} : HasHilbertTransformAt f L x ↔ HasHilbertTransformAt f (-L) (-x) := by
  have hfun : (fun y => f (-y)) = f := funext heven
  simpa only [hfun, neg_neg] using hasHilbertTransformAt_comp_neg_iff (f := f) (L := -L) (x := x)

/-- An odd function has an even Hilbert transform, at points of existence.
GAPS 8.9, Synopsis 8.9. -/
theorem hasHilbertTransformAt_odd_neg_iff {f : ℝ → E} (hodd : Function.Odd f) {L : E}
    {x : ℝ} : HasHilbertTransformAt f L x ↔ HasHilbertTransformAt f L (-x) := by
  have hfun : (fun y => f (-y)) = -f := funext hodd
  have hneg : HasHilbertTransformAt (-f) (-L) x ↔ HasHilbertTransformAt f L x :=
    ⟨fun h => by simpa only [neg_neg] using h.neg, fun h => h.neg⟩
  rw [← hneg, ← hfun]
  exact hasHilbertTransformAt_comp_neg_iff

/-- The truncation set `{y | ε < |x - y|}` is the union of the two outer half-lines.
GAPS 8.1, Synopsis 8.1. -/
theorem setOf_lt_abs_sub_eq (x ε : ℝ) :
    {y : ℝ | ε < |x - y|} = Iio (x - ε) ∪ Ioi (x + ε) := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, neg_sub]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
    exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- The truncation set `{y | ε < |x - y|}` is the complement of `[x - ε, x + ε]`.
GAPS 8.1, Synopsis 8.1. -/
theorem setOf_lt_abs_sub_eq_compl_Icc (x ε : ℝ) :
    {y : ℝ | ε < |x - y|} = (Icc (x - ε) (x + ε))ᶜ := by
  rw [setOf_lt_abs_sub_eq]
  ext y
  simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_Icc, not_and_or, not_le]

/-! ### Real-valued functions -/

/-- The truncations commute with the coercion `ℝ → ℂ`. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_ofReal (f : ℝ → ℝ) (ε x : ℝ) :
    hilbertTruncated (fun t : ℝ => (f t : ℂ)) ε x = (hilbertTruncated (E := ℝ) f ε x : ℂ) := by
  simp only [hilbertTruncated, Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
    smul_eq_mul]

/-- The principal value of a real function, through the coercion `ℝ → ℂ`.
GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_ofReal_iff {f : ℝ → ℝ} {L x : ℝ} :
    HasHilbertTransformAt (fun t : ℝ => (f t : ℂ)) (L : ℂ) x ↔ HasHilbertTransformAt f L x := by
  simp only [HasHilbertTransformAt, hilbertTruncated_ofReal]
  exact Filter.tendsto_ofReal_iff

/-- If the complexified real function `f` has a principal value `L` at `x`, then `f` has the
principal value `Re L` there (in fact `L` is real). GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.re_of_ofReal {f : ℝ → ℝ} {L : ℂ} {x : ℝ}
    (h : HasHilbertTransformAt (fun t : ℝ => (f t : ℂ)) L x) :
    HasHilbertTransformAt f L.re x := by
  have h' := (Complex.continuous_re.tendsto L).comp h
  refine hasHilbertTransformAt_iff.2 ?_
  simpa only [Function.comp_def, hilbertTruncated_ofReal, Complex.ofReal_re] using h'

/-! ### The doubly truncated integrals -/

/-- The doubly truncated integrals commute with scalar multiplication. GAPS 8.15, Synopsis 8.15.
-/
theorem hilbertTruncatedSymm_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (ε R x : ℝ) :
    hilbertTruncatedSymm (c • f) ε R x = c • hilbertTruncatedSymm f ε R x := by
  simp only [hilbertTruncatedSymm, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- The doubly truncated integrals commute with the coercion `ℝ → ℂ`.
GAPS 8.15, Synopsis 8.15. -/
theorem hilbertTruncatedSymm_ofReal (f : ℝ → ℝ) (ε R x : ℝ) :
    hilbertTruncatedSymm (fun t => (f t : ℂ)) ε R x =
      (hilbertTruncatedSymm (E := ℝ) f ε R x : ℂ) := by
  simp only [hilbertTruncatedSymm, Complex.real_smul, ← Complex.ofReal_mul,
    integral_complex_ofReal, smul_eq_mul]

/-- The bounded symmetric truncation set `{u | ε < |u| ≤ R}` is measurable.
GAPS 8.15, Synopsis 8.15. -/
theorem measurableSet_abs_trunc (ε R : ℝ) :
    MeasurableSet {u : ℝ | ε < |u| ∧ |u| ≤ R} :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- The substitution `u = x - y` in a doubly truncated Hilbert integral.
GAPS 8.15, Synopsis 8.15. -/
theorem integral_hilbertKernel_sub (f : ℝ → E) (ε R x : ℝ) :
    ∫ y in {y | ε < |x - y| ∧ |x - y| ≤ R}, (x - y)⁻¹ • f y =
      ∫ u in {u | ε < |u| ∧ |u| ≤ R}, u⁻¹ • f (x - u) := by
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  have hS : MeasurableSet S := measurableSet_abs_trunc ε R
  have hs : MeasurableSet {y : ℝ | x - y ∈ S} :=
    hS.preimage (continuous_const.sub continuous_id).measurable
  have hpt : ∀ y, {y | x - y ∈ S}.indicator (fun y => (x - y)⁻¹ • f y) y =
      S.indicator (fun u => u⁻¹ • f (x - u)) (x - y) := by
    intro y
    by_cases hy : x - y ∈ S
    · rw [indicator_of_mem (by simpa [mem_ofPred_eq] using hy), indicator_of_mem hy,
        sub_sub_cancel]
    · rw [indicator_of_notMem (by simpa [mem_ofPred_eq] using hy), indicator_of_notMem hy]
  rw [show {y : ℝ | ε < |x - y| ∧ |x - y| ≤ R} = {y | x - y ∈ S} by
      ext y; simp only [S, mem_ofPred_eq], ← integral_indicator hs, funext hpt,
    integral_sub_left_eq_self _ volume x, integral_indicator hS]

/-- An odd integrand integrates to `0` on `{u | ε < |u| ≤ R}` (no integrability needed); from
TauCeti's `MeasureTheory.integral_eq_zero_of_odd`. GAPS 8.15, Synopsis 8.15. -/
theorem integral_abs_trunc_eq_zero_of_odd {g : ℝ → E} (hodd : Function.Odd g) (ε R : ℝ) :
    ∫ u in {u : ℝ | ε < |u| ∧ |u| ≤ R}, g u = 0 := by
  rw [← integral_indicator (measurableSet_abs_trunc ε R)]
  refine MeasureTheory.integral_eq_zero_of_odd fun u => ?_
  by_cases hu : u ∈ {u : ℝ | ε < |u| ∧ |u| ≤ R}
  · have hnu : -u ∈ {u : ℝ | ε < |u| ∧ |u| ≤ R} := by simpa only [mem_ofPred_eq, abs_neg] using hu
    rw [indicator_of_mem hnu, indicator_of_mem hu]; exact hodd u
  · have hnu : -u ∉ {u : ℝ | ε < |u| ∧ |u| ≤ R} := by simpa only [mem_ofPred_eq, abs_neg] using hu
    rw [indicator_of_notMem hnu, indicator_of_notMem hu, neg_zero]

/-- Every doubly truncated Hilbert integral of a constant vanishes. GAPS 8.15, Synopsis 8.15. -/
theorem hilbertTruncatedSymm_const (c : E) (ε R x : ℝ) :
    hilbertTruncatedSymm (fun _ : ℝ => c) ε R x = 0 := by
  rw [hilbertTruncatedSymm_def, integral_hilbertKernel_sub,
    integral_abs_trunc_eq_zero_of_odd (fun u => by simp only [inv_neg, neg_smul]), smul_zero]

end SFIT.Hilbert

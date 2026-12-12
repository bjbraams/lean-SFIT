/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Basic.Associated
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import DLMF.Legendre.HarmonicsTools
import DLMF.Hypergeometric.Basic.CutPlane

/-!
# Conical functions and the Mehler–Fock and Olevskii transforms: definitions

The kernels and transforms of synopsis section 12, with lean-DLMF's Legendre functions used
directly, in DLMF normalization:

* the conical function `P_{-1/2+iτ}(x) = 𝐅(1/2 - iτ, 1/2 + iτ; 1; (1-x)/2)` is lean-DLMF's
  `DLMF.Legendre.legendreP (-1/2 + iτ) x`; for `-1 < x < 1` the same formula is the Ferrers
  conical function `𝖯_{-1/2+iτ}(x)` (lean-DLMF's `DLMF.Legendre.conicalP τ 0 x`);
* `P^{-m}_{-1/2+iτ}(x)` is lean-DLMF's `DLMF.Legendre.associatedP (-1/2 + iτ) (-m) x`;
* the Olevskii kernel `Γ(2a) ₂F₁(a+iτ, a-iτ; 2a; -y)` uses lean-DLMF's regularized Gauss function
  continued to `ℂ ∖ [1, ∞)`.

The Mehler–Fock transform `𝓟f(τ) = ∫₁^∞ f(x) P_{-1/2+iτ}(x) dx` is Sneddon (7-6-16), p. 392,
and Lebedev (8.9.2), p. 221; its order-`m` version is Sneddon (7-13-1), p. 415. lean-DLMF's
`DLMF.Legendre.mehlerFockTransform` is the inverse direction with a generalized weight and is
not used here. The Olevskii transform is Yakubovich–Luchko, Corollary 7.4, p. 136.

## Main results

* `SFIT.IndexTransforms.conicalP_eq_conicalP_ferrers`: agreement with the Ferrers conical
  function on `(-1, 1)`.
* `SFIT.IndexTransforms.conj_conicalP`, `im_conicalP`: the conical function is real for `x > -1`.
* `SFIT.IndexTransforms.conicalP_neg`: evenness in `τ` for `x > -1`.
* `SFIT.IndexTransforms.olevskiiKernel_half`: at `a = 1/2` the Olevskii kernel is
  `P_{-1/2+iτ}(1 + 2y)` (GAPS 12.9).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real ENNReal ComplexConjugate

noncomputable section

namespace SFIT.IndexTransforms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **conical function** `P_{-1/2+iτ}(x)` (synopsis 12.1; Sneddon (7-4-1), p. 381), lean-DLMF's
Legendre function `legendreP (-1/2 + iτ) x = 𝐅(1/2 - iτ, 1/2 + iτ; 1; (1-x)/2)`. For `x > 1` it
is the conical function of the Mehler–Fock transform and for `-1 < x < 1` the Ferrers conical
function `𝖯_{-1/2+iτ}(x)`; for `x ≤ -1` the argument `(1-x)/2 ≥ 1` lies on lean-DLMF's branch cut
and the value is not used. GAPS 12.1. -/
@[expose]
def conicalP (τ x : ℝ) : ℂ := DLMF.Legendre.legendreP (-1 / 2 + τ * I) x

/-- The conical degree on the principal branch is `-1/2 + iτ`. GAPS 12.1, Synopsis 12.1;
Sneddon (7-4-1), p. 381. -/
theorem conicalP_def (τ x : ℝ) : conicalP τ x = DLMF.Legendre.legendreP (-1 / 2 + τ * I) x :=
  rfl

/-- The argument `(1-x)/2` lies in the cut plane `ℂ ∖ [1, ∞)` exactly when `x > -1`. GAPS 12.1,
Synopsis 12.1. -/
theorem one_sub_div_two_mem_cutPlane {x : ℝ} (hx : -1 < x) :
    ((1 - (x : ℂ)) / 2) ∈ DLMF.Hypergeometric.cutPlane := by
  rw [DLMF.Hypergeometric.mem_cutPlane]
  have : (1 : ℂ) - (1 - (x : ℂ)) / 2 = (((1 + x) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact ofReal_mem_slitPlane.mpr (by linarith)

/-- **Agreement with the Ferrers conical function**: for `-1 < x < 1`,
`P_{-1/2+iτ}(x) = 𝖯_{-1/2+iτ}(x)`, lean-DLMF's `conicalP τ 0 x`. GAPS 12.6, Synopsis 12.6; Sneddon,
p. 392. -/
theorem conicalP_eq_conicalP_ferrers (τ : ℝ) {x : ℝ} (hx : -1 < x) (hx' : x < 1) :
    conicalP τ x = DLMF.Legendre.conicalP τ 0 x := by
  have h1 : (1 - x) ≠ 0 := by linarith
  rw [conicalP_def, DLMF.Legendre.conicalP_def, DLMF.Legendre.legendreP_def,
    DLMF.Legendre.ferrersP_def, ofReal_zero, neg_zero, zero_div, cpow_zero, one_mul, sub_zero,
    DLMF.Hypergeometric.regularizedGaussHypergeometric_symm _ _ _
      (one_sub_div_two_mem_cutPlane hx)]
  congr 1 <;> ring

/-- **Conjugation symmetry of the conical function**: for `x > -1`,
`conj P_{-1/2+iτ}(x) = P_{-1/2+iτ}(x)`. GAPS 12.1, Synopsis 12.1. -/
theorem conj_conicalP (τ : ℝ) {x : ℝ} (hx : -1 < x) : conj (conicalP τ x) = conicalP τ x := by
  have hz := one_sub_div_two_mem_cutPlane hx
  have harg : conj ((1 - (x : ℂ)) / 2) = (1 - (x : ℂ)) / 2 := by
    apply Complex.ext <;> simp [Complex.conj_ofNat]
  rw [conicalP_def, DLMF.Legendre.legendreP_def,
    DLMF.Legendre.conj_regularizedGaussHypergeometric _ _ _ hz, harg,
    DLMF.Hypergeometric.regularizedGaussHypergeometric_symm _ _ _ hz]
  congr 1 <;> apply Complex.ext <;> simp [Complex.conj_ofNat] <;> ring

/-- **Realness of the conical function**: for `x > -1`, `Im P_{-1/2+iτ}(x) = 0`. GAPS 12.1,
Synopsis 12.1; Sneddon (7-4-1), p. 381. -/
theorem im_conicalP (τ : ℝ) {x : ℝ} (hx : -1 < x) : (conicalP τ x).im = 0 :=
  conj_eq_iff_im.mp (conj_conicalP τ hx)

/-- The conical function is the real number `Re P_{-1/2+iτ}(x)` for `x > -1`. GAPS 12.1,
Synopsis 12.1. -/
theorem ofReal_re_conicalP (τ : ℝ) {x : ℝ} (hx : -1 < x) :
    ((conicalP τ x).re : ℂ) = conicalP τ x :=
  conj_eq_iff_re.mp (conj_conicalP τ hx)

/-- **Evenness in the index**: for `x > -1`, `P_{-1/2-iτ}(x) = P_{-1/2+iτ}(x)`. GAPS 12.1,
Synopsis 12.1; Sneddon (7-4-1), p. 381. -/
theorem conicalP_neg (τ : ℝ) {x : ℝ} (hx : -1 < x) : conicalP (-τ) x = conicalP τ x := by
  rw [conicalP_def, conicalP_def, DLMF.Legendre.legendreP_def, DLMF.Legendre.legendreP_def,
    DLMF.Hypergeometric.regularizedGaussHypergeometric_symm _ _ _
      (one_sub_div_two_mem_cutPlane hx)]
  push_cast
  congr 1 <;> ring

/-- The associated conical function `P^{-m}_{-1/2+iτ}(x)` (synopsis 12.1, 12.8; Sneddon
(7-13-1), p. 415), lean-DLMF's `associatedP (-1/2 + iτ) (-m) x`, used for `x > 1`. GAPS 12.1. -/
@[expose]
def conicalPOrder (m : ℕ) (τ x : ℝ) : ℂ :=
  DLMF.Legendre.associatedP (-1 / 2 + τ * I) (-(m : ℂ)) x

/-- The associated kernel indexed by `m` uses Legendre order `-m`. GAPS 12.8, Synopsis 12.8;
Sneddon (7-13-1), p. 415. -/
theorem conicalPOrder_def (m : ℕ) (τ x : ℝ) :
    conicalPOrder m τ x = DLMF.Legendre.associatedP (-1 / 2 + τ * I) (-(m : ℂ)) x :=
  rfl

/-- The **Mehler–Fock transform**: `𝓟f(τ) = ∫₁^∞ f(x) P_{-1/2+iτ}(x) dx`, a Bochner integral with
the junk value `0` where the integrand is not integrable on `(1, ∞)`. GAPS 12.2. Synopsis 12.2;
Sneddon (7-6-16), p. 392; Lebedev (8.9.2), p. 221. -/
@[expose]
def mehlerFock (f : ℝ → E) (τ : ℝ) : E :=
  ∫ x in Ioi 1, conicalP τ x • f x

/-- The Mehler–Fock integral pairs the data with the conical function on `x > 1`. GAPS 12.2,
Synopsis 12.2; Sneddon (7-6-16), p. 392. -/
theorem mehlerFock_def (f : ℝ → E) (τ : ℝ) :
    mehlerFock f τ = ∫ x in Ioi 1, conicalP τ x • f x :=
  rfl

/-- The Mehler–Fock transform is even in `τ` (synopsis 12.1). GAPS 12.1. -/
@[simp]
theorem mehlerFock_neg (f : ℝ → E) (τ : ℝ) : mehlerFock f (-τ) = mehlerFock f τ :=
  setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    rw [conicalP_neg τ (by linarith [mem_Ioi.mp hx])]

/-- The **Mehler–Fock transform of order `m`**: `𝓟_m f(τ) = ∫₁^∞ f(x) P^{-m}_{-1/2+iτ}(x) dx`, with
the junk value `0` off integrability. GAPS 12.8. Synopsis 12.8; Sneddon (7-13-1), p. 415. -/
@[expose]
def mehlerFockOrder (m : ℕ) (f : ℝ → E) (τ : ℝ) : E :=
  ∫ x in Ioi 1, conicalPOrder m τ x • f x

/-- The order-`m` transform integrates against the associated conical kernel. GAPS 12.8,
Synopsis 12.8; Sneddon (7-13-1), p. 415. -/
theorem mehlerFockOrder_def (m : ℕ) (f : ℝ → E) (τ : ℝ) :
    mehlerFockOrder m f τ = ∫ x in Ioi 1, conicalPOrder m τ x • f x :=
  rfl

/-- The Plancherel measure `τ tanh(πτ) dτ` on `(0, ∞)` of the Mehler–Fock transform
(synopsis 12.3; Sneddon (7-7-1), p. 394). GAPS 12.3. -/
@[expose]
def mehlerFockWeight : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun τ => ENNReal.ofReal (τ * Real.tanh (π * τ))

/-- The Mehler–Fock spectral density is `τ tanh(πτ)` for positive indices. GAPS 12.3, Synopsis 12.3;
Sneddon (7-7-1), p. 394. -/
theorem mehlerFockWeight_def :
    mehlerFockWeight =
      (volume.restrict (Ioi 0)).withDensity fun τ => ENNReal.ofReal (τ * Real.tanh (π * τ)) :=
  rfl

/-- The **Olevskii kernel** `₂F₁(a+iτ, a-iτ; 2a; -y)` (synopsis 12.9; Yakubovich–Luchko,
Corollary 7.4, p. 136), written as `Γ(2a) 𝐅(a+iτ, a-iτ; 2a; -y)` with lean-DLMF's regularized
Gauss function. It is the Gauss function for `a > 0` and `y ≥ 0`, where `-y` lies in the cut
plane; other values are not used. GAPS 12.9. -/
@[expose]
def olevskiiKernel (a τ y : ℝ) : ℂ :=
  Gamma (2 * a) * DLMF.Hypergeometric.regularizedGaussHypergeometric (a + τ * I) (a - τ * I)
    (2 * a) (-y)

/-- The Olevskii kernel restores the factor `Γ(2a)` in the regularized Gauss function. GAPS 12.9,
Synopsis 12.9; Yakubovich–Luchko, Corollary 7.4, p. 136. -/
theorem olevskiiKernel_def (a τ y : ℝ) :
    olevskiiKernel a τ y = Gamma (2 * a) *
      DLMF.Hypergeometric.regularizedGaussHypergeometric (a + τ * I) (a - τ * I) (2 * a) (-y) :=
  rfl

/-- **The Olevskii kernel at `a = 1/2`**: for `y ≥ 0`,
`₂F₁(1/2+iτ, 1/2-iτ; 1; -y) = P_{-1/2+iτ}(1 + 2y)`. GAPS 12.9, Synopsis 12.9; Yakubovich–Luchko,
Corollary 7.4, p. 136. -/
theorem olevskiiKernel_half (τ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    olevskiiKernel (1 / 2) τ y = conicalP τ (1 + 2 * y) := by
  have hz := one_sub_div_two_mem_cutPlane (x := 1 + 2 * y) (by linarith)
  rw [olevskiiKernel_def, conicalP_def, DLMF.Legendre.legendreP_def,
    DLMF.Hypergeometric.regularizedGaussHypergeometric_symm _ _ _ hz]
  push_cast
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, Gamma_one, one_mul]
  congr 1 <;> ring

/-- The **Olevskii transform**: `∫₀^∞ ₂F₁(a+iτ, a-iτ; 2a; -y) f(y) dy` as a Bochner integral, with
the junk value `0` off integrability; the `L²` transform is its limit in mean. GAPS 12.9.
Synopsis 12.9; Yakubovich–Luchko, Corollary 7.4, p. 136. -/
@[expose]
def olevskii (a : ℝ) (f : ℝ → E) (τ : ℝ) : E :=
  ∫ y in Ioi 0, olevskiiKernel a τ y • f y

/-- The Olevskii transform integrates the hypergeometric kernel over `y > 0`. GAPS 12.9,
Synopsis 12.9; Yakubovich–Luchko, Corollary 7.4, p. 136. -/
theorem olevskii_def (a : ℝ) (f : ℝ → E) (τ : ℝ) :
    olevskii a f τ = ∫ y in Ioi 0, olevskiiKernel a τ y • f y :=
  rfl

/-- The Plancherel measure `(π² Γ(2a)²)⁻¹ τ sinh(2πτ) |Γ(a+iτ)|⁴ dτ` on `(0, ∞)` of the
Olevskii transform (synopsis 12.9; Yakubovich–Luchko (7.141), p. 136). GAPS 12.9. -/
@[expose]
def olevskiiWeight (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun τ => ENNReal.ofReal
    ((π ^ 2 * Real.Gamma (2 * a) ^ 2)⁻¹ * τ * Real.sinh (2 * π * τ) * ‖Gamma (a + τ * I)‖ ^ 4)

/-- The Olevskii density contains the fourth power of the modulus of `Γ(a+iτ)`. GAPS 12.9,
Synopsis 12.9; Yakubovich–Luchko (7.141), p. 136. -/
theorem olevskiiWeight_def (a : ℝ) :
    olevskiiWeight a = (volume.restrict (Ioi 0)).withDensity fun τ => ENNReal.ofReal
      ((π ^ 2 * Real.Gamma (2 * a) ^ 2)⁻¹ * τ * Real.sinh (2 * π * τ) *
        ‖Gamma (a + τ * I)‖ ^ 4) :=
  rfl

end SFIT.IndexTransforms

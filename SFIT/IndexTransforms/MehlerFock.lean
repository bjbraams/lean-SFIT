/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DLMF.Bessel.Basic.Definitions

/-!
# The Mehler–Fock transform: inversion, Plancherel, transform pairs and order `m`

GAPS entries 12.2, 12.3, 12.6 (family 12.6, 12.7) and 12.8; synopsis 12.2, 12.3, 12.6, 12.7,
12.8. Sources: Sneddon, §7.6–7.7, pp. 389–398, and §7.13, pp. 415–417; Lebedev, §8.12,
pp. 228–231; Yakubovich–Luchko, §7.5.

The `L²` operator of GAPS (`mehlerFockL2`) is not defined in this round; the Plancherel theorem
is stated as the existence of a linear isometric equivalence agreeing almost everywhere with the
integral transform on the dense class where it converges absolutely.

## Main results

* `SFIT.IndexTransforms.Gamma_mul_Gamma_conical`,
  `SFIT.IndexTransforms.mul_sinh_mul_Gamma_mul_Gamma` (12.8, proved).
* `SFIT.IndexTransforms.tendsto_mehlerFock_inversion` (12.2), Plancherel and Parseval (12.3),
  the transform pairs of 12.6–12.7, the order-`m` connection and inversion of 12.8 (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology ContDiff

noncomputable section

namespace SFIT.IndexTransforms

/-- **Mehler–Fock inversion theorem** (GAPS 12.2; synopsis 12.2; Lebedev (8.12.3), p. 229;
Sneddon (7-6-17), p. 392): let `f` satisfy `∫₁^a |f(x)| (x - 1)^{-3/4} dx < ∞` and
`∫_a^∞ |f(x)| x^{-1/2} log x dx < ∞` for every `a > 1`, let `x > 1`, and let `f` have bounded
variation on a neighbourhood of `x`, with one-sided limits `f(x±)`. Then
`lim_{T→∞} ∫₀^T τ tanh(πτ) P_{-1/2+iτ}(x) 𝓟f(τ) dτ = ½[f(x+) + f(x-)]`. -/
theorem tendsto_mehlerFock_inversion {f : ℝ → ℂ}
    (h₁ : ∀ a > 1, IntegrableOn (fun x => (((x - 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) * f x)
      (Ioc 1 a))
    (h₂ : ∀ a > 1, IntegrableOn (fun x => ((x ^ (-(1 / 2 : ℝ)) * Real.log x : ℝ) : ℂ) * f x)
      (Ioi a))
    {x : ℝ} (hx : 1 < x) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (x - δ) (x + δ)))
    {fm fp : ℂ} (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun T => ∫ τ in (0 : ℝ)..T,
        τ * Real.tanh (π * τ) * conicalP τ x * mehlerFock f τ) atTop
      (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- **Mehler–Fock inversion, second form** (GAPS 12.2; synopsis 12.2; Sneddon, p. 392): the
conclusion of `tendsto_mehlerFock_inversion` holds if `∫₁^∞ |f(x)| (x + 1)^{-1/2} dx < ∞` and
`f` has bounded variation near `x > 1`. -/
theorem tendsto_mehlerFock_inversion' {f : ℝ → ℂ}
    (h : IntegrableOn (fun x => (((x + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f x) (Ioi 1))
    {x : ℝ} (hx : 1 < x) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (x - δ) (x + δ)))
    {fm fp : ℂ} (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun T => ∫ τ in (0 : ℝ)..T,
        τ * Real.tanh (π * τ) * conicalP τ x * mehlerFock f τ) atTop
      (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- **Plancherel theorem for the Mehler–Fock transform** (GAPS 12.3; synopsis 12.3; Sneddon
(7-7-1), p. 394): there is a linear isometry of `L²(1, ∞)` onto `L²((0,∞), τ tanh(πτ) dτ)` which
equals `𝓟f` almost everywhere whenever `∫₁^∞ |P_{-1/2}(x)| ‖f(x)‖ dx < ∞`. -/
theorem exists_mehlerFock_linearIsometryEquiv :
    ∃ T : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 mehlerFockWeight,
      ∀ f : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ))),
        IntegrableOn (fun x => ‖conicalP 0 x‖ * ‖f x‖) (Ioi 1) →
          (T f : ℝ → ℂ) =ᵐ[mehlerFockWeight] mehlerFock f := by
  sorry

/-- **Parseval relation for the Mehler–Fock transform** (GAPS 12.3; synopsis 12.3; Sneddon
(7-7-2), p. 394): let `0 ≤ δ < π`, `∫₁^∞ |P_{-1/2}| ‖g‖ < ∞`,
`∫₀^∞ τ e^{(π-δ)τ} ‖𝓟f(τ)‖ dτ < ∞`, and let `f` be the absolutely convergent inverse transform
of `𝓟f` on `(1, ∞)`. Then `∫₁^∞ f g dx = ∫₀^∞ τ tanh(πτ) 𝓟f(τ) 𝓟g(τ) dτ`. -/
theorem integral_mul_eq_integral_mehlerFock_mul {f g : ℝ → ℂ} {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < π)
    (hg : IntegrableOn (fun x => ‖conicalP 0 x‖ * ‖g x‖) (Ioi 1))
    (hF : IntegrableOn (fun τ => τ * Real.exp ((π - δ) * τ) * ‖mehlerFock f τ‖) (Ioi 0))
    (hf : ∀ x ∈ Ioi (1 : ℝ), f x = ∫ τ in Ioi (0 : ℝ),
      τ * Real.tanh (π * τ) * conicalP τ x * mehlerFock f τ) :
    ∫ x in Ioi (1 : ℝ), f x * g x =
      ∫ τ in Ioi (0 : ℝ), τ * Real.tanh (π * τ) * mehlerFock f τ * mehlerFock g τ := by
  sorry

/-- **Laplace transform of the conical function** (GAPS 12.6(a); synopsis 12.6; Sneddon
(7-6-21), p. 393): for `Re a > 0` and real `τ`,
`∫₁^∞ e^{-ax} P_{-1/2+iτ}(x) dx = (2/(πa))^{1/2} K_{iτ}(a)`. -/
theorem integral_exp_mul_conicalP {a : ℂ} (ha : 0 < a.re) (τ : ℝ) :
    ∫ x in Ioi (1 : ℝ), exp (-a * x) * conicalP τ x =
      (2 / (π * a)) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselK (τ * I) a := by
  sorry

/-- **Stieltjes transform of the conical function** (GAPS 12.6(b); synopsis 12.6; Sneddon
(7-6-22), p. 393): for `-1 < t < 1` and real `τ`,
`∫₁^∞ (x + t)^{-1} P_{-1/2+iτ}(x) dx = π sech(πτ) 𝖯_{-1/2+iτ}(t)`. -/
theorem integral_inv_add_mul_conicalP {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (τ : ℝ) :
    ∫ x in Ioi (1 : ℝ), conicalP τ x / (x + t) = π / Real.cosh (π * τ) * conicalP τ t := by
  sorry

/-- **Index expansion of `(x + cos β)^{-1/2}`** (GAPS 12.6(c); synopsis 12.6; Sneddon
(7-6-23), p. 393): for `|β| < π` and `x > 1`,
`(x + cos β)^{-1/2} = √2 ∫₀^∞ cosh(βτ) sech(πτ) P_{-1/2+iτ}(x) dτ`. -/
theorem inv_sqrt_add_cos_eq_integral {β x : ℝ} (hβ : |β| < π) (hx : 1 < x) :
    ((Real.sqrt (x + Real.cos β))⁻¹ : ℂ) = Real.sqrt 2 * ∫ τ in Ioi (0 : ℝ),
      Real.cosh (β * τ) / Real.cosh (π * τ) * conicalP τ x := by
  sorry

/-- **Abel-type integral of the conical function** (GAPS 12.6(d); synopsis 12.6; Sneddon
(7-6-24), p. 393): for `t > 0` and `τ ≠ 0`,
`∫₁^{cosh t} (cosh t - x)^{-1/2} P_{-1/2+iτ}(x) dx = √2 τ^{-1} sin(tτ)`. -/
theorem integral_inv_sqrt_cosh_sub_mul_conicalP {t : ℝ} (ht : 0 < t) {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ x in (1 : ℝ)..Real.cosh t, conicalP τ x / Real.sqrt (Real.cosh t - x) =
      Real.sqrt 2 * Real.sin (t * τ) / τ := by
  sorry

/-- **Index integral of two conical functions** (GAPS 12.6(e); synopsis 12.7; Sneddon
(7-7-4), p. 395): for `x > 1` and `-1 < t < 1`,
`π ∫₀^∞ τ sinh(πτ) cosh^{-2}(πτ) P_{-1/2+iτ}(x) 𝖯_{-1/2+iτ}(t) dτ = (x + t)^{-1}`. -/
theorem integral_mul_sinh_div_cosh_sq_mul_conicalP {x t : ℝ} (hx : 1 < x)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    π * ∫ τ in Ioi (0 : ℝ), τ * Real.sinh (π * τ) / Real.cosh (π * τ) ^ 2 *
      conicalP τ x * conicalP τ t = 1 / (x + t) := by
  sorry

/-- **Index integral of two Ferrers conical functions** (GAPS 12.6(e); synopsis 12.7; Sneddon
(7-7-5), p. 395): for `-1 < s, t < 1` with `s ≠ t`,
`∫₀^∞ τ sinh(πτ) cosh^{-3}(πτ) 𝖯_{-1/2+iτ}(s) 𝖯_{-1/2+iτ}(t) dτ =
(π²(t - s))^{-1} log((1 + t)/(1 + s))`. -/
theorem integral_mul_sinh_div_cosh_cube_mul_conicalP {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hst : s ≠ t) :
    ∫ τ in Ioi (0 : ℝ), τ * Real.sinh (π * τ) / Real.cosh (π * τ) ^ 3 *
      conicalP τ s * conicalP τ t =
        Real.log ((1 + t) / (1 + s)) / (π ^ 2 * (t - s)) := by
  sorry

/-- The diagonal case `s = t` of `integral_mul_sinh_div_cosh_cube_mul_conicalP` (GAPS 12.6(e);
synopsis 12.7; Sneddon, p. 395): the value is `(π²(1 + s))^{-1}`. -/
theorem integral_mul_sinh_div_cosh_cube_mul_conicalP_self {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∫ τ in Ioi (0 : ℝ), τ * Real.sinh (π * τ) / Real.cosh (π * τ) ^ 3 *
      conicalP τ s * conicalP τ s = 1 / (π ^ 2 * (1 + s)) := by
  sorry

/-- The Gamma product on the conical line (GAPS 12.8; synopsis 12.8): for `m ∈ ℕ` and real `τ`,
`Γ(½ + m + iτ) Γ(½ + m - iτ) = (π / cosh(πτ)) ∏_{k=0}^{m-1} (τ² + (k + ½)²)`, by the
reflection formula and the recurrence. -/
theorem Gamma_mul_Gamma_conical (m : ℕ) (τ : ℝ) :
    Gamma (1 / 2 + m + τ * I) * Gamma (1 / 2 + m - τ * I) =
      π / Real.cosh (π * τ) * ∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2) := by
  induction m with
  | zero =>
    have h := Gamma_mul_Gamma_one_sub (1 / 2 + τ * I)
    have hs : sin (π * (1 / 2 + τ * I)) = Real.cosh (π * τ) := by
      rw [mul_add, sin_add, ← mul_assoc, sin_mul_I, cos_mul_I, show (π : ℂ) * (1 / 2) =
        ((π / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin, ← ofReal_cos, Real.sin_pi_div_two,
        Real.cos_pi_div_two, ofReal_cosh]
      push_cast
      ring
    rw [hs, show (1 : ℂ) - (1 / 2 + τ * I) = 1 / 2 - τ * I by ring] at h
    simpa using h
  | succ m ih =>
    have h1 : (1 / 2 + m + τ * I : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    have h2 : (1 / 2 + m - τ * I : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    rw [show (1 / 2 + ((m + 1 : ℕ) : ℂ) + τ * I) = (1 / 2 + m + τ * I) + 1 by push_cast; ring,
      show (1 / 2 + ((m + 1 : ℕ) : ℂ) - τ * I) = (1 / 2 + m - τ * I) + 1 by push_cast; ring,
      Gamma_add_one _ h1, Gamma_add_one _ h2, Finset.prod_range_succ]
    linear_combination ((1 / 2 + m + τ * I) * (1 / 2 + m - τ * I)) * ih -
      (τ : ℂ) ^ 2 * (π / Real.cosh (π * τ) *
        ∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)) * I_sq

/-- **Plancherel weight of order `m`** (GAPS 12.8; synopsis 12.8; Sneddon (7-13-5), p. 416):
for `m ∈ ℕ` and real `τ`, `π^{-1} τ sinh(πτ) Γ(½ + m + iτ) Γ(½ + m - iτ) = τ tanh(πτ) w_m(τ)`,
`w_m(τ) = ∏_{k=0}^{m-1} (τ² + (k + ½)²)`. -/
theorem mul_sinh_mul_Gamma_mul_Gamma (m : ℕ) (τ : ℝ) :
    τ / π * Real.sinh (π * τ) * Gamma (1 / 2 + m + τ * I) * Gamma (1 / 2 + m - τ * I) =
      τ * Real.tanh (π * τ) *
        ∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2) := by
  have hc : (Real.cosh (π * τ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_assoc _ (Gamma _), Gamma_mul_Gamma_conical, Real.tanh_eq_sinh_div_cosh, ofReal_div]
  set P := ∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)
  field_simp

/-- **Positive and negative orders** (GAPS 12.8; synopsis 12.8; DLMF 14.9.11 at integer
order): for `m ∈ ℕ`, real `τ` and `x > 1`,
`P^m_{-1/2+iτ}(x) = (-1)^m w_m(τ) P^{-m}_{-1/2+iτ}(x)`. -/
theorem associatedP_conical_pos_order (m : ℕ) (τ : ℝ) {x : ℝ} (hx : 1 < x) :
    DLMF.Legendre.associatedP (-1 / 2 + τ * I) m x =
      (-1) ^ m * (∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)) *
        conicalPOrder m τ x := by
  sorry

/-- **Inversion of the order-`m` transform** (GAPS 12.8; synopsis 12.8; Sneddon (7-13-4),
p. 416, on the class `C_c^∞(1, ∞)` proposed in GAPS): for `f` smooth with compact support in
`(1, ∞)` and `x > 1`, `f(x) = ∫₀^∞ τ tanh(πτ) w_m(τ) P^{-m}_{-1/2+iτ}(x) 𝓟_m f(τ) dτ`. -/
theorem mehlerFockOrder_inversion (m : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 1) {x : ℝ} (hx : 1 < x) :
    ∫ τ in Ioi (0 : ℝ), (τ * Real.tanh (π * τ) : ℂ) *
      (∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)) *
        conicalPOrder m τ x * mehlerFockOrder m f τ = f x := by
  sorry

/-- **Parseval relation of order `m`** (GAPS 12.8; synopsis 12.8; Sneddon (7-13-6), p. 416):
for `f, g` smooth with compact support in `(1, ∞)`,
`∫₁^∞ f g dx = ∫₀^∞ τ tanh(πτ) w_m(τ) 𝓟_m f(τ) 𝓟_m g(τ) dτ`. -/
theorem integral_mul_eq_integral_mehlerFockOrder_mul (m : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ioi 1)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 1) :
    ∫ x in Ioi (1 : ℝ), f x * g x =
      ∫ τ in Ioi (0 : ℝ), (τ * Real.tanh (π * τ) : ℂ) *
        (∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)) *
          mehlerFockOrder m f τ * mehlerFockOrder m g τ := by
  sorry

end SFIT.IndexTransforms

/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Asymptotics.Defs
public import DLMFMathlib.Analysis.Complex.BarnesContour
public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import DLMF.Confluent.Basic.Tricomi

/-!
# Barnes integrals for the hypergeometric functions

Barnes' contour integrals for the regularized Gauss function
`₂F̃₁(a, b; c; z) = ₂F₁(a, b; c; z)/Γ(c)` (lean-DLMF's
`DLMF.Hypergeometric.regularizedGaussHypergeometric`, the continuation to `ℂ \ [1, ∞)`), the
connection formula at `z⁻¹`, the Barnes integrals of `₁F̃₁` (Mathlib's
`Complex.regularizedHGFun {a} {b}`) and of Tricomi's `U` (lean-DLMF's
`DLMF.Confluent.kummerU`), and the large-argument expansions they give. Separating contours are
lean-DLMF's `Complex.BarnesContour`; every evaluation also asserts `IsIntegrable`. The existence
of a contour separating `-a - k`, `-b - k` from `0, 1, 2, …` encodes that `a, b` are not
non-positive integers.

GAPS.md, entry 7.7 (synopsis 7.7, 7.8): PK, §3.4.2, (3.4.13)–(3.4.21), pp. 106–109; DLMF
15.6.6, 15.8.2, 13.4.16–13.4.18, 13.7.2–13.7.3.

## Main results

All admitted.

* `SFIT.Mellin.regularizedGaussHypergeometric_eq_barnesContour`: Barnes' integral for `₂F̃₁`.
* `SFIT.Mellin.regularizedGaussHypergeometric_connection`: the connection formula at `z⁻¹`.
* `SFIT.Mellin.regularizedHGFun_one_one_eq_barnesContour` and the expansion
  `SFIT.Mellin.isBigO_regularizedHGFun_one_one_sub_sum`.
* `SFIT.Mellin.kummerU_eq_integral_barnes` and `SFIT.Mellin.isBigO_kummerU_sub_sum`.
-/

public section

open Set Filter Complex Asymptotics Bornology
open scoped Nat

namespace SFIT.Mellin

/-- The integrand `Γ(a+s) Γ(b+s) Γ(-s) Γ(c+s)⁻¹ (-z)^s` of Barnes' integral for `₂F₁`.
GAPS and Synopsis 7.7. -/
@[expose]
noncomputable def gaussBarnesIntegrand (a b c z s : ℂ) : ℂ :=
  Gamma (a + s) * Gamma (b + s) * Gamma (-s) * (Gamma (c + s))⁻¹ * (-z) ^ s

/-- The Barnes integrand for the Gauss function uses the principal power `(-z)^s`.
GAPS 7.7(i), Synopsis 7.7. -/
theorem gaussBarnesIntegrand_def (a b c z s : ℂ) :
    gaussBarnesIntegrand a b c z s =
      Gamma (a + s) * Gamma (b + s) * Gamma (-s) * (Gamma (c + s))⁻¹ * (-z) ^ s :=
  rfl

/-- Barnes' integral for the Gauss function (GAPS entry 7.7 (i); synopsis 7.7): for every
contour `C` separating the poles `-a - k`, `-b - k` from `0, 1, 2, …`, and `-z` in the slit
plane, the integrand is integrable on `C` and
`Γ(a) Γ(b) ₂F̃₁(a, b; c; z) = (2πi)⁻¹ ∫_C Γ(a+s) Γ(b+s) Γ(-s) Γ(c+s)⁻¹ (-z)^s ds`. PK, (3.4.13),
p. 106; DLMF 15.6.6. -/
theorem regularizedGaussHypergeometric_eq_barnesContour {a b c z : ℂ}
    (C : BarnesContour ![a, b] ![0]) (hz : -z ∈ slitPlane) :
    C.IsIntegrable (gaussBarnesIntegrand a b c z) ∧
      DLMF.Hypergeometric.regularizedGaussHypergeometric a b c z =
        C.integral (gaussBarnesIntegrand a b c z) /
          (2 * Real.pi * I * Gamma a * Gamma b) := by
  sorry

/-- The connection formula at `z⁻¹` (GAPS entry 7.7 (ii); synopsis 7.8): for `a - b ∉ ℤ` and
`-z` in the slit plane,
`₂F̃₁(a,b;c;z) = Γ(b-a) Γ(1+a-b)/(Γ(b) Γ(c-a)) (-z)^{-a} ₂F̃₁(a, 1+a-c; 1+a-b; z⁻¹)
  + Γ(a-b) Γ(1+b-a)/(Γ(a) Γ(c-b)) (-z)^{-b} ₂F̃₁(b, 1+b-c; 1+b-a; z⁻¹)`, valid also when `c` is
a non-positive integer. PK, (3.4.19), p. 108; DLMF 15.8.2. -/
theorem regularizedGaussHypergeometric_connection {a b c z : ℂ}
    (hab : ∀ k : ℤ, a - b ≠ k) (hz : -z ∈ slitPlane) :
    DLMF.Hypergeometric.regularizedGaussHypergeometric a b c z =
      Gamma (b - a) / (Gamma b * Gamma (c - a)) * (-z) ^ (-a) *
          DLMF.Hypergeometric.regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ *
            Gamma (1 + a - b) +
        Gamma (a - b) / (Gamma a * Gamma (c - b)) * (-z) ^ (-b) *
          DLMF.Hypergeometric.regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ *
            Gamma (1 + b - a) := by
  sorry

/-- Barnes' integral for Kummer's function (GAPS entry 7.7 (iii); synopsis 7.7): for every
contour `C` separating `-a - k` from `0, 1, 2, …` and `Re z < 0`, the integrand is integrable
on `C` and `Γ(a) ₁F̃₁(a; b; z) = (2πi)⁻¹ ∫_C Γ(-s) Γ(a+s) Γ(b+s)⁻¹ (-z)^s ds`. PK, (3.4.20),
p. 108; DLMF 13.4.16. -/
theorem regularizedHGFun_one_one_eq_barnesContour {a b z : ℂ}
    (C : BarnesContour ![a] ![0]) (hz : z.re < 0) :
    C.IsIntegrable (fun s => Gamma (-s) * Gamma (a + s) * (Gamma (b + s))⁻¹ * (-z) ^ s) ∧
      Gamma a * regularizedHGFun {a} {b} z =
        C.integral (fun s => Gamma (-s) * Gamma (a + s) * (Gamma (b + s))⁻¹ * (-z) ^ s) /
          (2 * Real.pi * I) := by
  sorry

/-- The large-argument expansion of `₁F̃₁` in the left half-plane (GAPS entry 7.7 (iii);
synopsis 7.7): for `0 < δ < π/2` and `N ∈ ℕ`, as `|z| → ∞` in `|arg(-z)| ≤ π/2 - δ`,
`₁F̃₁(a; b; z) = Γ(b-a)⁻¹ (-z)^{-a} ∑_{k<N} (a)_k (1+a-b)_k/k! (-z)^{-k}
  + O(|z|^{-Re a - N})`. PK, (3.4.21), p. 109; DLMF 13.7.2. -/
theorem isBigO_regularizedHGFun_one_one_sub_sum (a b : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi / 2) (N : ℕ) :
    (fun z : ℂ => regularizedHGFun {a} {b} z - (Gamma (b - a))⁻¹ * (-z) ^ (-a) *
        ∑ k ∈ Finset.range N, (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (1 + a - b) /
          k ! * (-z) ^ (-(k : ℂ)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |(-z).arg| ≤ Real.pi / 2 - δ}]
        fun z => ‖z‖ ^ (-a.re - N) := by
  sorry

/-- Barnes' integral for Tricomi's function (GAPS entry 7.7 (iv); synopsis 7.7): for `c < 0`
with `Re a + c > 0` and `Re(1+a-b) + c > 0`, and `z` in the slit plane,
`Γ(a) Γ(1+a-b) z^a U(a; b; z) = (2π)⁻¹ ∫ Γ(-s) Γ(a+s) Γ(1+a-b+s) z^{-s} dτ` on `s = c + iτ`.
PK, (3.4.20), p. 108; DLMF 13.4.18. GAPS states `Re z > 0` in the shape and
`|arg z| < 3π/2` (logarithmic variable) in prose; the principal-branch statement here covers
the slit plane. -/
theorem kummerU_eq_integral_barnes {a b : ℂ} {c : ℝ} (ha : 0 < a.re + c)
    (hab : 0 < (1 + a - b).re + c) (hc : c < 0) {z : ℂ} (hz : z ∈ slitPlane) :
    Gamma a * Gamma (1 + a - b) * z ^ a * DLMF.Confluent.kummerU a b z =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (-(c + τ * I)) * Gamma (a + (c + τ * I)) *
        Gamma (1 + a - b + (c + τ * I)) * z ^ (-(c + τ * I)) := by
  sorry

/-- The large-argument expansion of Tricomi's function (GAPS entry 7.7 (iv); synopsis 7.7):
for `0 < δ < π` and `N ∈ ℕ`, as `|z| → ∞` in `|arg z| ≤ π - δ`,
`U(a; b; z) = z^{-a} ∑_{k<N} (a)_k (1+a-b)_k/k! (-z)^{-k} + O(|z|^{-Re a - N})`. PK, (3.4.21),
p. 109; DLMF 13.7.3. The sector `|arg z| ≤ 3π/2 - δ` of the logarithmic variable is cut to the
principal sheet. -/
theorem isBigO_kummerU_sub_sum (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (N : ℕ) :
    (fun z : ℂ => DLMF.Confluent.kummerU a b z - z ^ (-a) *
        ∑ k ∈ Finset.range N, (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (1 + a - b) /
          k ! * (-z) ^ (-(k : ℂ)))
      =O[cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ}] fun z => ‖z‖ ^ (-a.re - N) := by
  sorry

end SFIT.Mellin

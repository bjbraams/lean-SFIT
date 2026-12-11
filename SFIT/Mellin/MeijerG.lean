/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.MeijerG
public import SFIT.Mellin.Basic.FoxH
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Meijer's `G`-function and Fox's `H`-function

Meijer's `G` is lean-DLMF's `DLMF.Hypergeometric.meijerGLog P w` in the logarithmic variable
`w = log z` (and `meijerG P z = meijerGLog P (log z)`), defined as the value of an admissible
convergent contour integral of the DLMF 16.17.1 kernel `meijerGKernelLog` (vertical line, loop
from `+∞` or loop from `-∞`), and `0` where no such contour exists. The DLMF convention uses
`Γ(b_j - s)`, `Γ(1 - a_j + s)`, `z^s`; the Mellin convention of the synopsis
(`SFIT.Mellin.meijerGKernel`, `Γ(b_j + s)`, `Γ(1 - a_j - s)`, `z^{-s}`) agrees after
`s ↦ -s` (`SFIT.Mellin.meijerGKernelLog_neg`). Fox's `H` on a vertical line is
`SFIT.Mellin.foxHLine`; its absolute convergence for `|Im w| < (π/2) Δ` is
`SFIT.Mellin.integrable_foxHKernel_mul_cexp` (entry 7.2).

GAPS.md, entries 7.9 and 7.10 (synopsis 7.9, 7.10, 7.11): PK, §2.4, pp. 62–66, §3.4.3,
(3.4.22)–(3.4.30), pp. 109–113; DLMF 16.17.1–16.17.2.

## Main results

All admitted.

* `SFIT.Mellin.meijerGLog_eq_contour_integral`: absolute convergence and contour independence.
* `SFIT.Mellin.meijerGLog_eq_sum_residues`: the residue-sum formula with regularized `pF̃_{q-1}`.
* `SFIT.Mellin.meijerG_exp`, `SFIT.Mellin.meijerG_one_add_cpow`, `SFIT.Mellin.meijerG_besselJ`:
  examples.
* `SFIT.Mellin.foxHLine_eq_meijerGLog`: Fox `H` with unit weights is Meijer `G`.
* `SFIT.Mellin.hasMellin_meijerGLog`, `SFIT.Mellin.hasMellin_foxHLine`: Mellin transforms.
-/

public section

open Set Complex MeasureTheory DLMF.Hypergeometric

namespace SFIT.Mellin

/-- Absolute convergence and contour independence of Meijer's `G` (GAPS entry 7.9 (i);
synopsis 7.9): for valid parameters, every admissible contour `L` whose kind (vertical line,
loop from `+∞`, loop from `-∞`) has `w` in its convergence region carries an absolutely
integrable integrand, and its integral is `meijerGLog P w`; so any two such contours give the
same value. PK, (3.4.24)–(3.4.26), p. 110; DLMF 16.17.1. -/
theorem meijerGLog_eq_contour_integral {P : MeijerGParameters} (hP : P.Valid)
    {L : MeijerGContour} (hL : L.Admissible P) {w : ℂ} (hw : MeijerGContourRegion P L.kind w) :
    Integrable (fun t : ℝ => deriv L.path t * meijerGKernelLog P w (L.path t)) ∧
      meijerGLog P w = (2 * Real.pi * I)⁻¹ *
        ∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t) := by
  sorry

/-- The residue-sum formula (GAPS entry 7.9 (ii); synopsis 7.9): for valid parameters whose
`b_j`, `j < m`, are pairwise incongruent modulo `ℤ`, and `p < q`, or `p = q` and
`Re w < 0` (`|z| < 1`),
`G(e^w) = ∑_{k<m} ∏_{l<m, l≠k} π / sin(π(b_l - b_k)) ∏_{l<n} Γ(1 + b_k - a_l)
  ∏_{l≥n} Γ(a_l - b_k)⁻¹ e^{b_k w} pF̃_{q-1}(1 + b_k - a; 1 + b_k - b_{≠k}; (-1)^{p-m-n} e^w)`,
with Mathlib's regularized `Complex.regularizedHGFun`; this is DLMF 16.17.2 after absorbing
`Γ(b_l - b_k) Γ(1 + b_k - b_l) = π / sin(π(b_l - b_k))` and the lower Gammas into the
regularized series. PK, (3.4.27), p. 111. -/
theorem meijerGLog_eq_sum_residues {P : MeijerGParameters} (hP : P.Valid)
    (hs : ∀ j < P.m, ∀ k < P.m, j ≠ k → ∀ N : ℤ, P.b.getD j 0 - P.b.getD k 0 ≠ N) {w : ℂ}
    (hw : P.p < P.q ∨ (P.p = P.q ∧ w.re < 0)) :
    meijerGLog P w = ∑ k ∈ Finset.range P.m,
      (∏ l ∈ (Finset.range P.m).erase k,
          Real.pi / Complex.sin (Real.pi * (P.b.getD l 0 - P.b.getD k 0))) *
        ((P.a.take P.n).map fun a => Gamma (1 + P.b.getD k 0 - a)).prod *
        ((P.a.drop P.n).map fun a => (Gamma (a - P.b.getD k 0))⁻¹).prod *
        cexp (P.b.getD k 0 * w) *
        regularizedHGFun (P.a.map fun a => 1 + P.b.getD k 0 - a : Multiset ℂ)
          ((P.b.eraseIdx k).map fun b => 1 + P.b.getD k 0 - b : Multiset ℂ)
          ((-1 : ℂ) ^ ((P.p : ℤ) - P.m - P.n) * cexp w) := by
  sorry

/-- `G^{1,0}_{0,1}(z | 0) = e^{-z}` for `z ≠ 0` (GAPS entry 7.9 (iii); synopsis 7.9). PK,
(3.4.28), p. 112. -/
theorem meijerG_exp {z : ℂ} (hz : z ≠ 0) : meijerG ⟨[], [0], 1, 0⟩ z = cexp (-z) := by
  sorry

/-- `G^{1,1}_{1,1}(z | 1 - a; 0) = Γ(a)(1 + z)^{-a}` for `z` in the slit plane and `a` not a
non-positive integer (GAPS entry 7.9 (iii); synopsis 7.9). PK, (3.4.28), p. 112. -/
theorem meijerG_one_add_cpow {a : ℂ} (ha : ∀ k : ℕ, a ≠ -k) {z : ℂ} (hz : z ∈ slitPlane) :
    meijerG ⟨[1 - a], [0], 1, 1⟩ z = Gamma a * (1 + z) ^ (-a) := by
  sorry

/-- `G^{1,0}_{0,2}(x²/4 | ν/2, -ν/2) = J_ν(x)` for `x > 0` (GAPS entry 7.9 (iii); synopsis 7.9),
with Mathlib's `Complex.besselJ`. PK, (3.4.28), p. 112. -/
theorem meijerG_besselJ {ν : ℂ} {x : ℝ} (hx : 0 < x) :
    meijerG ⟨[], [ν / 2, -ν / 2], 1, 0⟩ ((x : ℂ) ^ 2 / 4) = besselJ ν x := by
  sorry

/-- Fox's `H` with unit weights is Meijer's `G` (GAPS entry 7.9 (iv); synopsis 7.11): if all
weights are `1`, the corresponding Meijer parameters are valid with `p + q < 2(m + n)`,
`|Im w| < (m + n - (p + q)/2) π`, and the line `Re s = c` separates the poles
(`-Re b_j < c` for `j < m`, `c < 1 - Re a_j` for `j < n`), then the vertical-line integral
`foxHLine P c w` is `meijerGLog ⟨a, b, m, n⟩ w`. PK, (2.4.1), p. 63. -/
theorem foxHLine_eq_meijerGLog {P : FoxHParameters} (hα : ∀ j, P.α j = 1) (hβ : ∀ j, P.β j = 1)
    (hP : (⟨List.ofFn P.a, List.ofFn P.b, P.m, P.n⟩ : MeijerGParameters).Valid)
    (hmn : P.p + P.q < 2 * (P.m + P.n)) {w : ℂ}
    (hw : |w.im| < ((P.m + P.n : ℝ) - (P.p + P.q : ℝ) / 2) * Real.pi) {c : ℝ}
    (hcb : ∀ j : Fin P.q, (j : ℕ) < P.m → -(P.b j).re < c)
    (hca : ∀ j : Fin P.p, (j : ℕ) < P.n → c < 1 - (P.a j).re) :
    foxHLine P c w = meijerGLog ⟨List.ofFn P.a, List.ofFn P.b, P.m, P.n⟩ w := by
  sorry

/-- The Mellin transform of Meijer's `G` (GAPS entry 7.10; synopsis 7.10): for valid parameters
with `p + q < 2(m + n)`, `|Im w₀| < (m + n - (p + q)/2) π` (`ω = e^{w₀}`) and
`-min_{j<m} Re b_j < Re s < 1 - max_{k<n} Re a_k`, the function `x ↦ G(ω x)` lies in
`X_{Re s}` and its Mellin transform at `s` is `e^{-s w₀}` times the gamma ratio
`meijerGKernel P s`. PK, (3.4.29), p. 112. -/
theorem hasMellin_meijerGLog {P : MeijerGParameters} (hP : P.Valid)
    (hmn : P.p + P.q < 2 * (P.m + P.n)) {w₀ : ℂ}
    (hw₀ : |w₀.im| < ((P.m + P.n : ℝ) - (P.p + P.q : ℝ) / 2) * Real.pi) {s : ℂ}
    (hs₁ : ∀ b ∈ P.b.take P.m, -b.re < s.re) (hs₂ : ∀ a ∈ P.a.take P.n, s.re < 1 - a.re) :
    HasMellin (fun x : ℝ => meijerGLog P (w₀ + Real.log x)) s
      (cexp (-(s * w₀)) * meijerGKernel P s) := by
  sorry

/-- The Mellin transform of Fox's `H` (GAPS entry 7.10; synopsis 7.11): for valid parameters
with `Δ > 0`, `|Im w₀| < (π/2) Δ`, and `c`, `Re s` both in the strip
`-min_{j<m} Re b_j / β_j < · < min_{k<n} (1 - Re a_k) / α_k`, the function
`x ↦ H(e^{w₀} x)` (vertical line `Re = c`) lies in `X_{Re s}` and its Mellin transform at `s`
is `e^{-s w₀} K(s)`. PK, (2.4.7), p. 64. -/
theorem hasMellin_foxHLine {P : FoxHParameters} (hP : P.Valid) (hΔ : 0 < P.delta) {w₀ : ℂ}
    (hw₀ : |w₀.im| < Real.pi / 2 * P.delta) {c : ℝ} {s : ℂ}
    (hcb : ∀ j : Fin P.q, (j : ℕ) < P.m → -(P.b j).re / P.β j < c ∧ -(P.b j).re / P.β j < s.re)
    (hca : ∀ j : Fin P.p, (j : ℕ) < P.n →
      c < (1 - (P.a j).re) / P.α j ∧ s.re < (1 - (P.a j).re) / P.α j) :
    HasMellin (fun x : ℝ => foxHLine P c (w₀ + Real.log x)) s
      (cexp (-(s * w₀)) * foxHKernel P s) := by
  sorry

end SFIT.Mellin

/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Fourier analysis of tempered distributions

For `u ∈ 𝓢'(V, F)` on a finite-dimensional real inner product space `V`, with Mathlib's
distributional Fourier transform `𝓕 u (φ) = u (𝓕 φ)`:

* (Synopsis 3.2–3.3) the translation, modulation, reflection and dilation rules, and the
  transforms of `δ_{x₀}`, of `1`, of the exponentials `e^{2πi⟪x, x₀⟫}`, of `∂_m δ₀` and of
  the linear functions `⟪x, m⟫`;
* (Synopsis 3.4) the structure of distributions supported at a point and of distributions whose
  transform is supported at the origin;
* (Synopsis 3.5) homogeneity: `u` is homogeneous of degree `γ` iff `𝓕 u` is homogeneous of
  degree `-n - γ`, and `δ₀` is homogeneous of degree `-n`;
* (Synopsis 3.8–3.9) the entire extension of the transform of a compactly supported
  distribution, and the Paley–Wiener–Schwartz theorem;
* (Synopsis 3.10) the smoothness half of Bernstein's inequality.

Not yet stated: the convolution and product rules of 3.2 (which need the Schwartz–distribution
convolution), the Riesz family of 3.5(b), the principal value and the Sokhotski–Plemelj
formulas of 3.7, and the Dirac comb of 3.11(c); their distributions are not yet defined.

All statements of this file are admitted, except where a proof is given.

`GAPS.md` entries 3.2, 3.4, 3.5, 3.8, 3.9 and 3.10. Grafakos, *Classical Fourier Analysis*,
Proposition 2.3.22, pp. 130–131, Examples 2.3.8–2.3.9, pp. 123–124, Proposition 2.4.1 and
Corollaries 2.4.2–2.4.3, pp. 134–135, Exercises 2.3.9 and 2.3.11, pp. 132–133,
Theorem 2.3.21, p. 129; Zayed, *Handbook of Function and Generalized Function
Transformations*, Theorem 12.28, p. 253.
-/

public noncomputable section

open MeasureTheory Module Set TemperedDistribution
open scoped FourierTransform Real SchwartzMap LineDeriv

namespace SFIT.Fourier

section Character

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The character `ξ ↦ e^{-2πi⟪y, ξ⟫}` has temperate growth. -/
theorem hasTemperateGrowth_exp_neg_inner (y : V) :
    (fun ξ : V => Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))).HasTemperateGrowth := by
  have h : (fun ξ : V => Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) =
      (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ fun ξ : V => -(2 * π * inner ℝ y ξ) := by
    funext ξ
    simp only [Function.comp_apply, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring_nf
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- The character `ξ ↦ e^{2πi⟪y, ξ⟫}` has temperate growth. -/
theorem hasTemperateGrowth_exp_inner (y : V) :
    (fun ξ : V => Complex.exp (2 * π * Complex.I * inner ℝ y ξ)).HasTemperateGrowth := by
  simpa [inner_neg_left] using hasTemperateGrowth_exp_neg_inner (-y)

end Character

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

section Rules

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Translation rule** (Synopsis 3.2; `GAPS.md` entry 3.2): `𝓕(τ_y u) = e^{-2πi⟪y, ξ⟫} 𝓕 u`.
Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (8), p. 130. -/
theorem fourier_translate (y : V) (u : 𝓢'(V, F)) :
    𝓕 (translate F y u) = smulLeftCLM F
      (fun ξ => Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) (𝓕 u) := by
  sorry

/-- **Modulation rule** (Synopsis 3.2; `GAPS.md` entry 3.2):
`𝓕(e^{2πi⟪x, y⟫} u) = τ_y 𝓕 u`. Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (9),
p. 130. -/
theorem fourier_smulLeftCLM_exp_inner (y : V) (u : 𝓢'(V, F)) :
    𝓕 (smulLeftCLM F (fun x => Complex.exp (2 * π * Complex.I * inner ℝ x y)) u) =
      translate F y (𝓕 u) := by
  sorry

/-- **Reflection rule** (Synopsis 3.2; `GAPS.md` entry 3.2): `𝓕 ũ = (𝓕 u)~`. Grafakos,
*Classical Fourier Analysis*, Proposition 2.3.22 (5), p. 130. -/
theorem fourier_reflect (u : 𝓢'(V, F)) : 𝓕 (reflect F u) = reflect F (𝓕 u) := by
  sorry

/-- **Dilation rule** (Synopsis 3.2; `GAPS.md` entry 3.2): for `a ≠ 0`,
`𝓕(u(a ·)) = |a|^{-n} (𝓕 u)(a⁻¹ ·)`, `n = dim V`. Grafakos, *Classical Fourier Analysis*,
Proposition 2.3.22 (7), p. 130. -/
theorem fourier_dilate {a : ℝ} (ha : a ≠ 0) (u : 𝓢'(V, F)) :
    𝓕 (dilate F ha u) =
      ((|a| ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) • dilate F (inv_ne_zero ha) (𝓕 u) := by
  sorry

end Rules

/-- **Transform of a point mass** (Synopsis 3.3; `GAPS.md` entry 3.2): `𝓕 δ_{x₀}` is the
function `ξ ↦ e^{-2πi⟪x₀, ξ⟫}`. Grafakos, *Classical Fourier Analysis*, Example 2.3.8, p. 123. -/
theorem fourier_delta (x₀ : V) :
    𝓕 (delta x₀) = (hasTemperateGrowth_exp_neg_inner x₀).toTemperedDistribution := by
  sorry

/-- **Transform of the constant `1`** (Synopsis 3.3; `GAPS.md` entry 3.2): `𝓕 1 = δ₀`, the
constant being the distribution of Lebesgue measure. Grafakos, *Classical Fourier Analysis*,
Example 2.3.9, p. 124. -/
theorem fourier_volume_toTemperedDistribution :
    𝓕 ((volume : Measure V).toTemperedDistribution) = delta 0 := by
  sorry

/-- **Transform of an exponential** (Synopsis 3.3; `GAPS.md` entry 3.2):
`𝓕 e^{2πi⟪x, x₀⟫} = δ_{x₀}`. Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (9),
p. 130, applied to `1`. -/
theorem fourier_exp_inner (x₀ : V) :
    𝓕 (hasTemperateGrowth_exp_inner x₀).toTemperedDistribution = delta x₀ := by
  sorry

/-- **Transform of a derivative of `δ₀`** (Synopsis 3.3; `GAPS.md` entry 3.2):
`𝓕(∂_m δ₀) = 2πi⟪ξ, m⟫`. Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (10),
p. 130. -/
theorem fourier_lineDerivOp_delta (m : V) :
    𝓕 (∂_{m} (delta (0 : V))) = (2 * π * Complex.I) •
      ((by fun_prop : (fun ξ : V => ((inner ℝ ξ m : ℝ) : ℂ)).HasTemperateGrowth)
        |>.toTemperedDistribution) := by
  sorry

/-- **Transform of a linear function** (Synopsis 3.3; `GAPS.md` entry 3.2):
`𝓕 ⟪x, m⟫ = (i/2π) ∂_m δ₀`, the coordinate-free form of `x^α` with `|α| = 1`. Grafakos,
*Classical Fourier Analysis*, Proposition 2.3.22 (9), p. 130. -/
theorem fourier_inner (m : V) :
    𝓕 ((by fun_prop : (fun x : V => ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth)
        |>.toTemperedDistribution) = (Complex.I / (2 * π)) • ∂_{m} (delta (0 : V)) := by
  sorry

/-! ### Point support -/

/-- **Distributions supported at a point** (Synopsis 3.4; `GAPS.md` entry 3.4): if
`supp u ⊆ {x₀}`, then `u` is a finite linear combination of iterated derivatives of `δ_{x₀}`
along the vectors of a basis `b`. Grafakos, *Classical Fourier Analysis*, Proposition 2.4.1,
p. 134. -/
theorem exists_eq_sum_iteratedLineDerivOp_delta {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ V) {u : 𝓢'(V, ℂ)} {x₀ : V} (hu : Distribution.dsupport u ⊆ {x₀}) :
    ∃ (k : ℕ) (c : (j : Fin (k + 1)) → (Fin j → ι) → ℂ),
      u = ∑ j, ∑ m, c j m • ∂^{fun i => b (m i)} (delta x₀) := by
  sorry

/-- **Distributions with transform supported at the origin are polynomials** (Synopsis 3.4;
`GAPS.md` entry 3.4): if `supp 𝓕 u ⊆ {0}`, then `u` is (the distribution of) a polynomial in
the coordinates of a basis. Grafakos, *Classical Fourier Analysis*, Corollary 2.4.2, p. 135. -/
theorem exists_mvPolynomial_of_dsupport_fourier_subset {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ V) {u : 𝓢'(V, ℂ)} (hu : Distribution.dsupport ⇑(𝓕 u : 𝓢'(V, ℂ)) ⊆ {0}) :
    ∃ P : MvPolynomial ι ℂ, ∃ h : (fun x => MvPolynomial.eval (fun i => (b.repr x i : ℂ)) P)
      |>.HasTemperateGrowth, u = h.toTemperedDistribution := by
  sorry

/-! ### Homogeneity -/

/-- **Homogeneity under the Fourier transform** (Synopsis 3.5(a); `GAPS.md` entry 3.5): `𝓕 u` is
homogeneous of degree `-n - γ` iff `u` is homogeneous of degree `γ`, `n = dim V`. Grafakos,
*Classical Fourier Analysis*, Exercise 2.3.9, pp. 132–133. -/
theorem isHomogeneous_fourier_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {u : 𝓢'(V, F)} {γ : ℂ} :
    IsHomogeneous (𝓕 u) (-(finrank ℝ V : ℂ) - γ) ↔ IsHomogeneous u γ := by
  sorry

/-- **`δ₀` is homogeneous of degree `-n`** (Synopsis 3.5(a); `GAPS.md` entry 3.5). Grafakos,
*Classical Fourier Analysis*, Exercise 2.3.9, pp. 132–133. -/
theorem isHomogeneous_delta_zero : IsHomogeneous (delta (0 : V)) (-(finrank ℝ V : ℂ)) := by
  sorry

/-! ### Compact support and Paley–Wiener–Schwartz -/

/-- **The transform of a compactly supported distribution is entire** (Synopsis 3.8; `GAPS.md`
entry 3.8): if `supp u` is compact, then `𝓕 u` is the distribution of the restriction to `ℝⁿ` of
an entire function `U` on `ℂⁿ`, of temperate growth on `ℝⁿ`. Grafakos, *Classical Fourier
Analysis*, Theorem 2.3.21, p. 129. -/
theorem exists_differentiable_fourier_of_isCompact_dsupport {ι : Type*} [Fintype ι]
    {u : 𝓢'(EuclideanSpace ℝ ι, ℂ)} (hu : IsCompact (Distribution.dsupport u)) :
    ∃ U : (ι → ℂ) → ℂ, Differentiable ℂ U ∧
      ∃ h : (fun ξ : EuclideanSpace ℝ ι => U fun i => (ξ i : ℂ)).HasTemperateGrowth,
        𝓕 u = h.toTemperedDistribution := by
  sorry

/-- **No nonzero Schwartz function and its transform both have compact support** (Synopsis 3.8;
`GAPS.md` entry 3.8). Grafakos, *Classical Fourier Analysis*, Exercise 2.3.6, p. 132. -/
theorem schwartzMap_eq_zero_of_hasCompactSupport_fourier (φ : 𝓢(V, ℂ))
    (hφ : HasCompactSupport φ) (hφ' : HasCompactSupport (𝓕 (φ : V → ℂ))) : φ = 0 := by
  sorry

/-- **The Paley–Wiener–Schwartz theorem** (Synopsis 3.9; `GAPS.md` entry 3.9): for `R > 0` and
`F` entire, `F|ℝ` is the Fourier transform of a tempered distribution supported in `[-R, R]`
iff `|F(ζ)| ≤ C (1 + |ζ|)^N e^{2πR|Im ζ|}` for some `C`, `N`. Zayed, *Handbook of Function and
Generalized Function Transformations*, Theorem 12.28, p. 253. -/
theorem paleyWienerSchwartz {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∃ u : 𝓢'(ℝ, ℂ), Distribution.dsupport u ⊆ Icc (-R) R ∧
        ∀ φ : 𝓢(ℝ, ℂ), 𝓕 u φ = ∫ x : ℝ, F x * φ x) ↔
      ∃ C N : ℝ, ∀ ζ, ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ N * Real.exp (2 * π * R * |ζ.im|) := by
  sorry

/-- **Exponential type and polynomial growth on the real line** (Synopsis 3.9; `GAPS.md`
entry 3.9): an entire function of exponential type at most `2πR` that grows at most
polynomially on `ℝ` satisfies `|F(ζ)| ≤ C' (1 + |ζ|)^{N'} e^{2πR|Im ζ|}` on `ℂ`
(Phragmén–Lindelöf). Zayed, *Handbook of Function and Generalized Function Transformations*,
Theorem 12.28, p. 253. -/
theorem norm_le_of_hasExponentialTypeLE_of_polynomial {R : ℝ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hτ : HasExponentialTypeLE F (2 * π * R)) {C N : ℝ}
    (hN : ∀ x : ℝ, ‖F x‖ ≤ C * (1 + |x|) ^ N) :
    ∃ C' N' : ℝ, ∀ ζ, ‖F ζ‖ ≤ C' * (1 + ‖ζ‖) ^ N' * Real.exp (2 * π * R * |ζ.im|) := by
  sorry

/-! ### Bernstein's inequality -/

/-- **Smoothness of band-limited bounded functions** (Synopsis 3.10; `GAPS.md` entry 3.10): if
`f ∈ L^∞(V)` and the support of `𝓕 f` lies in the closed ball of radius `R`, then `f` agrees
almost everywhere with a smooth function. Grafakos, *Classical Fourier Analysis*,
Exercise 2.3.11, p. 133. -/
theorem exists_contDiff_ae_eq_of_dsupport_fourier_subset {f : V → ℂ} (hf : MemLp f ⊤) {R : ℝ}
    (hs : Distribution.dsupport
      ⇑(𝓕 ((hf.toLp f : Lp ℂ ⊤ (volume : Measure V)) : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) ⊆
      Metric.closedBall 0 R) :
    ∃ g : V → ℂ, ContDiff ℝ ⊤ g ∧ f =ᵐ[volume] g := by
  sorry

/-- **Bernstein's inequality** (Synopsis 3.10; `GAPS.md` entry 3.10): for every `k` there is a
constant `C`, depending only on `k` and `V`, such that if `f ∈ L^∞(V)`, `R > 0`, the support of
`𝓕 f` lies in the closed ball of radius `R`, and `g` is a smooth function equal to `f` almost
everywhere, then `‖Dᵏ g(x)‖ ≤ C Rᵏ ‖f‖_∞` for all `x`. Grafakos, *Classical Fourier Analysis*,
Exercise 2.3.11, p. 133. -/
theorem exists_norm_iteratedFDeriv_le_of_dsupport_fourier_subset (k : ℕ) :
    ∃ C : ℝ, ∀ {f : V → ℂ} (hf : MemLp f ⊤) {R : ℝ}, 0 < R →
      Distribution.dsupport
      ⇑(𝓕 ((hf.toLp f : Lp ℂ ⊤ (volume : Measure V)) : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) ⊆
        Metric.closedBall 0 R →
      ∀ g : V → ℂ, ContDiff ℝ ⊤ g → f =ᵐ[volume] g →
        ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C * R ^ k * (eLpNorm f ⊤ volume).toReal := by
  sorry

end SFIT.Fourier

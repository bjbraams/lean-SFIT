# Principal gaps in integral transforms of special functions

This file belongs to the project *Integral transforms of special functions*
(lean-SFIT). The [mathematical synopsis](SYNOPSIS.md) describes the subject in
228 numbered statements in 16 sections, with a reference guide to the
[bibliography](SFIT-bib.md). The [coverage inventory](STRUCTURE.md) records how
far Mathlib and TauCeti cover those statements, with declarations, source
locations and hypotheses. This catalogue is the basis for the first
formalization in the `SFIT` library.

It selects **151 entries**, single theorems or theorem families, which together
take in **203** of the 228 synopsis statements. These are the statements for
which Lean code would be a genuine addition to the combined Mathlib and
TauCeti core. Covered statements are not selected. Partly covered statements
are selected when the missing part is substantial, and the entry then says what
is present. The 25 statements not selected are listed, with the reason, at the
end of their section: they are covered (1.3, 1.4, 1.7, 7.4), routine
corollaries of library results or of selected entries (1.5, 1.6, 1.8, 2.5, 2.6,
3.1, 3.13, 3.14, 3.15, 5.8, 5.10, 6.1, 6.2, 9.7, 9.14, 9.16, 13.8, 13.12,
15.10), a bare definition (16.2), or beyond the scope of a first formalization
(12.11).

The comparison uses Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(16 November 2026, tag `v4.36.0`) and TauCeti at
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (19 November 2026), the dependency
pins of this project, and rests on the coverage inventory, checked by source
inspection on 11 December 2026. Only completed proofs count as library results.

Numbers retain the synopsis provenance: **7.5** means statement 5 of section 7.
They are deliberately nonconsecutive. A family carries the number of its first
member and lists the others. Statements are restated here to stand alone, in
corrected form where the comparison found an error in the synopsis (the
synopsis has been corrected to match), and with every implicit integrability
or convergence hypothesis made explicit where Lean's totalized integrals,
sums and limits would otherwise make the statement vacuous or false.

## How to read an entry

Each section opens with an overview, links to its part of the synopsis and of
the coverage inventory, and a list of **Definitions needed**: proposed names in
namespace `SFIT`, their types, their junk-value conventions, and the upstream
or sibling definitions they reuse or bridge to. Nothing that Mathlib or TauCeti
defines is redefined. Each entry then has five parts.

- The **statement**, with all hypotheses.
- A **Lean shape**: a sketch of the intended declarations, with binders and
  hypotheses in Mathlib vocabulary and `:= by sorry`. The sketches have not been
  compiled. The upstream names they use were checked against the pinned
  sources; the `SFIT` names are proposals. They follow the generality and
  naming rules of the shared instructions, and their final form is settled
  when the declaration is written and built.
- **Present**: what the libraries, or the sibling projects, already give.
- **Route**: the proof route, the upstream lemmas used, the earlier entries it
  depends on, and the hard step.
- **Size**: S (up to about 100 lines, mostly assembling upstream results),
  M (a few hundred lines, one real argument) or L (substantial new theory).
  Of the 151 entries, 43 are S, 82 are M and 26 are L. Sizes are estimates.

Unless a block says otherwise, the Lean sketches assume

```lean
open scoped Real FourierTransform SchwartzMap ZeroAtInfty ComplexOrder
open MeasureTheory Filter Topology Module

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
```

so that `𝓕` is Mathlib's transform $\int e^{-2\pi i\langle v,w\rangle}f(v)\,dv$,
the normalization of the synopsis, and `n` abbreviates `finrank ℝ V`.

## Sibling projects

The sibling projects are not part of the library baseline of
[STRUCTURE.md](STRUCTURE.md), but they contain much proved material that bears
on the gaps. The
**Present** parts therefore name sibling declarations where they exist:
lean-DLMF (namespaces `DLMF` and `DLMFMathlib`), lean-SFVK, lean-CKMA and
lean-codes. lean-DLMF in particular has DLMF-normalized Fourier, cosine and
sine, Laplace, principal-value Hilbert and Stieltjes transforms with tables;
the Bessel functions $J_\nu$, $Y_\nu$, $I_\nu$ and $K_\nu$ with their
differential equations, bounds, integral representations and Mellin
transforms; Legendre, Ferrers and conical functions; Barnes integrals and
Meijer's $G$-function; Riemann–Liouville integrals; and Watson's lemma.

A sibling declaration is called *proved* in this file only when `#print axioms`
(run with `lake env lean` against the sibling's existing build on 11 December
2026) shows no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
That check is per declaration. Many lean-DLMF modules import admitted modules
(chiefly `DLMF.Hypergeometric.Asymptotics`, `DLMF.OrthogonalPolynomials.Topics`
and `DLMF.IncompleteGamma.Uniform*`) without using them, so a module-level
check is not enough. Admitted sibling statements are named as such and are
not counted as present: among them are the Hankel inversion and Plancherel
theorems in lean-SFVK and the Fourier–Bessel series theorem in lean-DLMF.
lean-DLMF normalizes the Fourier transform as
$(2\pi)^{-1/2}\int f(t)e^{ixt}\,dt$ and its Hilbert transform with the kernel
$1/(\pi(t-x))$, the negative of the synopsis's; every port passes through the
corresponding rescaling or sign change.

**Decision (11 December 2026).** lean-DLMF is a Lake path dependency of
lean-SFIT (package `LeanDLMF`, `../lean-DLMF`), as it is of lean-SFVK; through
it, lean-codes (package `LeanCodes`) is importable too. lean-SFVK and lean-CKMA
are not dependencies. The rules are in [AGENTS.md](AGENTS.md): lean-DLMF
objects are used with their DLMF normalizations and connected to the synopsis
normalizations by conversion theorems; lean-DLMF code is never copied into
SFIT; and every lean-DLMF declaration used in a completed proof passes a
`#print axioms` check.

Consequently, where an entry or build plan below speaks of *porting* a proved
lean-DLMF, DLMFMathlib or lean-codes declaration, read *importing it and
proving the conversion lemma*. Porting in the literal sense, with credit in
the module docstring and `CREDITS.md`, remains the route for proved lean-SFVK
and lean-CKMA code. SFIT's own definitions are still made from Mathlib and
TauCeti objects where the synopsis normalization differs from DLMF's, and the
lean-DLMF objects enter through stated bridge lemmas.

## Where the largest gaps lie

Of the 228 synopsis statements, the libraries together cover 4, partly cover
61 and do not cover 163. The coverage is uneven.

* **Fourier analysis (sections 1–3)** is the best-supported area. Mathlib's
  `𝓕` has exactly the synopsis normalization. Mathlib and TauCeti provide the
  $L^1$ theory, Schwartz space, Plancherel, Gaussian transforms, Poisson
  summation over lattices, tempered distributions and Hermite functions. The
  gaps are classical but specific: Paley–Wiener theorems, the cosine and sine
  transforms, principal-value and homogeneous distributions, the
  Babenko–Beckner constant, sampling, and every Fourier integral of a Bessel
  function.
* **The Mellin transform (sections 6–7)** has a solid base: Mathlib's `mellin`
  with inversion and the zeta and theta functional equations, and TauCeti's
  convolution, Parseval, Stirling and Perron results. Mellin–Plancherel,
  Barnes' lemmas, Meijer's $G$, Fox's $H$ and the Mellin method of asymptotics
  are missing.
* **The Laplace transform (sections 4–5)** is not defined for functions in
  either library; TauCeti has the transform of a measure at real arguments,
  and Bernstein's theorem. Everything from the abscissae of convergence to
  Watson's lemma and the Tauberian theorems is open.
* **The Hilbert and Stieltjes transforms (sections 8–9)** exist only as
  TauCeti's $L^2$ Fourier multiplier and as Stieltjes theory for measures. The
  principal-value transform, its $L^p$ theory and the finite Hilbert transform
  are open; lean-DLMF has a large proved part of the first two.
* **Hankel and index transforms (sections 10–12)** have no library support
  beyond the definition of $J_\nu$ (Mathlib) and $I_\nu$ (TauCeti); $K_\nu$ and
  the Legendre-type functions are absent from the libraries. These sections
  rest most heavily on lean-DLMF, which proves most of the needed Bessel and
  Legendre theory.
* **Abel, Radon, wavelet and Weinstein transforms (sections 13–16)** are not
  defined in either library. Their ingredients are present: Beta integrals,
  hyperplane slicing of Lebesgue measure, polar coordinates, Riesz potentials
  and the Fourier transform on $\mathbb R^n$.

## Build plan and first targets

The entries depend on one another across sections. The foundational layers,
in order, are as follows.

1. **Fourier layer** (sections 1–3; build plan in
   [§1–3](#build-plan-for-sections-13)): $L^1$ inversion and uniqueness,
   Dirichlet–Jordan, cosine and sine transforms, $L^2$ identities. Used by
   almost every later section.
2. **Transform definitions with explicit convergence predicates**, modelled on
   Mathlib's `MellinConvergent`, `mellin` and `HasMellin`: `SFIT.HasLaplace`
   and `SFIT.laplace` with abscissae in `EReal` (section 4);
   `SFIT.HasHilbertTransformAt` and `SFIT.hilbertTransform` (section 8);
   `SFIT.HasStieltjesTransform` (section 9); the Riemann–Liouville integral
   (section 13); `SFIT.radonTransform` through a hyperplane measure (section
   14). Each totalized definition has a junk value that is harmless because
   the theorems assume convergence or conclude the predicate.
3. **Special-function layer**: the Bessel calculus ($J_\nu$ derivative and
   ODE, bounds), $K_\nu$ and the index kernel $K_{i\tau}$, the normalized Bessel
   function shared by sections 10, 15 and 16, the conical function through
   TauCeti's `Complex.eulerIntegral`. Most of it is proved in lean-DLMF and
   enters through conversion lemmas.
4. **Bridges**: SFIT's Hilbert transform to `TauCeti.rieszTransform F 1` on
   $L^2$; the Laplace transform to `complexMGF` and `TauCeti.laplaceTransform`
   for nonnegative functions; the Mellin transform to Fourier analysis in
   logarithmic coordinates.

The recommended **first formalization targets** are high-value entries of size
S or M that are unblocked or need only the first layer, many of them ports of
proved sibling code. The order is a suggestion.

1. **1.9, 1.10, 2.12**: $L^1$ inversion and uniqueness, the Dirichlet–Jordan
   theorem, and the cosine and sine transforms on $L^1$.
2. **4.1 with 4.8 and family 5.11**: the definition and basic API of the
   Laplace transform, the primitive representation and half-plane of
   convergence, the linear substitution rules, and the elementary pairs.
3. **6.15, 6.8, 6.3**: Ramanujan's master theorem (proved in lean-codes),
   Mellin–Parseval and convolution, and strip holomorphy.
4. **8.1, 8.3**: the principal-value Hilbert transform with almost-everywhere
   existence, and its agreement with TauCeti's $L^2$ multiplier (a port of a
   proved lean-DLMF bridge, with a sign change).
5. **1.11, 10.1, 10.7**: the radial Fourier formula (proved in lean-SFVK), and
   the existence and radial-Fourier form of the Hankel transform.
6. **13.1, 13.2, 14.1, 14.2**: the Riemann–Liouville integral with its
   semigroup law, and the Radon transform on $L^1$ with the projection-slice
   theorem.

Section-by-section build orders, with the foundational definitions and the
entries each unlocks, are in the [build plan](#build-plan) at the end of the
file.

## 1. The Fourier transform on L¹ and the Schwartz space

The libraries have the whole elementary theory in the synopsis's normalization: the $L^1$
bound and continuity of $\hat f$, the Riemann–Lebesgue lemma, the multiplication formula, the
convolution theorem, the change-of-variables rules, differentiation under moment hypotheses,
the Schwartz-space isomorphism with inversion, Parseval and the product and convolution rules,
the Gaussian transform with complex parameter in every dimension, inversion at points of
continuity when $f,\hat f\in L^1$, uniqueness for continuous $f$, Dini's pointwise inversion,
and the one-dimensional transforms of $e^{-a|x|}$ and of the Cauchy density. Missing are the
packaging of $\mathcal F$ as a map $L^1\to C_0$ with uniform continuity, almost-everywhere
inversion and uniqueness on $L^1$, the positive-transform criterion, the Dirichlet–Jordan
jump formula, the Fourier–Bessel formula for radial functions, and every classical pair
involving Bessel or hyperbolic functions, the $n$-dimensional Poisson kernel, the indicator
and the triangle. Much of this is proved in the siblings (lean-DLMF, DLMFMathlib, lean-SFVK)
and is a port. The section needs the Macdonald function $K_\nu$, which neither Mathlib nor TauCeti
defines (lean-DLMF's axiom-clean `DLMF.Bessel.besselK` can be imported), the Bochner–Riesz
functions and the $n$-dimensional Poisson kernel.

Sources: [mathematical synopsis](SYNOPSIS.md#1-the-fourier-transform-on-l¹-and-the-schwartz-space); [coverage inventory](STRUCTURE.md#1-the-fourier-transform-on-l¹-and-the-schwartz-space).

**Definitions needed.**

- `SFIT.fourierL1ToC0 : Lp E 1 (volume : Measure V) →L[ℂ] C₀(V, E)`. Total (no junk). Built
  from Mathlib's `Real.Lp.fourierTransformCLM` (into `V →ᵇ E`) by codomain restriction along
  `ZeroAtInftyContinuousMap.toBCF`, using `tendsto_integral_exp_inner_smul_cocompact`; bridge
  lemma `toBCF (fourierL1ToC0 f) = Real.Lp.fourierTransformCLM V E f`.
- `SFIT.bochnerRiesz (a : ℂ) : V → ℂ`, the function $(1-\|x\|^2)^a$ on the open unit ball and
  $0$ outside, written `(Metric.ball 0 1).indicator fun x => ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a`.
  The base is a positive real, so the complex power is unambiguous; for $\mathrm{Re}\,a\le-1$
  the function is not integrable and `𝓕` returns the junk $0$, so every statement assumes
  `-1 < a.re`.
- `SFIT.poissonKernel (t : ℝ) : V → ℝ`,
  $P_t(x)=\Gamma(\frac{n+1}2)\pi^{-(n+1)/2}\,t\,(t^2+\|x\|^2)^{-(n+1)/2}$ with `Real.Gamma`
  and `Real.rpow`. For $t\le0$ the formula is defined but meaningless; statements assume
  `0 < t`. Bridge for $n=1$ to Mathlib's `ProbabilityTheory.cauchyPDFReal` (location $0$,
  scale $t$).
- `SFIT.besselI (ν z : ℂ) : ℂ` and `SFIT.besselK (ν z : ℂ) : ℂ`, ported from lean-DLMF's
  `DLMF.Bessel.besselI` (`(z/2)^ν` times Mathlib's `regularizedHGFun ∅ {ν+1} (z²/4)`) and
  `DLMF.Bessel.besselK` ($\frac\pi2(I_{-\nu}-I_\nu)/\sin\nu\pi$, with integer orders by
  `limUnder` in the order), in `DLMF/Bessel/Basic/Definitions.lean`. Junk: the `limUnder` value
  at integer order is the true limit, proved in lean-DLMF; principal branch of `(z/2)^ν`.
  Bridge lemma to TauCeti's real-order `Real.besselI` for real order and positive argument.
  Credit lean-DLMF in the module docstring.

* **1.2. The Fourier transform as a map L¹ → C₀.** [Family: 1.1, 1.2] For $f\in L^1(V;E)$,
  $\hat f$ is uniformly continuous and $\hat f(\xi)\to0$ as $\|\xi\|\to\infty$; the map
  $f\mapsto\hat f$ is a $\mathbb C$-linear map $L^1(V;E)\to C_0(V;E)$ of norm at most $1$.
  *Lean shape.*
  ```lean
  theorem SFIT.uniformContinuous_fourier {f : V → E} (hf : Integrable f) :
      UniformContinuous (𝓕 f) := by sorry

  noncomputable def SFIT.fourierL1ToC0 : Lp E 1 (volume : Measure V) →L[ℂ] C₀(V, E) :=
    sorry

  theorem SFIT.fourierL1ToC0_apply (f : Lp E 1 (volume : Measure V)) (w : V) :
      fourierL1ToC0 f w = 𝓕 (f : V → E) w := by sorry

  theorem SFIT.norm_fourierL1ToC0_le :
      ‖(fourierL1ToC0 : Lp E 1 (volume : Measure V) →L[ℂ] C₀(V, E))‖ ≤ 1 := by sorry
  ```
  *Present.* Mathlib: `Real.Lp.fourierTransformCLM` (into bounded continuous functions, norm
  $\le1$), `tendsto_integral_exp_inner_smul_cocompact`, `Real.norm_fourier_le_integral_norm`;
  TauCeti `MeasureTheory.Integrable.tendstoUniformly_fourier`.
  *Route.*
  $\|\hat f(\xi)-\hat f(\eta)\|\le\int\|f(x)\|\,|e^{-2\pi i\langle x,\xi-\eta\rangle}-1|\,dx$,
  which depends only on $\xi-\eta$ and tends to $0$ by dominated convergence; then
  `Metric.uniformContinuous_iff`. The $C_0$ map is a codomain restriction.
  *Size.* S — assembly of upstream lemmas.

* **1.9. Inversion and uniqueness on L¹.** (a) If $f\in L^1(V;E)$ and $\hat f\in L^1$, then
  $\int\hat f(\xi)e^{2\pi i\langle x,\xi\rangle}d\xi=f(x)$ for almost every $x$. (b) If
  $f\in L^1(V;E)$ and $\hat f=0$, then $f=0$ almost everywhere. (c) If $f\in L^1(V;\mathbb C)$
  is continuous at $0$ and $\hat f(\xi)\ge0$ for every $\xi$, then $\hat f\in L^1$ and
  $f(0)=\int\hat f$. The synopsis also assumes $f\in L^\infty$ in (c); that hypothesis is not
  needed (see the corrections file). The pointwise claim for continuous $f$ is Mathlib's.
  *Lean shape.*
  ```lean
  theorem SFIT.ae_fourierInv_fourier_eq {f : V → E} (hf : Integrable f)
      (hf' : Integrable (𝓕 f)) : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by sorry

  theorem SFIT.ae_eq_zero_of_fourier_eq_zero {f : V → E} (hf : Integrable f)
      (h : 𝓕 f = 0) : f =ᵐ[volume] 0 := by sorry

  theorem SFIT.integrable_fourier_of_nonneg {f : V → ℂ} (hf : Integrable f)
      (h0 : ContinuousAt f 0) (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) : Integrable (𝓕 f) := by sorry

  theorem SFIT.integral_fourier_eq_of_nonneg {f : V → ℂ} (hf : Integrable f)
      (h0 : ContinuousAt f 0) (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) : ∫ ξ, 𝓕 f ξ = f 0 := by sorry
  ```
  *Present.* Mathlib `MeasureTheory.Integrable.fourierInv_fourier_eq` (at continuity points),
  `Real.tendsto_integral_gaussian_smul'`; TauCeti `Continuous.eq_zero_of_fourier_eq_zero`,
  `MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`,
  `MeasureTheory.Lp.fourier_toTemperedDistribution_apply`. Siblings, proved:
  `MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero` and `ae_eq_of_fourier_eq`
  (DLMFMathlib `Analysis/Fourier/L1Uniqueness`, general $V$ and $F$), and
  `Real.ae_fourierInv_fourier_eq` (DLMFMathlib `Analysis/Fourier/L1Inversion`, only
  $f:\mathbb R\to\mathbb C$).
  *Route.* (a) and (b): view $f$ in $L^1\subset\mathcal S'$; TauCeti's
  `fourier_toTemperedDistribution_apply` identifies its distributional transform with $\hat f$,
  and `ae_eq_fourierInv_of_fourier_eq` gives $f=\mathcal F^{-1}\hat f$ a.e.; or port the
  DLMFMathlib proofs, generalizing L1Inversion from $\mathbb R$ to $V$. (c): by the
  multiplication formula and Mathlib's Gaussian transform,
  $\int\hat f(\xi)e^{-\pi\delta\|\xi\|^2}d\xi=\int f\,K_\delta\to f(0)$
  (`Real.tendsto_integral_gaussian_smul'`); since $\hat f\ge0$ the left side increases to
  $\int\hat f$ by monotone convergence (`lintegral_tendsto_of_tendsto_of_monotone`), which is
  therefore finite.
  *Size.* S — (a), (b) are ports; (c) is one monotone-limit argument.

* **1.10. Pointwise Fourier integral theorem.** Let $f\in L^1(\mathbb R)$, $x\in\mathbb R$,
  $\delta>0$, and let $f$ have bounded variation on $[x-\delta,x+\delta]$. Then the one-sided
  limits $f(x\pm0)$ exist and
  $\tfrac12(f(x+0)+f(x-0))=\lim_{R\to\infty}\int_{-R}^{R}\hat f(\xi)e^{2\pi ix\xi}d\xi$.
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_intervalIntegral_fourier_of_boundedVariationOn {f : ℝ → ℂ}
      (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
      (hbv : BoundedVariationOn f (Set.Icc (x - δ) (x + δ))) {a b : ℂ}
      (ha : Tendsto f (𝓝[>] x) (𝓝 a)) (hb : Tendsto f (𝓝[<] x) (𝓝 b)) :
      Tendsto (fun R : ℝ => ∫ ξ in -R..R, Complex.exp (2 * π * Complex.I * x * ξ) * 𝓕 f ξ)
        atTop (𝓝 ((a + b) / 2)) := by sorry

  theorem SFIT.BoundedVariationOn.exists_tendsto_nhdsGT {f : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
      (hbv : BoundedVariationOn f (Set.Icc (x - δ) (x + δ))) :
      ∃ a, Tendsto f (𝓝[>] x) (𝓝 a) := by sorry
  ```
  (and the left-hand analogue; search Mathlib's `BoundedVariation` files for these first).
  *Present.* TauCeti `MeasureTheory.Integrable.intervalIntegral_fourierInv_fourier_eq_integral_sinc`
  (truncated integral as convolution with the Dirichlet kernel) and Dini's theorem
  `MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier`. Siblings, proved:
  `Real.tendsto_integral_mul_sin_div_of_boundedVariationOn` (DLMFMathlib
  `Analysis/Fourier/DirichletJordan`, the Dirichlet–Jordan limit for the kernel
  $\sin(\eta(t-u))/(\pi(t-u))$) and `DLMF.AlgebraicAnalytic.tendsto_fourierTransform_inversion_pv`
  (the same theorem in DLMF normalization).
  *Route.* Rewrite the truncated integral by TauCeti's sinc formula as
  $\int f(x-u)\sin(2\pi Ru)/(\pi u)\,du$, then apply the DLMFMathlib lemma with $\eta=2\pi R$.
  *Size.* S — port of a proved sibling theorem.

* **1.11. Radial functions and Bessel functions.** Let $n=\dim V\ge1$ and $f_0:(0,\infty)\to
  \mathbb C$ with $\int_0^\infty|f_0(r)|r^{n-1}dr<\infty$. Then $f(x)=f_0(\|x\|)$ is integrable,
  and for $\xi\ne0$
  $\hat f(\xi)=2\pi\|\xi\|^{1-n/2}\int_0^\infty f_0(r)J_{n/2-1}(2\pi r\|\xi\|)r^{n/2}dr$, the
  integral converging absolutely.
  *Lean shape.*
  ```lean
  theorem SFIT.fourier_radial [Nontrivial V] (φ : ℝ → ℂ)
      (hφ : IntegrableOn (fun r => φ r * r ^ (finrank ℝ V - 1)) (Set.Ioi 0)) {ξ : V}
      (hξ : ξ ≠ 0) :
      𝓕 (fun x : V => φ ‖x‖) ξ =
        2 * π * ((‖ξ‖ ^ (1 - (finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
          ∫ r in Set.Ioi (0 : ℝ), φ r *
            Complex.besselJ ((finrank ℝ V : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * r) *
              ((r ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by sorry
  ```
  with a companion `IntegrableOn` statement for the Bessel integrand.
  *Present.* Mathlib `Complex.besselJ`, polar coordinates (`integrable_fun_norm_addHaar`).
  Sibling, proved: `SFVK.MotionGroups.fourier_radial` (lean-SFVK `MotionGroups/Hankel.lean`,
  exactly this statement on `EuclideanSpace ℝ (Fin n)`; the module also contains unrelated
  admitted Hankel-inversion lemmas, which `fourier_radial` does not use).
  *Route.* Port, generalizing from `EuclideanSpace ℝ (Fin n)` to $V$ through a linear
  isometry (`Real.fourier_comp_linearIsometry`). Its proof uses TauCeti polar integration and
  Bessel's integral over the sphere.
  *Size.* S — port of a proved sibling theorem.

* **1.12. Ball, Bochner–Riesz and Macdonald pairs.** [Family: 1.12, 1.14] (a) For
  $\mathrm{Re}\,a>-1$, `bochnerRiesz a` is integrable and for $\xi\ne0$
  $\widehat{m_a}(\xi)=\Gamma(a+1)\pi^{-a}J_{n/2+a}(2\pi\|\xi\|)\|\xi\|^{-n/2-a}$, while
  $\widehat{m_a}(0)=\pi^{n/2}\Gamma(a+1)/\Gamma(n/2+a+1)$ (for $a=0$, the volume
  $\pi^{n/2}/\Gamma(n/2+1)$ of the ball). (b) On $\mathbb R$, for $|\xi|\ne1$,
  $\lim_{R\to\infty}\int_{-R}^RJ_0(2\pi x)e^{-2\pi ix\xi}dx$ equals $\pi^{-1}(1-\xi^2)^{-1/2}$
  for $|\xi|<1$ and $0$ for $|\xi|>1$. (c) For $\mathrm{Re}\,\nu>0$, $(1+x^2)^{-\nu-1/2}\in
  L^1(\mathbb R)$ and for $\xi\ne0$
  $\widehat{(1+x^2)^{-\nu-1/2}}(\xi)=2\pi^{\nu+1/2}\Gamma(\nu+\tfrac12)^{-1}|\xi|^\nu
  K_\nu(2\pi|\xi|)$. (d) For $-\frac12<\mathrm{Re}\,\nu\le0$ and $\xi\ne0$ the same value is
  the limit of $\int_{-R}^{R}$ as $R\to\infty$.
  *Lean shape.*
  ```lean
  theorem SFIT.integrable_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
      Integrable (bochnerRiesz (V := V) a) := by sorry

  theorem SFIT.fourier_bochnerRiesz [Nontrivial V] {a : ℂ} (ha : -1 < a.re) {ξ : V}
      (hξ : ξ ≠ 0) :
      𝓕 (bochnerRiesz a) ξ = Complex.Gamma (a + 1) / (π : ℂ) ^ a *
        Complex.besselJ ((finrank ℝ V : ℂ) / 2 + a) (2 * π * ‖ξ‖) /
          (‖ξ‖ : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + a) := by sorry

  theorem SFIT.fourier_bochnerRiesz_zero [Nontrivial V] {a : ℂ} (ha : -1 < a.re) :
      𝓕 (bochnerRiesz (V := V) a) 0 = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
        Complex.Gamma (a + 1) / Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) := by sorry

  theorem SFIT.tendsto_intervalIntegral_besselJ_zero_fourier {ξ : ℝ} (hξ : |ξ| ≠ 1) :
      Tendsto (fun R : ℝ => ∫ x in -R..R,
          Complex.exp (-(2 * π * Complex.I * x * ξ)) * Complex.besselJ 0 (2 * π * x))
        atTop (𝓝 (if |ξ| < 1 then ((π * Real.sqrt (1 - ξ ^ 2))⁻¹ : ℂ) else 0)) := by sorry

  theorem SFIT.fourier_one_add_sq_cpow {ν : ℂ} (hν : 0 < ν.re) {ξ : ℝ} (hξ : ξ ≠ 0) :
      𝓕 (fun x : ℝ => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) ξ =
        2 * (π : ℂ) ^ (ν + 1 / 2) / Complex.Gamma (ν + 1 / 2) * (|ξ| : ℂ) ^ ν *
          besselK ν (2 * π * |ξ|) := by sorry
  ```
  and the improper form of the last one under `-1/2 < ν.re`, `ν.re ≤ 0`, as a `Tendsto` of
  `∫ x in -R..R`.
  *Present.* Mathlib `Complex.besselJ`, `Complex.Gamma`, beta integrals; nothing on these
  transforms. Siblings, proved: Poisson's integral `DLMF.Bessel.besselJ_eq_poisson_integral`
  (DLMF 10.9.4, $\mathrm{Re}\,\nu>-\frac12$, real argument), Sonine's first integral in angular
  form `DLMF.Bessel.besselJ_sonine_angular` ($\int_0^{\pi/2}J_\mu(z\sin t)\sin^{\mu+1}t
  \cos^{2\nu+1}t\,dt=2^\nu\Gamma(\nu+1)z^{-\nu-1}J_{\mu+\nu+1}(z)$), Schläfli's form
  `DLMF.Bessel.besselK_ofReal_eq_integral_schlafli` and Basset-type
  `DLMF.Bessel.besselK_eq_integral_cosh` (all four proved), and 1.11 above.
  *Route.* (a) $n=1$ is Poisson's integral with $\nu=a+\frac12$, $x=2\pi|\xi|$. General $n$:
  apply 1.11 to $f_0(r)=(1-r^2)^a\mathbf 1_{r<1}$ and evaluate the radial integral with
  Sonine's integral ($\mu=n/2-1$, $\nu=a$, $z=2\pi\|\xi\|$, $r=\sin t$). The value at $0$ is a
  polar-coordinates beta integral. (b) $\pi^{-1}m_{-1/2}$ is even, integrable, of bounded
  variation near every $\xi$ with $|\xi|\ne1$, and has transform $J_0(2\pi|x|)$ by (a); apply
  1.10. (c) Write $(1+x^2)^{-s}=\Gamma(s)^{-1}\int_0^\infty t^{s-1}e^{-t(1+x^2)}dt$, exchange
  the integrals (Fubini), use `fourier_gaussian_pi`, and recognize Schläfli's integral. (d)
  needs a uniform Dirichlet-test bound on the tails and analytic continuation in $\nu$ (or
  Basset's integral DLMF 10.32.11, not in lean-DLMF); it is the hard step.
  *Size.* M — (a)–(c) assemble proved sibling integrals; (d) is a genuine argument.

* **1.13. Exponential, Poisson-kernel, hyperbolic-secant, indicator and triangle pairs.**
  [Family: 1.13, 1.15, 1.16] (a) On $V$ with $n=\dim V$,
  $\mathcal F(e^{-2\pi\|x\|})(\xi)=\Gamma(\frac{n+1}2)\pi^{-(n+1)/2}(1+\|\xi\|^2)^{-(n+1)/2}$.
  (b) For $t>0$, $\int P_t=1$, $\widehat{P_t}(\xi)=e^{-2\pi t\|\xi\|}$, and $P_s*P_t=P_{s+t}$
  for $s,t>0$. (c) On $\mathbb R$: $\mathcal F(\mathrm{sech}\,\pi x)=\mathrm{sech}\,\pi\xi$; for
  $\mathrm{Re}\,\nu>0$, $\mathcal F(\mathrm{sech}^\nu\pi x)(\xi)=2^{\nu-1}(\pi\Gamma(\nu))^{-1}
  \Gamma(\frac\nu2+i\xi)\Gamma(\frac\nu2-i\xi)$; for $|a|<1$ (the synopsis has $0\le a<1$),
  $\mathcal F\bigl(\sin\pi a/(2(\cosh\pi x+\cos\pi a))\bigr)(\xi)=\sinh(2\pi a\xi)/\sinh(2\pi\xi)$
  for $\xi\ne0$ and $=a$ at $\xi=0$. (d) $\mathcal F\mathbf 1_{[-1,1]}(\xi)=2\,\mathrm{sinc}(2\pi
  \xi)$ and $\mathcal F(1-|x|)_+(\xi)=\mathrm{sinc}(\pi\xi)^2$ for all $\xi$, with
  `Real.sinc` carrying the values at $\xi=0$.
  *Lean shape.*
  ```lean
  theorem SFIT.fourier_exp_neg_two_pi_norm (ξ : V) :
      𝓕 (fun x : V => (Real.exp (-(2 * π * ‖x‖)) : ℂ)) ξ =
        ((Real.Gamma ((finrank ℝ V + 1) / 2) * π ^ (-((finrank ℝ V + 1 : ℝ) / 2)) *
          (1 + ‖ξ‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) : ℝ) : ℂ) := by sorry

  theorem SFIT.fourier_poissonKernel {t : ℝ} (ht : 0 < t) (ξ : V) :
      𝓕 (fun x => (poissonKernel t x : ℂ)) ξ = Real.exp (-(2 * π * t * ‖ξ‖)) := by sorry

  theorem SFIT.convolution_poissonKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
      convolution (poissonKernel s) (poissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume =
        poissonKernel (V := V) (s + t) := by sorry

  theorem SFIT.fourier_cosh_pi_cpow_neg {ν : ℂ} (hν : 0 < ν.re) (ξ : ℝ) :
      𝓕 (fun x : ℝ => (Real.cosh (π * x) : ℂ) ^ (-ν)) ξ =
        2 ^ (ν - 1) / (π * Complex.Gamma ν) *
          (Complex.Gamma (ν / 2 + ξ * Complex.I) * Complex.Gamma (ν / 2 - ξ * Complex.I)) :=
    by sorry

  theorem SFIT.fourier_sin_div_cosh_add_cos {a : ℝ} (ha : |a| < 1) (ξ : ℝ) :
      𝓕 (fun x : ℝ => ((Real.sin (π * a) /
          (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
        if ξ = 0 then (a : ℂ) else
          ((Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ) : ℝ) : ℂ) := by sorry

  theorem SFIT.fourier_indicator_Icc (ξ : ℝ) :
      𝓕 ((Set.Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℂ)) ξ = 2 * Real.sinc (2 * π * ξ) :=
    by sorry

  theorem SFIT.fourier_triangle (ξ : ℝ) :
      𝓕 (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) ξ = Real.sinc (π * ξ) ^ 2 := by sorry
  ```
  plus `integral_poissonKernel` ($=1$), and the $\nu=1$ self-duality as a corollary.
  *Present.* TauCeti `TauCeti.fourier_exp_neg_mul_abs` and
  `TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc` ($n=1$ of (a), (b)),
  `TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure` (semigroup for measures). Siblings,
  proved: `Complex.fourier_inv_cosh_mul` (DLMFMathlib `HyperbolicSecantPoisson`, in Mathlib's
  normalization, $\mathcal F(1/\cosh rx)(\xi)=(\pi/r)/\cosh(\pi^2\xi/r)$; $r=\pi$ is the
  self-duality), `DLMF.AlgebraicAnalytic.fourierTransform_sinh_div_sinh` (DLMF Table 1.14.1
  row 7, the inverse pair of the ratio pair), `DLMF.AlgebraicAnalytic.fourierTransform_indicator`
  and `tendsto_fourierTransform_sin_sq` (DLMF normalization); DLMFMathlib
  `Analysis/Fourier/PoissonKernel` (line kernel).
  *Route.* (a) Subordination $e^{-\beta}=\pi^{-1/2}\int_0^\infty u^{-1/2}e^{-u}e^{-\beta^2/4u}du$,
  Fubini, `fourier_gaussian_innerProductSpace`, then a Gamma integral. (b) Inversion
  (`Continuous.fourierInv_fourier_eq`) of (a) and dilation (`TauCeti.fourier_comp_smul`); the
  semigroup law from `Real.fourier_mul_convolution_eq` and uniqueness 1.9(b), both sides
  continuous. (c) Substitute $w=e^{2\pi x}/(1+e^{2\pi x})$ to get a beta integral
  (`Complex.Gamma_mul_Gamma_eq_betaIntegral`); the ratio pair by Fourier inversion from the
  lean-DLMF pair rescaled. (d) The indicator is a direct interval integral; the triangle is
  $\mathbf 1_{[-1/2,1/2]}*\mathbf 1_{[-1/2,1/2]}$ and the convolution theorem.
  *Size.* M — several short computations; the $n$-dimensional subordination step is the only
  real argument.

**Not selected.** 1.1 (within 1.2), 1.3 (covered), 1.4 (covered), 1.5 (routine: radiality of
radial transforms is `Real.fourier_comp_linearIsometry` plus transitivity of the orthogonal
group on spheres; the tensor rule is Fubini on `WithLp 2 (V × W)`, since `V × W` itself carries
the sup norm), 1.6 (routine corollary of `Real.contDiff_fourier` with `integrable_one_add_norm`,
which gives the moments $\|x\|^k|f|$ for $k<N-n$), 1.7 (covered), 1.8 (routine corollary of
`fourier_gaussian_innerProductSpace`; $K_\delta$ by scaling), 1.14 (within 1.12), 1.15 and 1.16
(within 1.13).

## 2. The Fourier transform on L² and Lᵖ

Mathlib has the $L^2$ transform as a linear isometry equivalence with Parseval's identity, and
TauCeti identifies it with the Fourier integral on $L^1\cap L^2$, proves the Hausdorff–Young
inequality with constant one for integrable $f\in L^p$, and develops the Hermite functions
(Schwartz membership, oscillator equation, orthonormal basis, eigenrelation, $\mathcal F^4=I$ on
$L^2(\mathbb R)$). Missing are the truncation formula and the identities $\mathcal F^{-1}f=
\hat f(-\cdot)$, $\mathcal F^2f=\tilde f$, $\int f\hat g=\int\hat fg$ on $L^2(V)$; the
transform on $L^p$, $1<p<2$, and the sharp Babenko–Beckner constant; Heisenberg's inequality;
the entire extension for compact support; the Paley–Wiener theorems for an interval, a
half-line and a strip; the sampling theorem; and the whole theory of the Fourier cosine and
sine transforms, which neither library defines. lean-DLMF proves the cosine and sine inversion,
Parseval and most of the pairs, in its normalization. The section needs the $L^p$ transform,
the cosine and sine transforms with their $L^2$ versions, even and odd extensions, and a
predicate for exponential type.

Sources: [mathematical synopsis](SYNOPSIS.md#2-the-fourier-transform-on-l²-and-lᵖ); [coverage inventory](STRUCTURE.md#2-the-fourier-transform-on-l²-and-lᵖ).

**Definitions needed.**

- `SFIT.fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
  Lp ℂ p (volume : Measure V) →L[ℂ] Lp ℂ p.conjExponent (volume : Measure V)`, the continuous
  extension (Mathlib `LinearMap.extendOfNorm`, `Analysis/Normed/Operator/Extend.lean`) of the
  Schwartz transform along the dense `SchwartzMap.toLpCLM` (`SchwartzMap.denseRange_toLpCLM`),
  bounded by TauCeti's Hausdorff–Young. Junk: `0` for `p > 2`; statements assume `p ≤ 2`.
  Needs the instance `Fact (1 ≤ p.conjExponent)`. Bridge lemmas to `Lp.fourierTransformₗᵢ` at
  `p = 2` and to `Real.Lp.fourierTransformCLM` at `p = 1`.
- `SFIT.evenExtension (f : ℝ → E) : ℝ → E := fun x => f |x|` and
  `SFIT.oddExtension f x := Real.sign x • f |x|` (value $0$ at $0$, a null set).
- `SFIT.fourierCos (f : ℝ → E) (ξ : ℝ) : E := (2 : ℝ) • ∫ x in Set.Ioi 0,
  Real.cos (2 * π * x * ξ) • f x`, and `SFIT.fourierSin` with `Real.sin`. Junk $0$ when $f$ is
  not integrable on $(0,\infty)$, which matches `𝓕` of the extensions, so the bridges
  `fourierCos f = 𝓕 (evenExtension f)` and `fourierSin f = Complex.I • 𝓕 (oddExtension f)`
  hold when `f` is integrable on $(0,\infty)$. Bridge to lean-DLMF (unconditional):
  `fourierCos f ξ = √(2π) • DLMF.AlgebraicAnalytic.fourierCosTransform f (2πξ)`, likewise sine.
- `SFIT.fourierCosL2`, `SFIT.fourierSinL2 :
  Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Set.Ioi 0))`,
  built from Mathlib's `Lp.fourierTransformₗᵢ` on the even (odd) subspace of $L^2(\mathbb R)$.
- `SFIT.HasExponentialTypeLE (F : ℂ → E) (τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C, ∀ z, ‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖)`, with a defining iff lemma.
- `SFIT.oversamplingKernel (c y : ℝ) : ℝ`, equal to
  $(\cos\pi y-\cos\pi cy)/(\pi^2(c-1)y^2)$ for $y\ne0$ and $(c+1)/2$ at $y=0$ (its limit);
  statements assume `1 < c`.

* **2.1. Plancherel theorem: truncation and the identities on L².** [Family: 2.1, 2.2] Let
  $E$ be a complex inner product space. (a) For $f\in L^2(V;E)$,
  $\|\mathcal F(f\mathbf 1_{B(0,N)})-\mathcal Ff\|_{L^2}\to0$ as $N\to\infty$, where
  $\mathcal F(f\mathbf 1_{B(0,N)})$ is the Fourier integral of an $L^1\cap L^2$ function. (b) For
  $f\in L^2$: $\mathcal F^{-1}f(x)=\mathcal Ff(-x)$ a.e., $\mathcal F^2f=\tilde f$ a.e. and
  $\mathcal F^4=I$. (c) For $f,g\in L^2(V;\mathbb C)$, $\int f\,\mathcal Fg=\int\mathcal Ff\,g$.
  *Lean shape.*
  ```lean
  variable [InnerProductSpace ℂ E]

  theorem SFIT.tendsto_eLpNorm_fourier_indicator_ball_sub {f : V → E} (hf : MemLp f 2) :
      Tendsto (fun N : ℝ => eLpNorm (𝓕 ((Metric.ball (0 : V) N).indicator f) -
        ⇑(𝓕 (hf.toLp f) : Lp E 2 (volume : Measure V))) 2 volume) atTop (𝓝 0) := by sorry

  theorem SFIT.coeFn_fourierInv_Lp (f : Lp E 2 (volume : Measure V)) :
      ⇑(𝓕⁻ f) =ᵐ[volume] fun x => (𝓕 f : V → E) (-x) := by sorry

  theorem SFIT.coeFn_fourier_fourier_Lp (f : Lp E 2 (volume : Measure V)) :
      ⇑(𝓕 (𝓕 f)) =ᵐ[volume] fun x => (f : V → E) (-x) := by sorry

  theorem SFIT.integral_mul_fourier_Lp (f g : Lp ℂ 2 (volume : Measure V)) :
      ∫ x, (f : V → ℂ) x * (𝓕 g : V → ℂ) x = ∫ x, (𝓕 f : V → ℂ) x * (g : V → ℂ) x := by
    sorry
  ```
  *Present.* Mathlib `MeasureTheory.Lp.fourierTransformₗᵢ`, `Lp.norm_fourier_eq`,
  `Lp.inner_fourier_eq`, `SchwartzMap.toLp_fourier_eq`; TauCeti
  `MeasureTheory.Integrable.coeFn_fourier_toLp`, `SchwartzMap.fourierInv_apply_eq_fourier_neg`,
  `TauCeti.fourier_fourier_fourier_fourier` ($L^2(\mathbb R)$ only). Siblings: DLMFMathlib
  `Analysis/Fourier/L2Compatibility` (on $\mathbb R$, proved closure); lean-codes
  `ToMathlib/Analysis/Fourier/Plancherel.lean` (general $V$, no `sorry` in the file).
  *Route.* (a) Truncations converge in $L^2$ by dominated convergence; each lies in
  $L^1\cap L^2$, where TauCeti identifies the two transforms; the $L^2$ transform is an
  isometry. (b), (c) Both sides are continuous on $L^2$ and agree on the dense image of
  $\mathcal S$; reflection is `Lp.compMeasurePreserving` along `Measure.measurePreserving_neg`.
  *Size.* S — density and continuity arguments only.

* **2.3. Lᵖ and the Hausdorff–Young inequality.** (a) For $1\le p\le2$ there is a continuous
  linear map $\mathcal F_p:L^p(V)\to L^{p'}(V)$ of norm at most $1$ that agrees a.e. with the
  Fourier integral on $L^1\cap L^p$, with the $L^2$ transform for $p=2$, and, for $f=f_1+f_2$
  with $f_1\in L^1$, $f_2\in L^2$, equals $\hat f_1+\mathcal F_2f_2$ a.e. (so the
  decomposition does not matter). (b) For $1<p<2$ the norm of $\mathcal F_p$ is exactly
  $B_p^n$, $B_p=(p^{1/p}(p')^{-1/p'})^{1/2}<1$, attained by Gaussians (Babenko–Beckner).
  *Lean shape.*
  ```lean
  theorem SFIT.coeFn_fourierLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≤ 2) {f : V → ℂ}
      (hf : Integrable f) (hfp : MemLp f p) :
      ⇑(fourierLp p (hfp.toLp f)) =ᵐ[volume] 𝓕 f := by sorry

  theorem SFIT.norm_fourierLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≤ 2) :
      ‖(fourierLp p : Lp ℂ p (volume : Measure V) →L[ℂ] _)‖ ≤ 1 := by sorry

  theorem SFIT.coeFn_fourierLp_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≤ 2)
      {f₁ f₂ : V → ℂ} (h₁ : Integrable f₁) (h₂ : MemLp f₂ 2) (hf : MemLp (f₁ + f₂) p) :
      ⇑(fourierLp p (hf.toLp _)) =ᵐ[volume]
        𝓕 f₁ + ⇑(𝓕 (h₂.toLp f₂) : Lp ℂ 2 (volume : Measure V)) := by sorry

  theorem SFIT.norm_fourierLp_eq {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
      ‖(fourierLp (ENNReal.ofReal p) : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) →L[ℂ] _)‖
        = (p ^ (1 / p) * p.conjExponent ^ (-1 / p.conjExponent)) ^
            ((finrank ℝ V : ℝ) / 2) := by sorry
  ```
  *Present.* TauCeti `MeasureTheory.Integrable.eLpNorm_fourier_le` (constant one, for
  integrable $f$), `MeasureTheory.Integrable.memLp_fourier`, the Riesz–Thorin theorem.
  *Route.* (a) Define by extension from Schwartz; agreement on $L^1\cap L^p$ by approximating
  simultaneously in $L^1$ and $L^p$ (truncate, then mollify), using
  `Real.Lp.fourierTransformCLM` for uniform convergence; the decomposition claim from
  agreement on $L^1\cap L^p$ and $L^2\cap L^p$. (b) Beckner's proof: the two-point
  hypercontractive inequality, tensorization and the central limit theorem, or Lieb's
  theorem that Gaussian kernels have Gaussian maximizers; the lower bound by testing on
  $e^{-\pi\|x\|^2}$.
  *Size.* L — (a) is M, the sharp constant (b) is substantial new theory.

* **2.4. Heisenberg uncertainty principle.** For $f\in\mathcal S(V)$, $n=\dim V\ge1$ and
  $y,z\in V$,
  $\|f\|_2^2\le\frac{4\pi}n\bigl(\int\|x-y\|^2|f|^2\bigr)^{1/2}
  \bigl(\int\|\xi-z\|^2|\hat f|^2\bigr)^{1/2}$, stated in Lean in the squared form
  $\|f\|_2^4\le\frac{16\pi^2}{n^2}\bigl(\int\|x-y\|^2|f|^2\bigr)
  \bigl(\int\|\xi-z\|^2|\hat f|^2\bigr)$. For $n=1$, $y=z=0$ and $f\ne0$, equality holds
  iff $f(x)=Ae^{-Bx^2}$ with $B>0$ (with $|A|^2=(2B/\pi)^{1/2}$ when $\|f\|_2=1$). The
  one-dimensional inequality holds for $f\in L^2(\mathbb R)$ with $xf$, $\xi\hat f\in L^2$
  and $|x|^{1/2}f(x)\to0$.
  *Lean shape.*
  ```lean
  theorem SFIT.sq_integral_norm_sq_le [Nontrivial V] (f : 𝓢(V, ℂ)) (y z : V) :
      (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
        (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by sorry

  theorem SFIT.sq_integral_norm_sq_eq_iff (f : 𝓢(ℝ, ℂ)) :
      (∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
          (∫ x, x ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ξ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ↔
        ∃ (A : ℂ) (B : ℝ), 0 < B ∧ ∀ x, f x = A * Real.exp (-(B * x ^ 2)) := by sorry
  ```
  and the $L^2$ version with `MemLp (fun x => x • f x) 2` and
  `MemLp (fun ξ => ξ • 𝓕 f ξ) 2` hypotheses (the integrals are then finite, so no junk).
  *Present.* TauCeti's weighted integration-by-parts inequality
  (`TauCeti/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`, compactly supported $C^1$),
  Mathlib Plancherel on $\mathcal S$ and `SchwartzMap.fourier_lineDerivOp_eq`; TauCeti
  translation/modulation rules to reduce to $y=z=0$.
  *Route.* $n\|f\|_2^2=-2\,\mathrm{Re}\sum_j\int x_j\,\partial_jf\,\bar f$ (integration by parts
  on $\mathcal S$), Cauchy–Schwarz, and $\|\partial_jf\|_2=2\pi\|\xi_j\hat f\|_2$ by Plancherel;
  equality in Cauchy–Schwarz forces $f'=-2Bxf$, an ODE whose solutions are Gaussians. The
  $L^2$ version by approximation (Weyl), which is the delicate part.
  *Size.* M — one real argument plus the equality case.

* **2.7. Fourier support and compact support.** (a) If $f\in L^1(\mathbb R^n)$ has compact
  support, then $\hat f$ is the restriction of an entire function on $\mathbb C^n$. (b) If
  $V$ is nontrivial, $f\in L^1(V;E)$ and both $f$ and $\hat f$ have compact support, then $f=0$ a.e.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_differentiable_fourier_of_hasCompactSupport {ι : Type*} [Fintype ι]
      {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) (hc : HasCompactSupport f) :
      ∃ U : (ι → ℂ) → ℂ, Differentiable ℂ U ∧
        ∀ ξ : EuclideanSpace ℝ ι, U (fun i => (ξ i : ℂ)) = 𝓕 f ξ := by sorry

  theorem SFIT.Fourier.ae_eq_zero_of_hasCompactSupport_fourier [Nontrivial V]
      {f : V → E} (hf : Integrable f)
      (hc : HasCompactSupport f) (hc' : HasCompactSupport (𝓕 f)) : f =ᵐ[volume] 0 := by
    sorry
  ```
  *Present.* Mathlib parametric differentiation
  (`hasFDerivAt_integral_of_dominated_of_fderiv_le`), which gives `Differentiable ℂ` on
  `ι → ℂ` directly, with no appeal to Hartogs. Sibling: lean-codes
  `ToMathlib/Analysis/Fourier/PaleyWiener.lean`, `PaleyWiener.fourierLaplace` and
  `PaleyWiener.fourier_eq_fourierLaplace` (no `sorry` in the file; for $\psi$ on `m → ℝ`).
  *Route.* (a) Dominated differentiation of $\zeta\mapsto\int f(x)e^{-2\pi i x\cdot\zeta}dx$,
  the exponential being bounded on the support. (b) Restrict the entire extension to complex
  lines through real points: a one-variable entire function vanishing on a real interval is
  zero (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), so $\hat f=0$; then
  1.9(b).
  *Size.* S — one dominated-differentiation argument and the identity theorem.

* **2.8. Paley–Wiener theorem.** Let $R>0$ and $F:\mathbb C\to\mathbb C$. Then $F$ is entire,
  of exponential type at most $2\pi R$, and $F|_{\mathbb R}\in L^2$ if and only if
  $F(z)=\int_{-R}^R\varphi(\xi)e^{2\pi iz\xi}d\xi$ for some $\varphi\in L^2(-R,R)$. In that
  case $\mathcal F(F|_{\mathbb R})$ vanishes a.e. outside $[-R,R]$ and equals $\varphi$ a.e. on
  it.
  *Lean shape.*
  ```lean
  theorem SFIT.differentiable_and_hasExponentialTypeLE_and_memLp_iff {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} :
      (Differentiable ℂ F ∧ HasExponentialTypeLE F (2 * π * R) ∧
          MemLp (fun x : ℝ => F x) 2) ↔
        ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Set.Icc (-R) R)) ∧
          ∀ z, F z = ∫ ξ in -R..R, φ ξ * Complex.exp (2 * π * Complex.I * z * ξ) := by
    sorry

  theorem SFIT.fourier_ae_eq_zero_of_hasExponentialTypeLE {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
      (hF : Differentiable ℂ F) (hτ : HasExponentialTypeLE F (2 * π * R))
      (h2 : MemLp (fun x : ℝ => F x) 2) :
      ∀ᵐ ξ ∂volume, R < |ξ| → (𝓕 (h2.toLp _) : ℝ → ℂ) ξ = 0 := by sorry
  ```
  *Present.* Mathlib $L^2$ transform, Phragmén–Lindelöf (`PhragmenLindelof.*`), Cauchy's
  theorem on rectangles. Sibling: lean-codes `PaleyWiener.fourierInv_eq_zero_of_bound` and
  `PaleyWiener.fourierInv_of_bound` (support from bounds
  $C_N(1+\|\zeta\|)^{-N}e^{2\pi\sum\rho_i|\mathrm{Im}\,\zeta_i|}$, no `sorry` in the file).
  *Route.* "If": differentiate under the integral; Cauchy–Schwarz gives the type bound;
  Plancherel gives $L^2$. "Only if": mollify ($F_\varepsilon=F\cdot\hat\psi_\varepsilon$ with
  $\psi_\varepsilon\in C_c^\infty(-\varepsilon,\varepsilon)$), prove
  $|F_\varepsilon(x+iy)|\le C e^{2\pi(R+\varepsilon)|y|}(1+|x|)^{-N}$ by Phragmén–Lindelöf in
  quadrants, apply the lean-codes support theorem, let $\varepsilon\to0$ in $L^2$.
  *Size.* L — Phragmén–Lindelöf bookkeeping and the $L^2$ limit.

* **2.9. Paley–Wiener theorems for a half-line and a strip.** [Family: 2.9, 2.10] (a) For
  $f\in L^2(\mathbb R)$: $\hat f=0$ a.e. on $(-\infty,0)$ iff there is $F$ holomorphic on
  $\{\mathrm{Im}\,z>0\}$ with $\sup_{y>0}\|F(\cdot+iy)\|_{L^2}<\infty$ and
  $\|F(\cdot+iy)-f\|_{L^2}\to0$ as $y\to0^+$; then
  $F(z)=\int_0^\infty\hat f(\xi)e^{2\pi iz\xi}d\xi$. (b) For $f\in L^2(\mathbb R)$ and $a>0$:
  $f$ agrees a.e. with the restriction of some $F$ holomorphic on $\{|\mathrm{Im}\,z|<a\}$ with
  $\sup_{|y|<a}\|F(\cdot+iy)\|_{L^2}<\infty$ iff $e^{2\pi a|\xi|}\hat f\in L^2$.
  *Lean shape.*
  ```lean
  theorem SFIT.fourier_ae_eq_zero_Iio_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
      (∀ᵐ ξ ∂volume, ξ < 0 → (𝓕 f : ℝ → ℂ) ξ = 0) ↔
        ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.im} ∧
          (∃ C : ℝ≥0∞, C < ⊤ ∧
            ∀ y > 0, eLpNorm (fun x : ℝ => F (x + y * Complex.I)) 2 volume ≤ C) ∧
          Tendsto (fun y : ℝ => eLpNorm (fun x : ℝ => F (x + y * Complex.I) - f x) 2 volume)
            (𝓝[>] 0) (𝓝 0) := by sorry

  theorem SFIT.memLp_exp_mul_fourier_iff (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ}
      (ha : 0 < a) :
      MemLp (fun ξ => Real.exp (2 * π * a * |ξ|) • (𝓕 f : ℝ → ℂ) ξ) 2 ↔
        ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | |z.im| < a} ∧
          (∀ᵐ x ∂volume, F x = f x) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y, |y| < a →
            eLpNorm (fun x : ℝ => F (x + y * Complex.I)) 2 volume ≤ C := by sorry
  ```
  with the formula for $F$ as a separate lemma.
  *Present.* Mathlib $L^2$ transform and Plancherel; TauCeti Hardy spaces on the disc
  (`TauCeti/Analysis/Fourier/Hardy/`) are not the half-plane spaces.
  *Route.* Sufficiency in (a) and necessity in (b): define $F$ by the Fourier integral, which
  converges absolutely, and use Plancherel in $x$ for fixed $y$. The converse: for $y>0$ the
  transform of $F(\cdot+iy)$ is $e^{-2\pi y\xi}G(\xi)$ with $G$ independent of $y$ (Cauchy's
  theorem on long rectangles, horizontal sides killed along a sequence by the $L^2$ bound),
  then $y\to0$ and the uniform bound force $G=\hat f$ and $G=0$ on $\xi<0$. (b) is the same
  argument in both half-strips.
  *Size.* L — the contour argument with only $L^2$ control is the core of the theory.

* **2.11. Sampling theorem.** Let $f:\mathbb R\to\mathbb C$ be continuous with
  $|f(x)|\le A(1+x^2)^{-1}$ and $\hat f(\xi)=0$ for $|\xi|>\frac12$. Then for every $x$,
  $f(x)=\sum_{n\in\mathbb Z}f(n)\,\mathrm{sinc}(\pi(x-n))$ and
  $\int|f|^2=\sum_n|f(n)|^2$. If $c>1$, also $f(x)=\sum_nc^{-1}f(n/c)K_c(x-n/c)$ with the
  oversampling kernel $K_c$.
  *Lean shape.*
  ```lean
  theorem SFIT.hasSum_sinc_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
      (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
      HasSum (fun n : ℤ => f n * Real.sinc (π * (x - n))) (f x) := by sorry

  theorem SFIT.hasSum_norm_sq_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
      (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) :
      HasSum (fun n : ℤ => ‖f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by sorry

  theorem SFIT.hasSum_oversampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
      (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0)
      {c : ℝ} (hc1 : 1 < c) (x : ℝ) :
      HasSum (fun n : ℤ => c⁻¹ * f (n / c) * oversamplingKernel c (x - n / c)) (f x) := by
    sorry
  ```
  `Real.sinc` carries the value $1$ at $x=n$, so no case split is needed.
  *Present.* Mathlib `Real.sinc`, `Real.tsum_eq_tsum_fourier_of_rpow_decay`,
  `has_pointwise_sum_fourier_series_of_summable`, `tsum_sq_fourierCoeff`,
  `Continuous.fourierInv_fourier_eq`.
  *Route.* $\hat f$ is continuous with compact support, hence integrable, so
  $f(x)=\int_{-1/2}^{1/2}\hat f(\xi)e^{2\pi ix\xi}d\xi$. The $1$-periodization of $\hat f$ has
  Fourier coefficients $f(-n)$, summable by the decay bound, so it equals its Fourier series;
  integrating term by term gives the sinc series. Parseval on the circle plus Plancherel
  ($f\in L^1\cap L^2$) gives the norm identity. Oversampling: the same with period $c$ and the
  trapezoid multiplier whose inverse transform is $K_c$.
  *Size.* M — standard but several summation exchanges.

* **2.12. Cosine and sine transforms on L¹.** [Family: 2.12, 2.14] Let $f,g\in L^1(0,\infty)$.
  (a) $\mathcal F_cf$, $\mathcal F_sf$ are bounded by $2\|f\|_1$, continuous, and tend to $0$ at
  infinity. (b) If $x>0$, $\delta>0$ and $f$ has bounded variation on $[x-\delta,x+\delta]$
  (with $\delta<x$), then
  $\frac12(f(x+0)+f(x-0))=\lim_R2\int_0^R\mathcal F_cf(\xi)\cos(2\pi x\xi)d\xi=
  \lim_R2\int_0^R\mathcal F_sf(\xi)\sin(2\pi x\xi)d\xi$. (c) $h(x)=\int_0^\infty f(y)[g(x+y)+
  g(|x-y|)]dy$ is integrable on $(0,\infty)$ and $\mathcal F_ch=\mathcal F_cf\cdot\mathcal F_cg$.
  *Lean shape.*
  ```lean
  theorem SFIT.fourierCos_eq_fourier_evenExtension (f : ℝ → E) (ξ : ℝ) :
      fourierCos f ξ = 𝓕 (evenExtension f) ξ := by sorry

  theorem SFIT.tendsto_fourierCos_inversion {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0))
      {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
      (hbv : BoundedVariationOn f (Set.Icc (x - δ) (x + δ))) {a b : ℂ}
      (ha : Tendsto f (𝓝[>] x) (𝓝 a)) (hb : Tendsto f (𝓝[<] x) (𝓝 b)) :
      Tendsto (fun R : ℝ => 2 * ∫ ξ in 0..R, fourierCos f ξ * Real.cos (2 * π * x * ξ))
        atTop (𝓝 ((a + b) / 2)) := by sorry

  theorem SFIT.fourierCos_cosineConvolution {f g : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0))
      (hg : IntegrableOn g (Set.Ioi 0)) (ξ : ℝ) :
      fourierCos (fun x => ∫ y in Set.Ioi 0, f y * (g (x + y) + g |x - y|)) ξ =
        fourierCos f ξ * fourierCos g ξ := by sorry
  ```
  with the sine analogues, the bound, continuity, decay and integrability of $h$.
  *Present.* No definition upstream. TauCeti
  `MeasureTheory.Integrable.tendsto_integral_sin_smul_atTop`.
  Siblings, proved: `DLMF.AlgebraicAnalytic.tendsto_fourierCosTransform_inversion` and
  `tendsto_fourierSinTransform_inversion` (DLMF 1.14.11–12, same hypotheses, DLMF
  normalization).
  *Route.* Everything through the bridge to $\mathcal F$ of the even and odd extensions: (a)
  from 1.2, (b) from 1.10 applied to the extension at $x>0$, (c) since $h$ restricted from
  $f_e*g_e$, from `Real.fourier_mul_convolution_eq`.
  *Size.* S — definitions and transport from section 1.

* **2.13. Cosine and sine transforms on L².** $\mathcal F_c$ and $\mathcal F_s$ extend from
  $L^1\cap L^2(0,\infty)$ to unitary operators of $L^2(0,\infty)$ with $\mathcal F_c^2=
  \mathcal F_s^2=I$, and for $f\in L^1(0,\infty)$, $a>0$,
  $\mathcal F_c[f(a\cdot)](\xi)=a^{-1}\mathcal F_cf(\xi/a)$, likewise for $\mathcal F_s$.
  *Lean shape.*
  ```lean
  theorem SFIT.coeFn_fourierCosL2 {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0))
      (hf2 : MemLp f 2 (volume.restrict (Set.Ioi 0))) :
      ⇑(fourierCosL2 (hf2.toLp f)) =ᵐ[volume.restrict (Set.Ioi 0)] fourierCos f := by sorry

  theorem SFIT.fourierCosL2_fourierCosL2
      (f : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
      fourierCosL2 (fourierCosL2 f) = f := by sorry

  theorem SFIT.fourierCos_comp_mul {a : ℝ} (ha : 0 < a) (f : ℝ → E) (ξ : ℝ) :
      fourierCos (fun x => f (a * x)) ξ = a⁻¹ • fourierCos f (ξ / a) := by sorry
  ```
  Parseval $\int\mathcal F_cf\,\overline{\mathcal F_cg}=\int f\bar g$ is then
  `LinearIsometryEquiv.inner_map_map`.
  *Present.* Mathlib `Lp.fourierTransformₗᵢ`. Siblings, proved:
  `DLMF.AlgebraicAnalytic.integral_fourierCosTransform_mul` and `integral_fourierSinTransform_mul`
  (bilinear Parseval on $L^1\cap L^2$, DLMF normalization).
  *Route.* $f\mapsto2^{-1/2}f_e$ is an isometry of $L^2(0,\infty)$ onto the even subspace of
  $L^2(\mathbb R)$; $\mathcal F$ maps that subspace onto itself (it commutes with reflection, by
  2.1(b)) and squares to the identity on it; restrict. The dilation rule is a substitution.
  *Size.* M — the isometry construction on a subspace of `Lp` is the work.

* **2.15. Cosine and sine pairs.** For $\mathrm{Re}\,a>0$ and real $\xi$:
  $\mathcal F_c(e^{-2\pi ax})(\xi)=a/(\pi(a^2+\xi^2))$,
  $\mathcal F_s(e^{-2\pi ax})(\xi)=\xi/(\pi(a^2+\xi^2))$; for $\mathrm{Re}\,a>0$ (the synopsis
  has $a>0$) and $\xi>0$, $\mathcal F_c((x^2+a^2)^{-1})(\xi)=(\pi/a)e^{-2\pi a\xi}$ and, as an
  improper integral, $\lim_R2\int_0^R\frac{x\sin2\pi x\xi}{x^2+a^2}dx=\pi e^{-2\pi a\xi}$; and
  $\mathcal F_c(e^{-\pi x^2})=e^{-\pi\xi^2}$, $\mathcal F_s(xe^{-\pi x^2})=\xi e^{-\pi\xi^2}$.
  *Lean shape.*
  ```lean
  theorem SFIT.fourierCos_exp_neg {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
      fourierCos (fun x : ℝ => Complex.exp (-(2 * π * a * x))) ξ =
        a / (π * (a ^ 2 + ξ ^ 2)) := by sorry

  theorem SFIT.fourierCos_inv_sq_add_sq {a : ℂ} (ha : 0 < a.re) {ξ : ℝ} (hξ : 0 < ξ) :
      fourierCos (fun x : ℝ => ((x : ℂ) ^ 2 + a ^ 2)⁻¹) ξ =
        π / a * Complex.exp (-(2 * π * a * ξ)) := by sorry

  theorem SFIT.tendsto_sin_div_sq_add_sq {a : ℂ} (ha : 0 < a.re) {ξ : ℝ} (hξ : 0 < ξ) :
      Tendsto (fun R : ℝ => 2 * ∫ x in 0..R,
          Real.sin (2 * π * x * ξ) * ((x : ℂ) / ((x : ℂ) ^ 2 + a ^ 2)))
        atTop (𝓝 (π * Complex.exp (-(2 * π * a * ξ)))) := by sorry
  ```
  and the sine and Gaussian pairs.
  *Present.* TauCeti `TauCeti.integral_Ioi_exp_neg_mul_mul_cos` (the real-$a$ cosine pair).
  Siblings, proved (DLMF normalization): `DLMF.AlgebraicAnalytic.fourierCosTransform_exp_neg`,
  `fourierSinTransform_exp_neg`, `fourierCosTransform_inv_sq_add_sq`,
  `tendsto_fourierSinTransform_div_sq_add_sq`, `fourierCosTransform_gaussian`,
  `fourierSinTransform_mul_gaussian` (all complex parameter).
  *Route.* Port through the bridge `fourierCos f ξ = √(2π) • fourierCosTransform f (2πξ)`.
  *Size.* S — port of proved sibling tables.

**Not selected.** 2.2 (within 2.1), 2.5 (routine renormalization of TauCeti's
`TauCeti.hermiteFunction` results: $h_k=(2^kk!\sqrt\pi)^{1/2}\psi_k$ with physicists'
$H_k(x)=2^{k/2}He_k(\sqrt2x)$ from Mathlib's `Polynomial.hermite`), 2.6 (routine corollary of
TauCeti's `fourier_fourier_fourier_fourier` and `fourier_twoPiHermiteFunction`; on $\mathcal S$,
$\mathcal F^2$ is reflection by `SchwartzMap.fourierInv_apply_eq_fourier_neg`), 2.10 (within
2.9), 2.14 (within 2.12).

## 3. Tempered distributions and Poisson summation

Mathlib defines `𝓢'(E, F)` with the weak-$*$ topology, the Fourier transform on it with
inversion and continuity, the embeddings of Schwartz functions, temperate-growth functions,
measures and $L^p$ classes, multiplication by temperate functions, directional derivatives with
the two derivative rules, the Dirac mass with $\hat\delta_0=1$, the distributional support
`Distribution.dsupport`, and Poisson summation on $\mathbb R$; TauCeti adds the identification
with the Fourier integral on $L^1\cap L^p$, pullback along temperate diffeomorphisms
(`TemperedDistribution.compCLM`), Bernstein estimates for band-limited $L^p$ functions,
lattice Poisson summation for Schwartz functions and Liouville's theorem. Missing are the
translation, modulation, dilation, reflection, convolution and product rules; the transforms of
$\delta_{x_0}$, derivatives of $\delta$, $1$, exponentials and polynomials; the structure of
point-supported distributions; homogeneous distributions and the Riesz family $|x|^z$; the
principal value $1/x$ and the transforms of $\mathrm{sgn}$, Heaviside and $1/(x\pm i0)$; the
entire extension for compact support and Paley–Wiener–Schwartz; smoothness in Bernstein's
inequality; Poisson summation in $\mathbb R^n$ under decay hypotheses, the $L^1$ periodization
and the Dirac comb. The section needs translation and dilation operators, an embedding of
weighted-integrable functions, the Schwartz–distribution convolution, a homogeneity predicate
and three named distributions.

Sources: [mathematical synopsis](SYNOPSIS.md#3-tempered-distributions-and-poisson-summation); [coverage inventory](STRUCTURE.md#3-tempered-distributions-and-poisson-summation).

**Definitions needed.**

- `SFIT.TemperedDistribution.translate (y : V) : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F)`, TauCeti's
  `TemperedDistribution.compCLM F (Equiv.subRight y) _ _` (pullback along $x\mapsto x-y$);
  `reflect` along `Equiv.neg`, and `dilate (a : ℝ) (ha : 0 < a)` along $x\mapsto ax$ (the
  synopsis's $\delta^au$, which is $u(a\,\cdot)$ on functions). No junk.
- `SFIT.SchwartzMap.dilateCLM (t : ℝ) (ht : t ≠ 0) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)`,
  $\varphi\mapsto\varphi(t^{-1}\cdot)$, from `SchwartzMap.compCLMOfContinuousLinearEquiv`.
- `SFIT.weightedToTemperedDistribution {g : V → F} {N : ℝ}
  (hg : Integrable fun x => (1 + ‖x‖) ^ (-N) • g x) : 𝓢'(V, F)`, $\varphi\mapsto\int\varphi g$,
  built with `SchwartzMap.mkCLMtoNormedSpace`; it covers $|x|^z$ ($\mathrm{Re}\,z>-n$),
  $\mathrm{sgn}$, the Heaviside function and $(1-x^2)_+^{-1/2}$, none of which is a Mathlib
  embedding case. Bridge lemmas to `Function.HasTemperateGrowth.toTemperedDistribution` and
  `MeasureTheory.Lp.toTemperedDistribution`.
- `SFIT.TemperedDistribution.convSchwartz (f : 𝓢(V, ℂ)) (u : 𝓢'(V, F)) : V → F`,
  $x\mapsto u(f(x-\cdot))$, with a lemma that it is smooth of temperate growth.
- `SFIT.IsHomogeneous (u : 𝓢'(V, F)) (γ : ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ φ, u (dilateCLM t _ φ) = ((t : ℂ) ^ ((finrank ℝ V : ℂ) + γ)) • u φ`.
- `SFIT.rieszDistribution (z : ℂ) : 𝓢'(V, ℂ)`: for $-n<\mathrm{Re}\,z$ the weighted embedding
  of $\pi^{(z+n)/2}\Gamma(\frac{z+n}2)^{-1}\|x\|^z$, and $\mathcal F$ of
  `rieszDistribution (-n - z)` otherwise (then $\mathrm{Re}(-n-z)\ge0>-n$). No junk: `(Gamma w)⁻¹`
  is entire (`Complex.differentiable_one_div_Gamma`), and the two branches agree on the overlap
  by 3.6. Requires `[Nontrivial V]`.
- `SFIT.principalValueInv : 𝓢'(ℝ, ℂ)`, $\varphi\mapsto\int_0^\infty(\varphi(x)-\varphi(-x))/x\,dx$
  (absolutely convergent), by `mkCLMtoNormedSpace`.
- `SFIT.diracComb (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] : 𝓢'(V, ℂ)`,
  $\varphi\mapsto\sum_{\ell\in L}\varphi(\ell)$ (absolutely summable for Schwartz $\varphi$).

* **3.2. Operational rules and elementary transforms.** [Family: 3.2, 3.3] For
  $u\in\mathcal S'(V;F)$, $f\in\mathcal S(V)$, $y,x_0\in V$, $a>0$, vectors $m_1,\dots,m_k$:
  $\widehat{\tau_yu}=e^{-2\pi i\langle y,\xi\rangle}\hat u$;
  $(e^{2\pi i\langle x,y\rangle}u)^\wedge=\tau_y\hat u$; $\hat{\tilde u}=\tilde{\hat u}$;
  $(u(a\cdot))^\wedge=a^{-n}\hat u(\cdot/a)$; $\widehat{f*u}=\hat f\hat u$ and
  $\widehat{fu}=\hat f*\hat u$; the iterated derivative rules
  $(\partial_{m_1}\cdots\partial_{m_k}u)^\wedge=\prod_j(2\pi i\langle\xi,m_j\rangle)\hat u$ and
  its dual. Further $\widehat{\delta_{x_0}}=e^{-2\pi i\langle x_0,\xi\rangle}$, $\hat1=\delta_0$,
  $(e^{2\pi i\langle x,x_0\rangle})^\wedge=\delta_{x_0}$,
  $(\partial_{m_1}\cdots\partial_{m_k}\delta_0)^\wedge=\prod_j2\pi i\langle\xi,m_j\rangle$ and
  $(\prod_j\langle x,m_j\rangle)^\wedge=(i/2\pi)^k\partial_{m_1}\cdots\partial_{m_k}\delta_0$
  (the coordinate-free form of $x^\alpha$).
  *Lean shape.*
  ```lean
  open SFIT.TemperedDistribution in
  theorem SFIT.TemperedDistribution.fourier_translate (y : V) (u : 𝓢'(V, F)) :
      𝓕 (translate y u) = TemperedDistribution.smulLeftCLM
        (fun ξ => Complex.exp (-(2 * π * Complex.I * ⟪y, ξ⟫_ℝ))) (𝓕 u) := by sorry

  theorem SFIT.TemperedDistribution.fourier_dilate {a : ℝ} (ha : 0 < a) (u : 𝓢'(V, F)) :
      𝓕 (dilate a ha u) = ((a ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) •
        dilate a⁻¹ (inv_pos.2 ha) (𝓕 u) := by sorry

  theorem SFIT.TemperedDistribution.fourier_convSchwartz (f : 𝓢(V, ℂ)) (u : 𝓢'(V, ℂ)) :
      𝓕 (hasTemperateGrowth_convSchwartz f u).toTemperedDistribution =
        TemperedDistribution.smulLeftCLM (𝓕 (f : V → ℂ)) (𝓕 u) := by sorry

  theorem SFIT.TemperedDistribution.fourier_delta (x₀ : V) :
      𝓕 (TemperedDistribution.delta x₀) =
        (hasTemperateGrowth_exp_inner x₀).toTemperedDistribution := by sorry

  theorem SFIT.TemperedDistribution.fourier_volume :
      𝓕 ((volume : Measure V).toTemperedDistribution) = TemperedDistribution.delta 0 := by
    sorry
  ```
  with the modulation, reflection, product, derivative-of-$\delta$ and monomial rules in the same
  style (`∂^{m}` for $m:\mathrm{Fin}\,k\to V$).
  *Present.* Mathlib `TemperedDistribution.fourier_apply`, `fourier_lineDerivOp_eq`,
  `lineDerivOp_fourier_eq`, `smulLeftCLM`, `delta`, `fourier_delta_zero`; TauCeti `compCLM`,
  `compCLM_delta`, `compCLM_smulLeftCLM`, `SchwartzMap.fourier_comp_sub_const`,
  `SchwartzMap.fourier_fourierChar_smul`, `SchwartzMap.fourier_pairing`.
  *Route.* Every rule is its Schwartz-space counterpart transposed: unfold `fourier_apply` and
  `compCLM_apply_apply` and use the Schwartz rule (TauCeti's change-of-variables files). The
  convolution rule needs $\langle f*u,\varphi\rangle=\langle u,\tilde f*\varphi\rangle$, which is
  the one real lemma (exchange of $u$ with a Riemann-sum/Bochner integral, via continuity of
  $u$ and convergence in $\mathcal S$). $\hat1=\delta_0$ is `fourier_delta_zero` with inversion.
  *Size.* M — many short transpositions plus the convolution identity.

* **3.4. Distributions with point support.** If $u\in\mathcal S'(V)$ and
  $\mathrm{supp}\,u\subseteq\{x_0\}$, then $u=\sum c_{j,m}\,\partial_{b_{m_1}}\cdots
  \partial_{b_{m_j}}\delta_{x_0}$, a finite combination over a basis $b$. Hence if
  $\mathrm{supp}\,\hat u\subseteq\{\xi_0\}$ then $u$ is $e^{2\pi i\langle x,\xi_0\rangle}$ times a
  polynomial; a tempered $u$ with $\Delta u=0$ is a harmonic polynomial.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_eq_sum_iteratedLineDerivOp_delta {ι : Type*} [Fintype ι]
      (b : Basis ι ℝ V) {u : 𝓢'(V, ℂ)} {x₀ : V} (hu : Distribution.dsupport u ⊆ {x₀}) :
      ∃ (k : ℕ) (c : (j : Fin (k + 1)) → (Fin j → ι) → ℂ),
        u = ∑ j, ∑ m, c j m • ∂^{fun i => b (m i)} (TemperedDistribution.delta x₀) := by
    sorry

  theorem SFIT.exists_mvPolynomial_of_dsupport_fourier_subset {ι : Type*} [Fintype ι]
      (b : Basis ι ℝ V) {u : 𝓢'(V, ℂ)} (hu : Distribution.dsupport (𝓕 u) ⊆ {0}) :
      ∃ P : MvPolynomial ι ℂ, ∃ h : (fun x => MvPolynomial.eval (fun i => (b.repr x i : ℂ)) P)
        |>.HasTemperateGrowth, u = h.toTemperedDistribution := by sorry
  ```
  and the harmonic corollary with Mathlib's Laplacian on `𝓢'` (see
  `laplacian_eq_fourierMultiplierCLM`).
  *Present.* Mathlib `Distribution.dsupport`, `dsupport_delta`,
  `dsupport_iteratedLineDerivOp_subset`; TauCeti Liouville
  `InnerProductSpace.HarmonicOnNhd.exists_const_forall_eq_of_bounded`.
  *Route.* Continuity of $u$ gives a finite Schwartz-seminorm bound, hence a finite order $k$;
  a cutoff $\chi(\cdot/\varepsilon)$ shows $u(\varphi)=0$ whenever all derivatives of $\varphi$
  of order $\le k$ vanish at $x_0$; so $u$ factors through the $k$-jet at $x_0$, a
  finite-dimensional space whose dual is spanned by the derivatives of $\delta_{x_0}$. The
  corollaries follow with 3.2 ($\hat\Delta=-4\pi^2|\xi|^2$, whose zero set is $\{0\}$).
  *Size.* M — one real cutoff estimate and linear algebra.

* **3.5. Homogeneity and the Riesz family.** [Family: 3.5, 3.6] (a) $u$ is homogeneous of
  degree $\gamma$ iff $\hat u$ is homogeneous of degree $-n-\gamma$; $\delta_0$ is homogeneous of
  degree $-n$. (b) For each $\varphi\in\mathcal S$, $z\mapsto\langle u_z,\varphi\rangle$ is
  entire, $u_z$ is homogeneous of degree $z$, and $\widehat{u_z}=u_{-n-z}$ for every $z$; for
  $-n<\mathrm{Re}\,z$, $u_z$ is the function $\pi^{(z+n)/2}\Gamma(\frac{z+n}2)^{-1}\|x\|^z$;
  $u_{-n}=\pi^{n/2}\Gamma(n/2)^{-1}\delta_0$. In particular for $0<\mathrm{Re}\,\alpha<n$,
  $(\|x\|^{-\alpha})^\wedge=\pi^{\alpha-n/2}\Gamma(\frac{n-\alpha}2)\Gamma(\frac\alpha2)^{-1}
  \|\xi\|^{\alpha-n}$.
  *Lean shape.*
  ```lean
  theorem SFIT.isHomogeneous_fourier_iff {u : 𝓢'(V, F)} {γ : ℂ} :
      IsHomogeneous (𝓕 u) (-(finrank ℝ V : ℂ) - γ) ↔ IsHomogeneous u γ := by sorry

  theorem SFIT.differentiable_rieszDistribution_apply [Nontrivial V] (φ : 𝓢(V, ℂ)) :
      Differentiable ℂ fun z => rieszDistribution (V := V) z φ := by sorry

  theorem SFIT.rieszDistribution_apply [Nontrivial V] {z : ℂ}
      (hz : -(finrank ℝ V : ℝ) < z.re) (φ : 𝓢(V, ℂ)) :
      rieszDistribution z φ = (π : ℂ) ^ ((z + finrank ℝ V) / 2) *
        (Complex.Gamma ((z + finrank ℝ V) / 2))⁻¹ * ∫ x, (‖x‖ : ℂ) ^ z * φ x := by sorry

  theorem SFIT.fourier_rieszDistribution [Nontrivial V] (z : ℂ) :
      𝓕 (rieszDistribution (V := V) z) = rieszDistribution (-(finrank ℝ V : ℂ) - z) := by
    sorry

  theorem SFIT.rieszDistribution_neg_finrank [Nontrivial V] :
      rieszDistribution (V := V) (-(finrank ℝ V : ℂ)) =
        ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (Complex.Gamma ((finrank ℝ V : ℂ) / 2))⁻¹) •
          TemperedDistribution.delta 0 := by sorry
  ```
  *Present.* Mathlib `fourier_apply`, `fourier_gaussian_innerProductSpace`, the multiplication
  formula, `Complex.differentiable_one_div_Gamma`; nothing on homogeneity.
  *Route.* (a) Transpose TauCeti's dilation rule for Schwartz functions. (b) On the strip
  $-n<\mathrm{Re}\,z<0$ both sides are weighted-integrable functions; write $\|x\|^z$ as a
  Gamma-weighted superposition of Gaussians $e^{-\pi t\|x\|^2}$, exchange with the multiplication
  formula and the Gaussian transform (Grafakos's proof). Holomorphy in $z$ of the integral by
  dominated differentiation on each branch; agreement on the overlap makes the definition entire,
  and the identity theorem extends $\widehat{u_z}=u_{-n-z}$. The value at $z=-n$: $u_0$ is a
  constant, $\hat1=\delta_0$ (3.2).
  *Size.* M — one Gaussian-subordination computation and analytic continuation.

* **3.7. Principal value, sign and Heaviside.** For $\varphi\in\mathcal S(\mathbb R)$:
  $\lim_{\varepsilon\to0^+}\int_{|x|\ge\varepsilon}\varphi(x)/x\,dx=\langle\mathrm{p.v.}\frac1x,
  \varphi\rangle$; $\langle\mathrm{p.v.}\frac1x,\hat\varphi\rangle=-i\pi\int\mathrm{sgn}\,\xi\,
  \varphi$; $\int\mathrm{sgn}\,\xi\,\hat\varphi(\xi)d\xi=(i\pi)^{-1}\langle\mathrm{p.v.}\frac1x,
  \varphi\rangle$; $\int_0^\infty\hat\varphi=\frac12\varphi(0)+(2\pi i)^{-1}\langle\mathrm{p.v.}
  \frac1x,\varphi\rangle$; $\int\varphi(x)(x\pm i\varepsilon)^{-1}dx\to\langle\mathrm{p.v.}\frac1x,
  \varphi\rangle\mp i\pi\varphi(0)$; $\lim_\varepsilon\int\hat\varphi(x)(x+i\varepsilon)^{-1}dx=
  -2\pi i\int_0^\infty\varphi$ and $\lim_\varepsilon\int\hat\varphi(x)(x-i\varepsilon)^{-1}dx=
  2\pi i\int_{-\infty}^0\varphi$. For $f\in\mathcal S(\mathbb R)$ the principal-value Hilbert
  transform satisfies $\widehat{Hf}=-i\,\mathrm{sgn}\,\xi\,\hat f$ (as elements of $L^2$).
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_integral_principalValueInv (φ : 𝓢(ℝ, ℂ)) :
      Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / x) (𝓝[>] 0)
        (𝓝 (principalValueInv φ)) := by sorry

  theorem SFIT.fourier_principalValueInv_apply (φ : 𝓢(ℝ, ℂ)) :
      𝓕 principalValueInv φ = -(π * Complex.I) * ∫ ξ, (Real.sign ξ : ℂ) * φ ξ := by sorry

  theorem SFIT.integral_Ici_fourier (φ : 𝓢(ℝ, ℂ)) :
      ∫ ξ in Set.Ici (0 : ℝ), 𝓕 (φ : ℝ → ℂ) ξ =
        φ 0 / 2 + (2 * π * Complex.I)⁻¹ * principalValueInv φ := by sorry

  theorem SFIT.tendsto_integral_div_add_I_mul (φ : 𝓢(ℝ, ℂ)) :
      Tendsto (fun ε : ℝ => ∫ x, φ x / (x + ε * Complex.I)) (𝓝[>] 0)
        (𝓝 (principalValueInv φ - π * Complex.I * φ 0)) := by sorry
  ```
  and the Hilbert-transform identity stated in $L^2$, with a bridge to TauCeti's multiplier
  `TauCeti.rieszTransform` on $L^2(\mathbb R)$.
  *Present.* TauCeti `TauCeti.rieszTransform` and `rieszSymbol_real` (the multiplier),
  `Distribution.tendsto_integral_smul_cauchyTransform_sub` (Plemelj jump, compactly supported
  distributions). Sibling, proved closure: DLMFMathlib
  `integral_sign_mul_fourierInv_eq_integral_symmetric_div` (`Analysis/Fourier/Sign.lean`:
  $\int\mathrm{sgn}\cdot\mathcal F^{-1}f=(i/\pi)\int_0^\infty(f(t)-f(-t))/t\,dt$ for continuous
  integrable $f$ differentiable at $0$ with integrable $\mathcal F^{-1}f$, which Schwartz
  functions satisfy).
  *Route.* The sign identity is the DLMFMathlib lemma (port); the $\mathrm{p.v.}$ transform
  follows by Fourier inversion, the Heaviside one by $\mathbf 1_{[0,\infty)}=\frac12(1+
  \mathrm{sgn})$ a.e. and $\hat1=\delta_0$. Sokhotski–Plemelj: split $\varphi(x)=\varphi(0)
  \chi(x)+(\varphi(x)-\varphi(0)\chi(x))$ with an even cutoff $\chi$; the first part is an
  explicit arctangent integral, the second converges by dominated convergence. The $(x\pm i0)$
  transforms combine the two. $\widehat{Hf}$: $Hf=\pi^{-1}\,\mathrm{p.v.}\frac1x*f$ and 3.2.
  *Size.* M — several explicit limits; no new theory.

* **3.8. Distributions of compact support.** If $u\in\mathcal S'(\mathbb R^n)$ has compact
  support, then $\hat u$ is (the distribution of) the restriction to $\mathbb R^n$ of an entire
  function $U(\zeta)=\langle u,\chi e^{-2\pi ix\cdot\zeta}\rangle$ ($\chi$ a cutoff equal to $1$
  near the support), which is smooth of temperate growth on $\mathbb R^n$. In positive dimension,
  no nonzero Schwartz function $\varphi$ with compact support has $\hat\varphi$ of compact support.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_differentiable_fourier_of_isCompact_dsupport {ι : Type*} [Fintype ι]
      {u : 𝓢'(EuclideanSpace ℝ ι, ℂ)} (hu : IsCompact (Distribution.dsupport u)) :
      ∃ U : (ι → ℂ) → ℂ, Differentiable ℂ U ∧
        ∃ h : (fun ξ : EuclideanSpace ℝ ι => U fun i => (ξ i : ℂ)).HasTemperateGrowth,
          𝓕 u = h.toTemperedDistribution := by sorry

  theorem SFIT.Fourier.schwartzMap_eq_zero_of_hasCompactSupport_fourier [Nontrivial V]
      (φ : 𝓢(V, ℂ))
      (hφ : HasCompactSupport φ) (hφ' : HasCompactSupport (𝓕 (φ : V → ℂ))) : φ = 0 := by
    sorry
  ```
  *Present.* TauCeti `Distribution.cutoffTempered`, `Distribution.exists_norm_localFourier_le`
  (polynomial bound on the localized transform); Mathlib `dsupport`.
  *Route.* Fix the cutoff; $\zeta\mapsto\chi e_{-\zeta}$ is holomorphic into $\mathcal S$
  (difference quotients converge in every seminorm), and $u$ is continuous linear, so $U$ is
  entire; $\langle\hat u,\varphi\rangle=\langle u,\chi\hat\varphi\rangle=\int U\varphi$ by
  exchanging $u$ with the integral (as in 3.2). Temperate growth from the finite-order bound.
  The last claim is 2.7(b).
  *Size.* M — vector-valued holomorphy into the Fréchet space $\mathcal S$.

* **3.9. Paley–Wiener–Schwartz theorem.** Let $R>0$ and $F:\mathbb C\to\mathbb C$ entire. Then
  $F|_{\mathbb R}$ is the Fourier transform of some $u\in\mathcal S'(\mathbb R)$ with
  $\mathrm{supp}\,u\subseteq[-R,R]$ iff $|F(\zeta)|\le C(1+|\zeta|)^Ne^{2\pi R|\mathrm{Im}\,
  \zeta|}$ for some $C,N$; equivalently iff $F$ has exponential type at most $2\pi R$ and
  $|F(x)|\le C(1+|x|)^N$ on $\mathbb R$.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_dsupport_subset_Icc_fourier_eq_iff {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
      (hF : Differentiable ℂ F) :
      (∃ u : 𝓢'(ℝ, ℂ), Distribution.dsupport u ⊆ Set.Icc (-R) R ∧
          ∀ φ : 𝓢(ℝ, ℂ), 𝓕 u φ = ∫ x : ℝ, F x * φ x) ↔
        ∃ C N : ℝ, ∀ ζ, ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ N * Real.exp (2 * π * R * |ζ.im|) := by
    sorry

  theorem SFIT.norm_le_of_hasExponentialTypeLE_of_polynomial {R : ℝ} {F : ℂ → ℂ}
      (hF : Differentiable ℂ F) (hτ : HasExponentialTypeLE F (2 * π * R)) {C N : ℝ}
      (hN : ∀ x : ℝ, ‖F x‖ ≤ C * (1 + |x|) ^ N) :
      ∃ C' N' : ℝ, ∀ ζ, ‖F ζ‖ ≤ C' * (1 + ‖ζ‖) ^ N' * Real.exp (2 * π * R * |ζ.im|) := by
    sorry
  ```
  *Present.* TauCeti localized-transform bounds; sibling lean-codes
  `PaleyWiener.fourierInv_of_bound` (the smooth case: bounds with every $N$ give a smooth
  compactly supported preimage; no `sorry` in the file); Mathlib Phragmén–Lindelöf.
  *Route.* Necessity from 3.8 with the finite-order bound of $u$. Sufficiency: regularize,
  $F_\varepsilon=F\cdot\hat\psi_\varepsilon$ satisfies the lean-codes bounds with support radius
  $R+\varepsilon$; the preimages converge in $\mathcal S'$ and their supports shrink to
  $[-R,R]$. The equivalence of the two growth conditions is Phragmén–Lindelöf applied to
  $F(\zeta)e^{\pm2\pi iR\zeta}(1+\zeta^2)^{-N/2}$ in the half-planes.
  *Size.* L — two analytic arguments (regularization limit and Phragmén–Lindelöf).

* **3.10. Bernstein inequality: smoothness.** Let $f\in L^\infty(V)$ with
  $\mathrm{supp}\,\hat f\subseteq\overline B(0,R)$. Then $f$ agrees a.e. with a smooth $g$, and
  $\|\partial_{m_1}\cdots\partial_{m_k}g\|_\infty\le C_{k,n}R^k\prod\|m_j\|\,\|f\|_\infty$.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_contDiff_of_dsupport_fourier_subset {f : V → ℂ} (hf : MemLp f ⊤)
      {R : ℝ} (hR : 0 < R)
      (hs : Distribution.dsupport (𝓕 (hf.toLp f).toTemperedDistribution) ⊆
        Metric.closedBall 0 R) :
      ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ f =ᵐ[volume] g ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k g x‖ ≤ C * R ^ k * (eLpNorm f ⊤ volume).toReal := by sorry
  ```
  where `C` depends only on `k` and `V` (state it before `R` and `f` in the final version).
  *Present.* TauCeti `TauCeti.exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier`
  (the estimate for distributional derivatives), and
  `TemperedDistribution.fourierMultiplierCLM_toTemperedDistribution_apply` (Schwartz multiplier
  on $L^p$ = convolution).
  *Route.* Take $\psi\in\mathcal S$ with $\hat\psi=1$ on $\overline B(0,1)$ and
  $\psi_R=R^n\psi(R\cdot)$; then $\hat f=\hat\psi_R\hat f$, so $f=\psi_R*f$ a.e. by the TauCeti
  multiplier lemma; $\psi_R*f$ is smooth with
  $\partial^\alpha(\psi_R*f)=(\partial^\alpha\psi_R)*f$ and
  $\|\partial^\alpha\psi_R\|_1=R^{|\alpha|}\|\partial^\alpha\psi\|_1$.
  *Size.* S — one convolution argument on top of TauCeti.

* **3.11. Poisson summation and the Dirac comb.** [Family: 3.11, 3.12] Let
  $L\subset V$ be a full lattice. (a) If $f$ is continuous, $|f(x)|\le C(1+\|x\|)^{-n-\delta}$
  with $C,\delta>0$, and $\sum_{m\in L^*}|\hat f(m)|<\infty$, then for every $v$,
  $\sum_{\ell\in L}f(v+\ell)=\mathrm{covol}(L)^{-1}\sum_{m\in L^*}\hat f(m)e^{2\pi i\langle v,m
  \rangle}$, both sides absolutely convergent. (b) For $f\in L^1(V)$, the periodization converges
  absolutely a.e., is integrable on a fundamental domain $D$ with
  $\int_D|\sum_\ell f(x+\ell)|\le\|f\|_1$, and
  $\int_D\sum_\ell f(x+\ell)e^{-2\pi i\langle x,m\rangle}dx=\hat f(m)$ for $m\in L^*$. (c)
  $Ш_L=\sum_{\ell\in L}\delta_\ell$ is tempered and $\widehat{Ш_L}=\mathrm{covol}(L)^{-1}Ш_{L^*}$;
  for $L=\mathbb Z^n$, $\widehat Ш=Ш$.
  *Lean shape.*
  ```lean
  variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

  theorem SFIT.hasSum_poisson_of_decay {f : V → ℂ} (hc : Continuous f) {C δ : ℝ}
      (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ V : ℝ) - δ))
      (hsum : Summable fun m : ZLattice.dual L => 𝓕 f m) (v : V) :
      HasSum (fun ℓ : L => f (v + ℓ)) ((ZLattice.covolume L : ℂ)⁻¹ *
        ∑' m : ZLattice.dual L, 𝓕 f m * Complex.exp (2 * π * Complex.I * ⟪v, (m : V)⟫_ℝ)) :=
    by sorry

  theorem SFIT.integral_periodization_mul_exp {f : V → ℂ} (hf : Integrable f) {D : Set V}
      (hD : IsAddFundamentalDomain L D volume) (m : ZLattice.dual L) :
      ∫ x in D, (∑' ℓ : L, f (x + ℓ)) * Complex.exp (-(2 * π * Complex.I * ⟪x, (m : V)⟫_ℝ))
        = 𝓕 f m := by sorry

  theorem SFIT.fourier_diracComb :
      𝓕 (diracComb L) = (ZLattice.covolume L : ℂ)⁻¹ • diracComb (ZLattice.dual L) := by
    sorry
  ```
  plus a.e. summability and the $L^1$ bound in (b).
  *Present.* Mathlib `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable` (the case $n=1$,
  $L=\mathbb Z$), `Real.fourierCoeff_tsum_comp_add`, `hasSum_mFourier_series_of_summable`
  (`UnitAddTorus`), `IsAddFundamentalDomain.integral_eq_tsum`; TauCeti
  `SchwartzMap.tsum_eq_tsum_dual_fourier` (every full lattice, Schwartz $f$, gives (c)
  directly at $v=0$). Sibling, proved: DLMFMathlib
  `Real.hasSum_poisson_of_integrable_iteratedDeriv_two` ($n=1$, $C^2$ hypotheses).
  *Route.* (b) Tonelli over the fundamental domain. (a) Decay gives locally uniform absolute
  convergence of the periodization, a continuous $L$-periodic function whose Fourier coefficients
  are $\mathrm{covol}^{-1}\hat f(m)$ by (b); summable coefficients give pointwise equality with
  the Fourier series (transport to `UnitAddTorus` by a basis of $L$, as TauCeti does). (c) the
  comb is continuous by a weighted seminorm bound; the transform identity is TauCeti's lemma at
  $v=0$ applied to $\hat\varphi$.
  *Size.* M — one transport to the torus; the rest assembles.

**Not selected.** 3.1 (partly covered; its remaining claim, agreement with the $L^p$ transform
for $1<p<2$, is a routine corollary of 2.3 and TauCeti's
`MeasureTheory.Lp.fourier_toTemperedDistribution_apply`), 3.3 (within 3.2), 3.6 (within 3.5),
3.12 (within 3.11), 3.13 (routine corollary of Mathlib's `Complex.tsum_exp_neg_mul_int_sq` and,
for the shifted sum, `Complex.tsum_exp_neg_quadratic` with linear coefficient $-ta$ after
completing the square), 3.14 (routine assembly of Mathlib's construction of
`completedRiemannZeta`: `WeakFEPair.hasMellin`, `HurwitzZeta.evenKernel_def`,
`completedZeta_eq_tsum_of_one_lt_re`, `Complex.Gammaℝ_def`), 3.15 (routine corollary of 3.11
with the triangle of 1.13(d) and the Poisson kernel of 1.13(b); the $\coth$ sum is also
lean-DLMF's proved `DLMF.Elementary.hasSum_coth_partialFractions`, and the cotangent limit is
Mathlib's `cot_series_rep`).

## 4. The Laplace transform: convergence, analyticity and inversion

Neither library defines the Laplace transform of a function. TauCeti has the truncated transform
$\int_0^Tf(t)e^{-zt}\,dt$ as an entire function of $z$, the transform of a function bounded on
$[0,\infty)$ as a holomorphic function on $\mathrm{Re}\,z>0$ with a tail bound, and
`TauCeti.laplaceTransform μ t`, the transform of a measure on $\mathbb R_{\ge0}$ at real $t$,
with convolution, dilation and translation rules and uniqueness of a finite measure from its
values at the natural numbers. Mathlib has `ProbabilityTheory.complexMGF` (holomorphic on the
interior of the strip of absolute convergence, with all derivatives), Fourier inversion,
Plancherel, `mellin_eq_fourier`, Phragmén–Lindelöf, and the one-sided convolution
`MeasureTheory.posConvolution` with `integral_posConvolution`. TauCeti adds Plancherel on
$L^1\cap L^2$, a Dini-type truncated Fourier inversion, and, for Dirichlet series, both abscissae
and Landau's theorem. Missing is everything that concerns the transform of a function: the
half-plane of convergence, the abscissae, holomorphy on $\mathrm{Re}\,s>\sigma_c$, Landau, decay,
Lerch, the operational and convolution rules, the two-sided transform, all inversion formulas
and Parseval.

The sibling project lean-DLMF has a proved theory (sorry-free import closure) for the Bochner
transform `DLMF.AlgebraicAnalytic.laplaceTransform f s = ∫ t in Ioi 0, cexp (-s * t) * f t`
(`DLMF/AlgebraicAnalytic/Transforms/Basic.lean`), always under the pointwise growth hypothesis
`DLMF.AlgebraicAnalytic.IsOfExponentialGrowth f α` ($\|f(t)\|\le Me^{\alpha t}$ for all
$t\ge0$): in `Transforms/Laplace.lean` holomorphy and `iteratedDeriv_laplaceTransform` for
$\mathrm{Re}\,s>\alpha$, decay as $\mathrm{Re}\,s\to\infty$, the Fourier form on a vertical line,
Bromwich inversion at continuity points of a locally BV function, the shift, delay, periodic,
derivative and convolution rules, and Lerch's theorem for continuous $f$. DLMFMathlib has the
Dirichlet–Jordan theorem for Fourier integrals
(`Real.tendsto_integral_mul_sin_div_of_boundedVariationOn`,
`DLMFMathlib/Analysis/Fourier/DirichletJordan.lean`, proved) and a real-kernel absolute abscissa
`MeasureTheory.laplaceAbscissa` for continuous $f$
(`DLMFMathlib/Analysis/Integral/LaplaceDomain.lean`, proved). These cover only absolutely
convergent transforms and port as special cases.

**Design: improper integral with an explicit convergence predicate.** A Bochner definition with
junk value $0$, as in lean-DLMF, cannot express the content of this section: $\sigma_c$, the
representation 4.1, the growth formula 4.3, the conditional parts of 4.6, 4.9, 4.10, 4.13, and in
section 5 the improper-integral Abelian theorem, Hardy–Littlewood and $\mathcal L[J_0](0)=1$ all
concern conditionally convergent integrals, where the Bochner value is the junk $0$. The
transform is therefore the limit of the truncated integrals, mirroring Mathlib's
`MellinConvergent`/`mellin`/`HasMellin` triple and TauCeti's `LSeriesConverges` and
`LSeries.abscissaOfConv`. Absolute convergence keeps a separate predicate, with the bridge
`LaplaceIntegrable.laplace_eq_integral` to the Bochner integral (Mathlib's
`intervalIntegral_tendsto_integral_Ioi`), so that every absolutely convergent result, including
the lean-DLMF ports, is stated in Bochner form and transferred. Values lie in a complex Banach
space `E`, as needed by 5.9 and by the Banach-valued remark there; the kernel is the scalar
`cexp (-(s * t))`. Local integrability on $[0,\infty)$ is part of the convergence predicate:
without it the interval integrals of $f(t)=1/t$ are all the junk $0$ and would "converge" to $0$.
TauCeti's measure transform and Mathlib's `complexMGF` are not redefined; they are reached by
bridge lemmas for $f\ge0$ through the measure $f(t)\,dt$.

Sources: [mathematical synopsis](SYNOPSIS.md#4-the-laplace-transform-convergence-analyticity-and-inversion);
[coverage inventory](STRUCTURE.md#4-the-laplace-transform-convergence-analyticity-and-inversion).

**Definitions needed.** Ambient binders:
`{E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]`.

```lean
namespace SFIT
open MeasureTheory Filter Set Topology Complex

/-- `∫₀ᵀ e^{-st} f(t) dt → F` as `T → ∞`, for `f` locally integrable on `[0, ∞)`. -/
def HasLaplace (f : ℝ → E) (s : ℂ) (F : E) : Prop :=
  LocallyIntegrableOn f (Ici 0) ∧
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f t) atTop (𝓝 F)

def LaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop := ∃ F, HasLaplace f s F

/-- The Laplace transform; `0` where the improper integral diverges. -/
def laplace (f : ℝ → E) (s : ℂ) : E :=
  if h : LaplaceConvergent f s then h.choose else 0

/-- Absolute convergence (depends on `s.re` only). -/
def LaplaceIntegrable (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) • f t) (Ioi 0)

def abscissaOfConv (f : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | LaplaceConvergent f x})

def abscissaOfAbsConv (f : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | LaplaceIntegrable f x})

/-- Exponential growth bound `ω(g)` on `[0, ∞)` (item 4.3). -/
def expGrowthBound (g : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {ω : ℝ | ∃ C, ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)})

def TwoSidedLaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  LaplaceConvergent f s ∧ LaplaceConvergent (fun t ↦ f (-t)) (-s)

def twoSidedLaplace (f : ℝ → E) (s : ℂ) : E :=
  laplace f s + laplace (fun t ↦ f (-t)) (-s)
```

* `SFIT.HasLaplace`, `SFIT.LaplaceConvergent`, `SFIT.laplace` (type `(ℝ → E) → ℂ → E`). Junk
  value $0$ off the set of convergence; harmless because every theorem either assumes
  `LaplaceConvergent` or concludes `HasLaplace`, and the API lemma `laplace_of_not_convergent`
  records the convention. Defining lemmas `HasLaplace.laplace_eq`,
  `LaplaceConvergent.hasLaplace`, a.e. congruence `laplace_congr_ae`, linearity.
* `SFIT.LaplaceIntegrable` with `LaplaceIntegrable.hasLaplace` and
  `LaplaceIntegrable.laplace_eq_integral : laplace f s = ∫ t in Ioi 0, cexp (-(s * t)) • f t`.
  Bridges: to `DLMF.AlgebraicAnalytic.laplaceTransform` (equal under `LaplaceIntegrable`; they
  differ exactly on the strip of conditional convergence, where lean-DLMF has the junk $0$); to
  Mathlib `mellin` by $t=-\log x$
  (`laplace f s = mellin ((Ioc 0 1).indicator (f ∘ (-Real.log ·))) s` under integrability); for
  real `f ≥ 0`, to `ProbabilityTheory.complexMGF (fun t ↦ -t) μ_f s` and
  to `TauCeti.laplaceTransform (μ_f.map Real.toNNReal) x`, where
  `μ_f = (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (f t))`, and
  `x ∈ integrableExpSet (fun t ↦ -t) μ_f ↔ LaplaceIntegrable f x`.
* `SFIT.abscissaOfConv`, `SFIT.abscissaOfAbsConv : EReal`, modelled on
  `TauCeti.LSeries.abscissaOfConv` and Mathlib's `LSeries.abscissaOfAbsConv`. No junk: `sInf ∅ = ⊤`
  is "nowhere convergent" and `⊥` is "convergent everywhere", the intended meanings. Bridge:
  `abscissaOfAbsConv f = MeasureTheory.laplaceAbscissa f` (lean-DLMF) for continuous `f`.
* `SFIT.expGrowthBound : (ℝ → E) → EReal` (4.3); Mathlib's `expGrowthSup` is for sequences only.
  Bridge: `expGrowthBound f < α → DLMF.AlgebraicAnalytic.IsOfExponentialGrowth f α`.
* `SFIT.TwoSidedLaplaceConvergent`, `SFIT.twoSidedLaplace` (4.11): the negative half is the
  one-sided transform of $t\mapsto f(-t)$ at $-s$; junk $0$ on each divergent half.
* Convolution: reuse Mathlib `MeasureTheory.posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)`
  ($\int_0^x f_1(t)f_2(x-t)\,dt$ for $x>0$, $0$ otherwise); bridge to
  `DLMF.AlgebraicAnalytic.laplaceConvolution` on $(0,\infty)$.
* Sector filters, used in 4.6 and section 5, ported from lean-DLMF's proved
  `Asymptotics.sectorAtTop` (`DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`):
  `SFIT.sectorAtTop δ := comap (‖·‖) atTop ⊓ 𝓟 {z : ℂ | δ * ‖z‖ ≤ z.re}` and
  `SFIT.sectorNhdsZero δ := 𝓝[{z : ℂ | δ * ‖z‖ ≤ z.re} \ {0}] 0`; for $0<\delta\le1$ the sector is
  $|\arg z|\le\arccos\delta<\pi/2$.

* **4.1. Half-plane of convergence.** [Family: 4.1, 4.2] Let $f$ be locally integrable on
  $[0,\infty)$ with values in $E$. (i) If $\mathcal Lf$ converges at $s_0$, then
  $\varphi(t)=\int_0^te^{-s_0\tau}f(\tau)\,d\tau$ is continuous and bounded on $[0,\infty)$, and
  for $\mathrm{Re}\,s>\mathrm{Re}\,s_0$ the integral $\int_0^\infty e^{-(s-s_0)t}\varphi(t)\,dt$
  converges absolutely, $\mathcal Lf(s)$ converges, and
  $\mathcal Lf(s)=(s-s_0)\int_0^\infty e^{-(s-s_0)t}\varphi(t)\,dt$. (ii) Consequently
  $\mathcal Lf(s)$ converges for $\mathrm{Re}\,s>\sigma_c$ and diverges for
  $\mathrm{Re}\,s<\sigma_c$. (iii) If $\int_0^\infty\|f(t)\|e^{-\mathrm{Re}(s_0)t}\,dt<\infty$,
  the integral converges absolutely on $\mathrm{Re}\,s\ge\mathrm{Re}\,s_0$ with
  $\|\mathcal Lf(s)\|\le\int_0^\infty\|f(t)\|e^{-\mathrm{Re}(s_0)t}\,dt$; absolute convergence
  holds for $\mathrm{Re}\,s>\sigma_a$ and fails for $\mathrm{Re}\,s<\sigma_a$;
  $\sigma_c\le\sigma_a$,
  with equality for real $f\ge0$ a.e. (iv) Examples: $(1+t)^{-1}$ has $\sigma_c=0$, diverges at
  $0$ and converges at $iy$, $y\ne0$; $(1+t^2)^{-1}$ converges on all of $\mathrm{Re}\,s=0$;
  Doetsch's $f(t)=(-1)^n\exp(\frac12e^t)$ on $[\log\log n,\log\log(n+1))$, $n\ge3$ ($f=0$ on
  $[0,\log\log3)$), has $\sigma_c=-\infty$ and $\sigma_a=+\infty$.
  *Lean shape.*
  ```lean
  theorem LaplaceConvergent.hasLaplace_of_re_lt {f : ℝ → E} {s₀ s : ℂ}
      (hf : LaplaceConvergent f s₀) (hs : s₀.re < s.re) :
      LaplaceIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) (s - s₀) ∧
        HasLaplace f s ((s - s₀) •
          laplace (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) (s - s₀)) := by sorry

  theorem laplaceConvergent_of_abscissaOfConv_lt {f : ℝ → E} {s : ℂ}
      (h : abscissaOfConv f < (s.re : EReal)) : LaplaceConvergent f s := by sorry

  theorem not_laplaceConvergent_of_lt_abscissaOfConv {f : ℝ → E} {s : ℂ}
      (h : (s.re : EReal) < abscissaOfConv f) : ¬ LaplaceConvergent f s := by sorry

  theorem LaplaceIntegrable.of_re_le {f : ℝ → E} {s₀ s : ℂ} (hf : LaplaceIntegrable f s₀)
      (hs : s₀.re ≤ s.re) : LaplaceIntegrable f s ∧
        ‖laplace f s‖ ≤ ∫ t in Ioi 0, Real.exp (-(s₀.re * t)) * ‖f t‖ := by sorry

  theorem abscissaOfConv_le_abscissaOfAbsConv (f : ℝ → E) :
      abscissaOfConv f ≤ abscissaOfAbsConv f := by sorry

  theorem abscissaOfConv_ofReal_eq_abscissaOfAbsConv {f : ℝ → ℝ}
      (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
      abscissaOfConv (fun t ↦ (f t : ℂ)) =
        abscissaOfAbsConv (fun t ↦ (f t : ℂ)) := by sorry

  theorem exists_abscissaOfConv_eq_bot_and_abscissaOfAbsConv_eq_top :
      ∃ f : ℝ → ℂ, abscissaOfConv f = ⊥ ∧ abscissaOfAbsConv f = ⊤ := by sorry
  ```
  *Present.* TauCeti `TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul` (truncations,
  ℂ-valued), `TauCeti.LSeriesConverges.of_re_lt_re` and `abscissaOfConv_le_abscissaOfAbsConv`
  (Dirichlet-series analogues); Mathlib `convex_integrableExpSet`.
  *Route.* Integration by parts on $[0,T]$ against the absolutely continuous $\varphi$, done by
  Fubini on the triangle (Mathlib's `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`
  is real-valued only):
  $\int_0^Te^{-st}f=e^{-(s-s_0)T}\varphi(T)+(s-s_0)\int_0^Te^{-(s-s_0)t}\varphi$;
  $\varphi$ bounded gives absolute convergence and the boundary term tends to $0$. (ii) is order
  bookkeeping as in TauCeti's `LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges`. The
  Doetsch example is Leibniz's alternating-series test on the blocks
  $I_n=\int_{n}^{n+1}(\log x)^{-s-1}x^{-1/2}\,dx$ plus the observation $e^{t/2}\gg e^{\sigma t}$.
  *Size.* M; the representation is one real argument, the rest is API.

* **4.3. Abscissa of convergence and growth of the primitive.** Let $f$ be locally integrable on
  $[0,\infty)$, $\Phi(t)=\int_0^tf$, $\Phi_\infty=\lim\Phi$ if it exists. Then
  $\sigma_c(f)=\omega(\Phi-\Phi_\infty)$, where
  $\omega(g)=\inf\{\omega:\sup_{t\ge0}e^{-\omega t}\|g(t)\|<\infty\}\in[-\infty,\infty]$. If the
  limit does not exist, any constant may be used for $\Phi_\infty$: then $\omega(\Phi)\ge0$ and
  $\omega(\Phi-c)=\omega(\Phi)$ for every $c$, so the junk value of `limUnder` is harmless.
  *Lean shape.*
  ```lean
  theorem abscissaOfConv_eq_expGrowthBound {f : ℝ → E}
      (hf : LocallyIntegrableOn f (Ici 0)) :
      abscissaOfConv f = expGrowthBound (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) -
        limUnder atTop (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..T, f τ)) := by sorry
  ```
  *Present.* Nothing for integrals; the Dirichlet-series abscissa in TauCeti is defined, not
  characterized by growth.
  *Route.* "$\le$": if $\|\Phi-\Phi_\infty\|\le Ce^{\omega t}$ with $\omega<0$, integrate by
  parts against $\Phi-\Phi_\infty$ to get convergence for $\mathrm{Re}\,s>\omega$; for
  $\omega\ge0$ use $\Phi$ itself. "$\ge$": from 4.1 with $s_0$ real $>\sigma_c$ and the identity
  $\Phi(t)=\int_0^te^{s_0\tau}\,d\varphi(\tau)$, integrate by parts to bound $\Phi$ (or
  $\Phi-\Phi_\infty$ when $s_0<0$) by $Ce^{s_0t}$ (ABHN, Theorem 1.4.3).
  *Size.* M; two integrations by parts and case analysis on the sign of $\sigma_c$.

* **4.4. Analyticity and differentiation of the transform.** For $f$ locally integrable on
  $[0,\infty)$, $\mathcal Lf$ is holomorphic on $\mathrm{Re}\,s>\sigma_c$, and for every $n\ge0$
  and $\mathrm{Re}\,s>\sigma_c$ the Laplace integral of $(-t)^nf(t)$ converges to
  $(\mathcal Lf)^{(n)}(s)$. If $f=0$ a.e. on $(T,\infty)$, then $\mathcal Lf$ converges everywhere
  and is entire.
  *Lean shape.*
  ```lean
  theorem differentiableOn_laplace (f : ℝ → E) :
      DifferentiableOn ℂ (laplace f) {s : ℂ | abscissaOfConv f < (s.re : EReal)} := by
    sorry

  theorem LaplaceConvergent.hasLaplace_pow_smul {f : ℝ → E} {s₀ s : ℂ}
      (hf : LaplaceConvergent f s₀) (hs : s₀.re < s.re) (n : ℕ) :
      HasLaplace (fun t : ℝ ↦ (-(t : ℂ)) ^ n • f t) s (iteratedDeriv n (laplace f) s) := by
    sorry

  theorem differentiable_laplace_of_ae_eq_zero {f : ℝ → E} {T : ℝ}
      (hf : LocallyIntegrableOn f (Ici 0)) (hT : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t = 0) :
      (∀ s, LaplaceConvergent f s) ∧ Differentiable ℂ (laplace f) := by sorry
  ```
  *Present.* TauCeti `TauCeti.differentiableOn_integral_mul_cexp_neg_mul` (bounded ℂ-valued $f$,
  $\mathrm{Re}\,z>0$) and `differentiable_intervalIntegral_mul_cexp_neg_mul`; Mathlib
  `ProbabilityTheory.analyticOn_complexMGF`, `iteratedDeriv_complexMGF` (for $f\ge0$ through the
  bridge); lean-DLMF `DLMF.AlgebraicAnalytic.iteratedDeriv_laplaceTransform` (proved; under
  `IsOfExponentialGrowth`).
  *Route.* By 4.1 the truncations $F_T(s)=\int_0^Te^{-st}f$ converge to $\mathcal Lf$ locally
  uniformly on $\mathrm{Re}\,s>\mathrm{Re}\,s_0$ (the tail is
  $-e^{-(s-s_0)T}\varphi(T)+(s-s_0)\int_T^\infty e^{-(s-s_0)t}(\varphi-\varphi(T))$, bounded via
  TauCeti's tail bound). Each $F_T$ is entire with $F_T^{(n)}(s)=\int_0^T(-t)^ne^{-st}f$
  (differentiation under a compact interval integral). Mathlib's
  `TendstoLocallyUniformlyOn.differentiableOn` and `TendstoLocallyUniformlyOn.deriv`
  (`Analysis/Complex/LocallyUniformLimit.lean`) then give holomorphy and
  $F_T^{(n)}\to(\mathcal Lf)^{(n)}$, which is exactly `HasLaplace` for $(-t)^nf$. Requires
  foundations F1, F3, F4.
  *Size.* M; the locally uniform tail estimate is the only real step.

* **4.5. Singularity at the abscissa for positive functions (Landau).** Let $f\ge0$ a.e. be
  locally integrable on $[0,\infty)$ with $\sigma_c(f)=\sigma\in\mathbb R$. Then no function
  holomorphic on a disc around $\sigma$ agrees with $\mathcal Lf$ on the part of the disc where
  $\mathrm{Re}\,s>\sigma$. Hence for every $\omega<\sigma$ there is no holomorphic function on
  $\mathrm{Re}\,s>\omega$ that agrees with $\mathcal Lf$ on $\mathrm{Re}\,s>\sigma$ (the abscissa
  of holomorphy is $\sigma_c$). For general $f$ it can be smaller: $f(t)=e^t\sin e^t$ has
  $\sigma_c=0$ while $\mathcal Lf$ extends to an entire function.
  *Lean shape.*
  ```lean
  theorem not_exists_differentiableOn_ball_abscissaOfConv {f : ℝ → ℝ}
      (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) {σ : ℝ}
      (hσ : abscissaOfConv (fun t ↦ (f t : ℂ)) = σ) :
      ¬ ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (σ : ℂ) r) ∧
        ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re →
          G s = laplace (fun t ↦ (f t : ℂ)) s := by sorry
  ```
  *Present.* TauCeti `TauCeti.LSeries.landau` (Dirichlet series with nonnegative coefficients,
  same conclusion via `HasAnalyticExtensionAt`).
  *Route.* Expand $G$ at $\sigma+1$: by 4.4 the Taylor coefficients are
  $\frac1{n!}\int(-t)^ne^{-(\sigma+1)t}f$, and the radius exceeds $1$; at a real point
  $\sigma-\varepsilon$ the Taylor series is a series of nonnegative terms whose sum, by Tonelli
  (`MeasureTheory.lintegral_tsum`), is $\int e^{-(\sigma-\varepsilon)t}f$, finite,
  contradicting $\sigma_c=\sigma$. Same skeleton as TauCeti's Landau proof, with sums replaced by
  integrals. The example uses $\int_1^\infty u^{-s}\sin u\,du$ and repeated integration by parts.
  *Size.* M; depends on 4.1, 4.4.

* **4.6. Behaviour as $|s|\to\infty$.** Let $\mathcal Lf$ converge at $s_0$. (i) For every
  $z_0\in\mathbb C$ and $0<\delta\le1$, $\mathcal Lf(s)\to0$ as $|s|\to\infty$ with
  $\delta|s-z_0|\le\mathrm{Re}(s-z_0)$. (ii) If $\mathcal Lf$ converges absolutely at the real
  point $x_0$, then $\mathcal Lf(s)\to0$ as $|s|\to\infty$ in $\mathrm{Re}\,s\ge x_0$. (iii) For
  every $\varepsilon>0$, $\mathcal Lf(x+iy)=o(|y|)$ as $|y|\to\infty$ uniformly in
  $x\ge\mathrm{Re}\,s_0+\varepsilon$ (equivalent to the synopsis form with $\sigma_c+\varepsilon$).
  (iv) If $\mathcal Lf$ agrees with a polynomial on a right half-plane, the polynomial is $0$.
  *Lean shape.*
  ```lean
  theorem LaplaceConvergent.tendsto_laplace_sector {f : ℝ → E} {s₀ : ℂ}
      (hf : LaplaceConvergent f s₀) (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (laplace f) (map (· + z₀) (sectorAtTop δ)) (𝓝 0) := by sorry

  theorem LaplaceIntegrable.tendsto_laplace_halfPlane {f : ℝ → E} {x₀ : ℝ}
      (hf : LaplaceIntegrable f x₀) :
      Tendsto (laplace f) (comap (‖·‖) atTop ⊓ 𝓟 {s : ℂ | x₀ ≤ s.re}) (𝓝 0) := by sorry

  theorem LaplaceConvergent.norm_laplace_le_mul_abs_im {f : ℝ → E} {s₀ : ℂ}
      (hf : LaplaceConvergent f s₀) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
      ∃ Y, ∀ s : ℂ, s₀.re + ε ≤ s.re → Y ≤ |s.im| → ‖laplace f s‖ ≤ η * |s.im| := by sorry

  theorem LaplaceConvergent.eq_zero_of_laplace_eq_eval {f : ℝ → ℂ} {s₀ : ℂ}
      (hf : LaplaceConvergent f s₀) {p : Polynomial ℂ} {x₁ : ℝ}
      (hp : ∀ s : ℂ, x₁ < s.re → laplace f s = p.eval s) : p = 0 := by sorry
  ```
  *Present.* TauCeti tail bound `TauCeti.norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le`
  ($\le M/\mathrm{Re}\,z$ for bounded $f$); Mathlib Riemann–Lebesgue
  `tendsto_integral_exp_inner_smul_cocompact`; lean-DLMF `tendsto_laplaceTransform_re_atTop`.
  *Route.* (i) By 4.1, $\mathcal Lf(s)=z\int_0^\infty e^{-zt}\varphi(t)\,dt$, $z=s-s_0$, with
  $\varphi$ bounded, continuous and $\varphi(0)=0$; the Abelian kernel lemma (foundation F6:
  $z\int e^{-zt}\varphi\to\varphi(0+)$ in a sector) gives the limit, and a sector at $z_0$ lies
  eventually in a wider sector at $s_0$. (ii) Riemann–Lebesgue is uniform on the compact family
  $\{e^{-ut}g:u\in[0,\infty]\}\subset L^1$, $g=e^{-x_0t}f$; prove it by an $\varepsilon/3$
  argument from Mathlib's lemma. (iii) Split $\varphi=\varphi(\infty)+(\varphi-\varphi(\infty))$
  and cut at $T$. (iv) Follows from (i) along the real axis.
  *Size.* M.

* **4.7. Uniqueness (Lerch).** Let $f,g$ be locally integrable on $[0,\infty)$, let $\mathcal Lf$
  and $\mathcal Lg$ converge at the real point $a$, let $b>0$, and suppose
  $\mathcal Lf(a+nb)=\mathcal Lg(a+nb)$ for $n=1,2,\dots$. Then $f=g$ a.e. on $(0,\infty)$. (This
  weakens "a greater than both abscissae" to convergence at $a$; the real-$s$ form for all
  $s>\lambda_0$ is a corollary.) If moreover both are left-continuous, or both right-continuous,
  at $t>0$, then $f(t)=g(t)$. A transform $F\not\equiv0$ is not periodic: if $p\ne0$ and
  $F(s+p)=F(s)$ whenever $s$ and $s+p$ lie in $\mathrm{Re}\,s>\sigma_c$, then $F\equiv0$ there.
  *Lean shape.*
  ```lean
  theorem ae_eq_of_laplace_eq_arithmetic {f g : ℝ → E} {a b : ℝ} (hb : 0 < b)
      (hf : LaplaceConvergent f a) (hg : LaplaceConvergent g a)
      (h : ∀ n : ℕ, laplace f (a + (n + 1) * b) = laplace g (a + (n + 1) * b)) :
      f =ᵐ[volume.restrict (Ioi 0)] g := by sorry

  theorem laplace_eq_zero_of_periodic {f : ℝ → E} {p : ℂ} (hp : p ≠ 0)
      (hper : ∀ s : ℂ, abscissaOfConv f < (s.re : EReal) →
        abscissaOfConv f < ((s + p).re : EReal) → laplace f (s + p) = laplace f s) :
      ∀ s : ℂ, abscissaOfConv f < (s.re : EReal) → laplace f s = 0 := by sorry
  ```
  *Present.* TauCeti `TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq` (finite
  positive measures on $\mathbb R_{\ge0}$ equal if transforms agree at all $n\ge0$); Mathlib
  `MeasureTheory.Measure.ext_of_complexMGF_eq`; lean-DLMF `eqOn_of_laplaceTransform_eq`
  (continuous $f$, exponential growth, all real $s>\alpha$; proved).
  *Route.* Apply 4.1 at $s_0=a$: $\int_0^\infty e^{-nbt}\psi(t)\,dt=0$ for $n\ge1$, where
  $\psi=\varphi_f-\varphi_g$ is bounded and continuous. Substitute $u=bt$, absorb one factor
  $e^{-u}$ into a finite measure, split $\psi$ into real and imaginary, positive and negative
  parts (after a continuous linear functional for $E$-valued $\psi$, or by Hahn–Banach separation
  `SeparatingDual`), and apply the TauCeti theorem to get $\psi=0$, hence $f=g$ a.e. by Lebesgue
  differentiation (`IsUnifLocDoublingMeasure.ae_tendsto_average`, or
  `ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite` via intervals). Periodicity: a period
  with nonzero real part contradicts 4.6(i) directly; for $p=i\tau$, $\tau>0$, write
  $F(s)=G(e^{-2\pi s/\tau})$ with $G$ holomorphic on a punctured disc; 4.6(i) on the segments
  $\{x+iy:0\le y\le\tau\}$ gives $G\to0$ at $0$, so $F(s)=\sum_{n\ge1}c_ne^{-2\pi ns/\tau}$ is the
  transform of the discrete measure $\sum c_n\delta_{2\pi n/\tau}$, and the measure form of
  Lerch forces $f=0$.
  *Size.* M.

* **4.8. Linear substitutions.** Let $\mathcal Lf(s)=F$ converge. For $a>0$, $b\ge0$,
  $d\in\mathbb C$: $\mathcal L[f(at)](s)=a^{-1}F(s/a)$; $\mathcal L[e^{-dt}f(t)](s)=F(s+d)$;
  $\mathcal L[f(t-b)\mathbf 1_{[b,\infty)}(t)](s)=e^{-bs}F(s)$;
  $\mathcal L[f(t+b)](s)=e^{bs}(F(s)-\int_0^bf(t)e^{-st}\,dt)$; each in the sense that the left
  integral converges exactly when the right one does (the regions in the synopsis follow).
  *Lean shape.*
  ```lean
  theorem hasLaplace_comp_mul_left_iff {f : ℝ → E} {s : ℂ} {F : E} {a : ℝ} (ha : 0 < a) :
      HasLaplace (fun t ↦ f (a * t)) s ((a⁻¹ : ℂ) • F) ↔ HasLaplace f (s / a) F := by sorry

  theorem hasLaplace_cexp_smul_iff {f : ℝ → E} {s d : ℂ} {F : E} :
      HasLaplace (fun t : ℝ ↦ cexp (-(d * t)) • f t) s F ↔ HasLaplace f (s + d) F := by sorry

  theorem hasLaplace_indicator_comp_sub_iff {f : ℝ → E} {s : ℂ} {F : E} {b : ℝ} (hb : 0 ≤ b) :
      HasLaplace ((Ici b).indicator fun t ↦ f (t - b)) s (cexp (-(b * s)) • F) ↔
        HasLaplace f s F := by sorry

  theorem hasLaplace_comp_add_right_iff {f : ℝ → E} {s : ℂ} {F : E} {b : ℝ} (hb : 0 ≤ b)
      (hf : IntervalIntegrable f volume 0 b) :
      HasLaplace (fun t ↦ f (t + b)) s
          (cexp (b * s) • (F - ∫ t in (0 : ℝ)..b, cexp (-(s * t)) • f t)) ↔
        HasLaplace f s F := by sorry
  ```
  *Present.* TauCeti `laplaceTransform_map_const_mul`, `laplaceTransform_map_add_const` (measures,
  real $t$); Mathlib `integral_comp_mul_left_Ioi`, `intervalIntegral.integral_comp_mul_left`;
  lean-DLMF `laplaceTransform_sub`, `laplaceTransform_heaviside_shift` (Bochner form, proved).
  *Route.* Change of variables in the finite interval integrals, then pass to the limit along
  $T\mapsto aT$ or $T\mapsto T\pm b$ (`Tendsto.comp` with `tendsto_atTop_add_const_right` and
  `Tendsto.const_mul_atTop`).
  *Size.* S.

* **4.9. Integration and differentiation of the original.** (a) If $\mathcal Lf$ converges at a
  real $x_0>0$ and $\Phi(t)=\int_0^tf$, then $\mathcal L\Phi(x_0)$ converges to
  $\mathcal Lf(x_0)/x_0$, $\Phi(t)=o(e^{x_0t})$, and for $\mathrm{Re}\,s>x_0$, $\mathcal L\Phi$
  converges absolutely with $\mathcal L\Phi(s)=\mathcal Lf(s)/s$. The restriction $x_0>0$
  cannot be dropped ($f=\mathbf 1_{[0,1]}$, $x_0=0$). (b) Let $n\ge1$; let
  $f=f_0,f_1,\dots,f_n$ with $f_k$ absolutely continuous on every $[\delta,T]$, $0<\delta<T$,
  $f_k'=f_{k+1}$ a.e. for $k<n$, and $\mathcal Lf_n$ convergent at a real $x_0>0$ ($f_n$ locally
  integrable on $[0,\infty)$ is part of this). Then the limits $c_k=f_k(0+)$ exist for $k<n$,
  $\mathcal Lf$ converges at $x_0$, and
  $\mathcal Lf_n(s)=s^n\mathcal Lf(s)-\sum_{k=0}^{n-1}s^{n-1-k}c_k$ at $s=x_0$ and for
  $\mathrm{Re}\,s>x_0$.
  *Lean shape.*
  ```lean
  theorem LaplaceConvergent.primitive {f : ℝ → E} {x₀ : ℝ} (hx₀ : 0 < x₀)
      (hf : LaplaceConvergent f x₀) :
      HasLaplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) x₀ ((x₀⁻¹ : ℂ) • laplace f x₀) ∧
        (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) =o[atTop] (fun t ↦ Real.exp (x₀ * t)) ∧
        ∀ s : ℂ, x₀ < s.re → LaplaceIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) s ∧
          laplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) s = s⁻¹ • laplace f s := by sorry

  theorem laplace_eq_pow_smul_sub_sum_of_hasDerivAt {n : ℕ} {g : ℕ → ℝ → E} {x₀ : ℝ} (hx₀ : 0 < x₀)
      (hac : ∀ k < n, ∀ δ T : ℝ, 0 < δ → AbsolutelyContinuousOnInterval (g k) δ T)
      (hd : ∀ k < n, ∀ᵐ t ∂(volume.restrict (Ioi 0)), HasDerivAt (g k) (g (k + 1) t) t)
      (hn : LaplaceConvergent (g n) x₀) :
      ∃ c : ℕ → E, (∀ k < n, Tendsto (g k) (𝓝[>] 0) (𝓝 (c k))) ∧
        LaplaceConvergent (g 0) x₀ ∧ ∀ s : ℂ, (s = x₀ ∨ x₀ < s.re) →
          laplace (g n) s = s ^ n • laplace (g 0) s -
            ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by sorry
  ```
  *Present.* Mathlib `integral_Ioi_mul_deriv_eq_deriv_mul`, `AbsolutelyContinuousOnInterval`
  (`MeasureTheory/Function/AbsolutelyContinuous.lean`); lean-DLMF `laplaceTransform_deriv`,
  `laplaceTransform_iteratedDeriv` (continuous $g_k$, exponential growth; proved).
  *Route.* (a) 4.1 at $s_0=x_0$: $\Phi$ is a Stieltjes integral of $e^{x_0t}$ against the bounded
  $\varphi$, giving $\Phi=o(e^{x_0t})$; then integration by parts on $[0,T]$. (b) Induction on
  $n$ using (a) for $f_n$ to get $f_{n-1}-c_{n-1}=\int_0^tf_n$ (fundamental theorem for
  absolutely continuous functions on $[\delta,T]$, $\delta\to0$), then linearity and
  $\mathcal L[1](s)=1/s$.
  *Size.* M.

* **4.10. Convolution theorem.** For $f_1,f_2$ locally integrable on $[0,\infty)$, let
  $h=f_1*f_2$ be Mathlib's `posConvolution`. (i) [Corrected, see corrections file] $h$ is
  locally integrable; it is continuous on $(0,\infty)$ if $f_1,f_2$ are bounded on every
  $[\delta,T]$, $0<\delta<T$. (ii) If $\mathcal Lf_1,\mathcal Lf_2$ converge absolutely at $s_0$,
  then $\mathcal Lh$ converges absolutely at $s_0$ and $\mathcal Lh=\mathcal Lf_1\mathcal Lf_2$
  on $\mathrm{Re}\,s\ge\mathrm{Re}\,s_0$. (iii) If $\mathcal Lf_1$ converges absolutely and
  $\mathcal Lf_2$ converges at $s_0$, then $\mathcal Lh$ converges and the product formula holds
  at $s_0$ and on $\mathrm{Re}\,s>\mathrm{Re}\,s_0$. (iv) Convergence of both at $s_0$ is not
  enough: $J_0*J_0=\sin$, $\mathcal L[J_0]$ converges at $0$, $\mathcal L[\sin]$ does not.
  *Lean shape.*
  ```lean
  theorem LaplaceIntegrable.posConvolution {f₁ f₂ : ℝ → ℂ} {s₀ : ℂ}
      (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceIntegrable f₂ s₀) :
      LaplaceIntegrable (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) s₀ ∧
        ∀ s : ℂ, s₀.re ≤ s.re → laplace (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) s
          = laplace f₁ s * laplace f₂ s := by sorry

  theorem LaplaceIntegrable.hasLaplace_posConvolution {f₁ f₂ : ℝ → ℂ} {s₀ s : ℂ}
      (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceConvergent f₂ s₀)
      (hs : s = s₀ ∨ s₀.re < s.re) :
      HasLaplace (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) s
        (laplace f₁ s * laplace f₂ s) := by sorry
  ```
  A bilinear version with `L : E →L[ℂ] E' →L[ℂ] F` (restricted to ℝ for `posConvolution`) is the
  natural generalization.
  *Present.* Mathlib `MeasureTheory.integral_posConvolution`, `integrable_posConvolution`,
  `posConvolution_eq_convolution_indicator`; TauCeti `TauCeti.laplaceTransform_conv` (measures,
  real $t$); lean-DLMF `laplaceTransform_laplaceConvolution` (exponential growth; proved).
  *Route.* (ii) is `integral_posConvolution` applied to $e^{-s_0t}f_i$ (the kernel factors as
  $e^{-s_0\tau}e^{-s_0(t-\tau)}$). (iii) is the integral Mertens theorem: write
  $\int_0^Te^{-st}h=\int_0^Te^{-s\tau}f_1(\tau)\,\Psi(T-\tau)\,d\tau$ with
  $\Psi(u)=\int_0^ue^{-sv}f_2$ bounded and convergent, then dominated convergence. (iv) needs
  family 5.13.
  *Size.* M.

* **4.11. Two-sided Laplace transform and the Fourier transform.** [Family: 4.11, 4.16] For $f$
  locally integrable on $\mathbb R$: (i) if $\mathcal L_{\mathrm{II}}f$ converges at $s_1,s_2$
  then it converges for $\mathrm{Re}\,s_1<\mathrm{Re}\,s<\mathrm{Re}\,s_2$; for $f\equiv1$ it
  converges nowhere; for $e^{-|t|}$ exactly on $-1<\mathrm{Re}\,s<1$; absolute convergence at
  $s_0$ is absolute convergence on the line. (ii) If $\int e^{-xt}\|f(t)\|\,dt<\infty$, then
  $\mathcal L_{\mathrm{II}}f(x+2\pi i\xi)=\mathcal F[e^{-xt}f](\xi)$ (Mathlib normalization), and
  $\mathcal Lf=\mathcal L_{\mathrm{II}}(f\mathbf 1_{[0,\infty)})$. (iii) (4.16) If moreover
  $\int e^{-2xt}\|f\|^2<\infty$ ($f$ complex- or Hilbert-valued), then
  $\int e^{-2xt}\|f\|^2\,dt=\int\|\mathcal L_{\mathrm{II}}f(x+2\pi i\xi)\|^2\,d\xi$; and if
  $\int_0^\infty e^{-2x_2t}\|f\|^2<\infty$, then for $x>x_2$ the one-sided transform converges
  absolutely on $\mathrm{Re}\,s=x$ and the one-sided Parseval identity holds.
  *Lean shape.*
  ```lean
  theorem TwoSidedLaplaceConvergent.of_re_mem_Ioo {f : ℝ → E} {s₁ s₂ s : ℂ}
      (h₁ : TwoSidedLaplaceConvergent f s₁) (h₂ : TwoSidedLaplaceConvergent f s₂)
      (hs : s.re ∈ Ioo s₁.re s₂.re) : TwoSidedLaplaceConvergent f s := by sorry

  theorem twoSidedLaplace_eq_fourier {f : ℝ → E} {x : ℝ}
      (hf : Integrable (fun t ↦ Real.exp (-(x * t)) • f t)) (ξ : ℝ) :
      twoSidedLaplace f (x + 2 * π * ξ * I) = 𝓕 (fun t ↦ Real.exp (-(x * t)) • f t) ξ := by
    sorry

  theorem laplace_eq_twoSidedLaplace_indicator (f : ℝ → E) (s : ℂ) :
      laplace f s = twoSidedLaplace ((Ici 0).indicator f) s := by sorry

  theorem integral_norm_sq_twoSidedLaplace {f : ℝ → ℂ} {x : ℝ}
      (h₁ : Integrable (fun t ↦ Real.exp (-(x * t)) • f t))
      (h₂ : Integrable (fun t ↦ Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2)) :
      ∫ t, Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2 =
        ∫ ξ : ℝ, ‖twoSidedLaplace f (x + 2 * π * ξ * I)‖ ^ 2 := by sorry
  ```
  *Present.* Mathlib `mellin_eq_fourier` (whose proof contains the two-sided integral),
  `Real.fourier_eq'`, `MeasureTheory.Lp.norm_fourier_eq`; TauCeti
  `MeasureTheory.Integrable.eLpNorm_fourier_two_eq` (Plancherel on $L^1\cap L^2$),
  `TauCeti.fourier_exp_neg_mul_abs`; lean-DLMF `laplaceTransform_eq_fourierTransform` (DLMF
  normalization $(2\pi)^{-1/2}\int e^{ixt}$, so a rescaling by $\sqrt{2\pi}$ and $\xi\mapsto-y$).
  *Route.* (i) apply 4.1 to each half. (ii) both halves are Bochner integrals
  (`LaplaceIntegrable.laplace_eq_integral`), sum via `integral_Iic_add_Ioi`-type splitting.
  The indicator identity needs no hypothesis: both sides use the same junk. (iii) TauCeti's
  Plancherel on $e^{-xt}f\in L^1\cap L^2$ plus (ii); the one-sided case uses Cauchy–Schwarz
  for absolute convergence.
  *Size.* S; restatement plus Plancherel.

* **4.12. Complex (Bromwich) inversion.** [Family: 4.12, 4.13] (i) Let
  $\int_{\mathbb R}e^{-xu}\|f(u)\|\,du<\infty$ and let $f$ have bounded variation on a
  neighbourhood of $t$, with one-sided limits $f(t\pm)$. Then
  $\lim_{T\to\infty}\int_{-T}^{T}e^{(x+2\pi i\xi)t}\mathcal L_{\mathrm{II}}f(x+2\pi i\xi)\,d\xi
  =\frac12(f(t+)+f(t-))$. (ii) One-sided: if $\mathcal Lf$ converges absolutely at the real
  $x_0$ and $x\ge x_0$, the same limit is $\frac12(f(t+)+f(t-))$ at $t>0$ with $f$ BV near $t$,
  $\frac12f(0+)$ at $t=0$ with $f$ BV on some $(0,\delta)$, and $0$ for $t<0$. (iii) Residues: if
  $f$ is continuous and locally BV on $(0,\infty)$ with $\mathcal Lf$ absolutely convergent at
  $x_0$, $F$ is holomorphic off a finite set $Z$ and equals $\mathcal Lf$ on
  $\mathrm{Re}\,s>x_0$, and $\|F(s)\|\le M|s|^{-p}$ for $|s|\ge R$, $p>0$, then
  $f(t)=\sum_{w\in Z}\frac1{2\pi i}\oint_{|u-w|=r}e^{tu}F(u)\,du$ for $t>0$ and small $r$ (poles
  or essential singularities; this weakens "meromorphic"). (iv) (4.13) If $\mathcal Lf$ converges
  at a real $x_0\ge0$ and $x>x_0$, then
  $\lim_T\frac1{2\pi}\int_{-T}^{T}e^{(x+iy)t}\frac{\mathcal Lf(x+iy)}{x+iy}\,dy=\int_0^tf$ for
  $t\ge0$ and $0$ for $t<0$.
  *Lean shape.*
  ```lean
  theorem tendsto_bromwich_twoSidedLaplace {f : ℝ → E} {x t : ℝ} {a b : E}
      (hf : Integrable (fun u ↦ Real.exp (-(x * u)) • f u))
      (hbv : ∃ ε > 0, BoundedVariationOn f (Icc (t - ε) (t + ε)))
      (ha : Tendsto f (𝓝[>] t) (𝓝 a)) (hb : Tendsto f (𝓝[<] t) (𝓝 b)) :
      Tendsto (fun T : ℝ ↦ ∫ ξ in -T..T, cexp ((x + 2 * π * ξ * I) * t) •
        twoSidedLaplace f (x + 2 * π * ξ * I)) atTop (𝓝 ((2 : ℂ)⁻¹ • (a + b))) := by sorry

  theorem eq_sum_circleIntegral_of_laplace {f : ℝ → ℂ} {F : ℂ → ℂ} {Z : Finset ℂ}
      {x₀ p M R r t : ℝ} (hfc : ContinuousOn f (Ioi 0))
      (hbv : LocallyBoundedVariationOn f (Ioi 0)) (hf : LaplaceIntegrable f x₀)
      (hF : DifferentiableOn ℂ F (↑Z)ᶜ) (hFL : ∀ s : ℂ, x₀ < s.re → F s = laplace f s)
      (hp : 0 < p) (hM : ∀ s : ℂ, R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-p)) (hr : 0 < r)
      (hZ : (Z : Set ℂ).PairwiseDisjoint fun w ↦ Metric.closedBall w r) (ht : 0 < t) :
      f t = ∑ w ∈ Z, (2 * π * I)⁻¹ * ∮ u in C(w, r), cexp (t * u) * F u := by sorry

  theorem LaplaceConvergent.tendsto_bromwich_div {f : ℝ → E} {x₀ x t : ℝ} (hx₀ : 0 ≤ x₀)
      (hf : LaplaceConvergent f x₀) (hx : x₀ < x) :
      Tendsto (fun T : ℝ ↦ (2 * π : ℂ)⁻¹ • ∫ y in -T..T, cexp ((x + y * I) * t) •
        ((x + y * I)⁻¹ • laplace f (x + y * I))) atTop
        (𝓝 (if 0 ≤ t then ∫ τ in (0 : ℝ)..t, f τ else 0)) := by sorry
  ```
  *Present.* Mathlib `Continuous.fourierInv_fourier_eq` (continuity points, $\mathcal Ff$
  integrable); TauCeti `MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier`
  (Dini points); lean-DLMF `tendsto_laplaceTransform_inversion` (continuity points, continuous
  locally BV $f$, exponential growth), `integral_laplaceTransform_bromwich_eq_dirichlet`,
  DLMFMathlib `Real.tendsto_integral_mul_sin_div_of_boundedVariationOn` (Dirichlet–Jordan) and
  the contour lemmas of `DLMFMathlib/Analysis/Complex/LaplaceInversion.lean`; all proved.
  *Route.* (i) By 4.11 the truncated integral is a Dirichlet-kernel integral of $e^{-xu}f(u)$;
  apply the lean-DLMF Dirichlet–Jordan theorem (port) with the BV weight
  `Real.boundedVariationOn_exp_neg_mul`. (ii) apply (i) to $f\mathbf 1_{[0,\infty)}$; independence
  of $x$ follows. (iii) close the Bromwich segment by a large left semicircle; Jordan-type decay
  from $|F|\le M|s|^{-p}$ and $t>0$; Cauchy's theorem for the region minus small discs (Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` and
  `Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`). (iv) apply (ii) to
  $\Phi$, using 4.9(a) ($x_0>0$) or boundedness of $\Phi$
  ($x_0=0$), and $\mathcal L\Phi=\mathcal Lf/s$.
  *Size.* M; (iii) is the largest part.

* **4.14. Support in a bounded interval.** Let $\mathcal Lf$ converge somewhere and $h\ge0$.
  Then $f=0$ a.e. on $(h,\infty)$ if and only if there is an entire $G$ equal to $\mathcal Lf$ on
  $\mathrm{Re}\,s>\sigma_c$ and a constant $C$ with $\|G(x+iy)\|\le C$ and
  $\|G(-x+iy)\|\le Ce^{hx}$ for $x\ge0$, $y\in\mathbb R$.
  *Lean shape.*
  ```lean
  theorem ae_eq_zero_Ioi_iff_exists_entire {f : ℝ → E} {s₀ : ℂ} {h : ℝ} (hh : 0 ≤ h)
      (hf : LaplaceConvergent f s₀) :
      (∀ᵐ t ∂(volume.restrict (Ioi h)), f t = 0) ↔
        ∃ G : ℂ → E, Differentiable ℂ G ∧
          (∀ s : ℂ, abscissaOfConv f < (s.re : EReal) → G s = laplace f s) ∧
          ∃ C, ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ,
            ‖G (x + y * I)‖ ≤ C ∧ ‖G (-x + y * I)‖ ≤ C * Real.exp (h * x) := by sorry
  ```
  *Present.* Mathlib `PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real`,
  `PhragmenLindelof.quadrant_I`, Liouville (`Differentiable.apply_eq_apply_of_bounded`);
  lean-codes `PaleyWiener.fourierInv_eq_zero_of_bound` (smooth multivariable Paley–Wiener, a
  different hypothesis class).
  *Route.* Forward: 4.4 (compact support) and direct bounds. Converse: by 4.8,
  $H(s)=e^{hs}(G(s)-\int_0^he^{-st}f)$ is entire and is the transform of $f(\cdot+h)$; it is
  bounded on $\mathrm{Re}\,s\le0$, of exponential type on $\mathrm{Re}\,s\ge0$, bounded on
  $i\mathbb R$, and tends to $0$ on $\mathbb R_+$ by 4.6; Phragmén–Lindelöf gives boundedness,
  Liouville and the limit give $H=0$, and Lerch (4.7) gives $f(\cdot+h)=0$ a.e.
  *Size.* M.

* **4.15. Real inversion (Post–Widder).** If $\mathcal Lf$ converges somewhere, then at every
  Lebesgue point $t>0$ of $f$ (in particular at every continuity point, and at a.e. $t>0$),
  $f(t)=\lim_{k\to\infty}\frac{(-1)^k}{k!}(\frac kt)^{k+1}F^{(k)}(\frac kt)$, $F=\mathcal Lf$
  restricted to real arguments; $f$ is $E$-valued.
  *Lean shape.*
  ```lean
  theorem LaplaceConvergent.tendsto_postWidder {f : ℝ → E} {s₀ : ℂ}
      (hf : LaplaceConvergent f s₀) {t : ℝ} (ht : 0 < t)
      (hleb : Tendsto (fun h : ℝ ↦ ⨍ u in Icc (t - h) (t + h), ‖f u - f t‖) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun k : ℕ ↦ ((-1) ^ k / k ! * (k / t) ^ (k + 1) : ℝ) •
        iteratedDeriv k (fun x : ℝ ↦ laplace f x) (k / t)) atTop (𝓝 (f t)) := by sorry

  theorem LaplaceConvergent.ae_tendsto_postWidder {f : ℝ → E} {s₀ : ℂ}
      (hf : LaplaceConvergent f s₀) :
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun k : ℕ ↦
        ((-1) ^ k / k ! * (k / t) ^ (k + 1) : ℝ) •
          iteratedDeriv k (fun x : ℝ ↦ laplace f x) (k / t)) atTop (𝓝 (f t)) := by sorry
  ```
  *Present.* TauCeti `TauCeti.chafaiRescaled` (the Post–Widder approximants in measure form, with
  mass bounds and tightness, no pointwise limit); Mathlib Lebesgue differentiation
  `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`; TauCeti semigroup resolvent
  derivative formulas.
  *Route.* By 4.4, $F^{(k)}(x)=\int(-u)^ke^{-xu}f$, so the expression is $\int K_k(t,u)f(u)\,du$
  with the Gamma-density kernel $K_k(t,u)=\frac{k^{k+1}}{k!}\frac{u^k}{t^{k+1}}e^{-ku/t}$,
  an approximate identity at $u=t$ of width $t/\sqrt k$. For absolutely convergent transforms
  this is a standard Lebesgue-point estimate; the conditional case integrates by parts against
  $\varphi$ of 4.1 (ABHN, Theorem 1.7.7). The a.e. version follows from Lebesgue differentiation.
  *Size.* M.

**Not selected.** None: 4.2 is in family 4.1, 4.13 in family 4.12, 4.16 in family 4.11.

## 5. The Laplace transform: Abelian and Tauberian theorems and transform pairs

TauCeti proves Bernstein's theorem on $(0,\infty)$ with uniqueness, the complex-rate Gamma
integral $\int_0^\infty t^{\nu}e^{-zt}\,dt=\Gamma(\nu+1)z^{-\nu-1}$, the $\sin$ pair at real $s$,
the moment-generating function of the Lévy law (the heat-kernel pair at real $s$), the final
value theorem for absolutely integrable $f$ (`TauCeti.tendsto_setIntegral_exp_smul`), Newman's
analytic Tauberian theorem, a logarithmic Karamata theorem for sequences,
`Asymptotics.HasAsymptoticExpansion`, and `TauCeti.Real.erfc`. Mathlib has the exponential pair,
$\Gamma'$ as an integral, `Complex.digamma` with $\psi(1)=-\gamma$, `Complex.besselJ`,
Wiener–Ikehara and Abel's limit theorem. Missing: all Abelian theorems for Laplace integrals,
Watson's lemma, Hardy–Littlewood and Karamata for integrals, Doetsch's singularity expansion,
Widder's characterization, and the trigonometric, logarithmic, Bessel, heat-kernel, $\mathrm{erfc}$
and Laguerre pairs at complex $s$.

lean-DLMF (porting sources; proved unless noted): Watson's lemma in a closed sector for
$e^{-ct}F$ integrable, `hasAsymptoticExpansion_integral_cexp_smul_sector`
(`DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`) and the general-exponent form
`hasAsymptoticExpansion_integral_cexp_smul_cpow_seq` with `watson_lemma_sector`
(`DLMF/AsymptoticApproximations/Integrals/Watson.lean`); Watson's lemma for Hankel loops
(`DLMFMathlib/Analysis/Asymptotics/WatsonHankel.lean`, Olver Ch. 4 Thm 5.1); the elementary table
`DLMF/AlgebraicAnalytic/Transforms/LaplaceTable.lean` (`laplaceTransform_sin`, `_cos`, `_sinh`,
`_cosh` with exactly the synopsis regions, `laplaceTransform_pow_div_factorial`,
`laplaceTransform_inv_sqrt`); `DLMF.Bessel.besselJ_laplace_integral`
(`DLMF/Bessel/LaplaceTransform.lean`: $\int_0^\infty t^{\mu-1}e^{-st}J_\nu(wt)\,dt$ for
$\mathrm{Re}\,s>0$ as a regularized ${}_2F_1$ at $-w^2/s^2$);
`DLMF.Bessel.integral_regularized0F1_gamma_scaled` (`DLMF/Bessel/Sonine.lean`, real rate; the
kernel of 5.14); `DLMF.AlgebraicAnalytic.tendsto_cesaro_of_abel_mean` (Hardy–Littlewood for
power series, `DLMF/AlgebraicAnalytic/Summability/Series.lean`). The closed-form Bessel pairs
`DLMF.Bessel.integrableOn_and_integral_exp_mul_besselJ_mul` and `integral_exp_mul_besselJ_div`
(real $s$) and the $\mathrm{erfc}$ transform `DLMF.Confluent.erfc_sqrt_reciprocal_laplace`
(DLMF 7.14.4, $\mathrm{Re}\,a>0$) have sorry-free proofs, but their import closures contain
`sorry` (in `DLMF.Hypergeometric.Asymptotics`, `DLMF.OrthogonalPolynomials.Topics`). lean-DLMF uses
Mathlib's `Complex.besselJ`, so its Bessel statements transfer without bridging.

Section 5 uses the definitions of section 4, its sector filters `SFIT.sectorAtTop` and
`SFIT.sectorNhdsZero`, and TauCeti's `Asymptotics.HasAsymptoticExpansion` for expansions.

Sources: [mathematical synopsis](SYNOPSIS.md#5-the-laplace-transform-abelian-and-tauberian-theorems-and-transform-pairs);
[coverage inventory](STRUCTURE.md#5-the-laplace-transform-abelian-and-tauberian-theorems-and-transform-pairs).

**Definitions needed.**

* `SFIT.widderNorm (r : ℝ → E) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : 0 < x) (k : ℕ), ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖)`
  (5.9). Valued in `ℝ≥0∞` so that an unbounded family gives `⊤`, not the real-`⨆` junk `0`.
  `iteratedDeriv` agrees with `iteratedDerivWithin (Ioi 0)` on the open half-line, so values of
  `r` on $(-\infty,0]$ are irrelevant under the standing hypothesis `ContDiffOn ℝ ∞ r (Ioi 0)`.
* `SFIT.laguerre (n : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
  C ((n.choose k : ℝ) * (-1) ^ k / k !) * X ^ k` (5.16), with the Rodrigues formula
  $L_n=\frac{e^t}{n!}\frac{d^n}{dt^n}(t^ne^{-t})$ as a lemma. Neither library has Laguerre
  polynomials; lean-DLMF has `DLMF.OrthogonalPolynomials.laguerrePolynomialL α n x` (proved
  closure) for a later bridge.
* Completely monotone functions: reuse TauCeti `TauCeti.IsCompletelyMonotoneOnIoi`; error
  function: TauCeti `TauCeti.Real.erfc`; Bessel: Mathlib `Complex.besselJ`; digamma: Mathlib
  `Complex.digamma`; Euler's constant: `Real.eulerMascheroniConstant`.

* **5.1. Initial value theorem and Abelian theorem at the origin.** [Family: 5.1, 5.2, 5.3] Let
  $\mathcal Lf$ converge somewhere and $0<\delta\le1$ (sector $|\arg s|\le\arccos\delta$).
  (i) If $\nu,A$ are such that $\mathrm{Re}\,\nu>-1$ and $t^{-\nu}f(t)\to A$ as $t\to0+$, then
  $s^{\nu+1}\mathcal Lf(s)\to\Gamma(\nu+1)A$ as $s\to\infty$ in the sector; in particular
  $s\mathcal Lf(s)\to f(0+)$. With 4.9(b): if moreover $f_n(0+)$ exists, then
  $s^{n+1}\mathcal Lf(s)-\sum_{k<n}s^{n-k}c_k\to f_n(0+)$. The converse fails:
  $\mathcal L[(\pi t)^{-1/2}\cos(1/t)](s)=s^{-1/2}e^{-\sqrt{2s}}\cos\sqrt{2s}$. (ii) (5.2) If $f$
  is real, $\nu>-1$, $A\ne0$ real, and $f(t)\sim-At^{\nu}\log t$ as $t\to0+$, then
  $\mathcal Lf(x)\sim A\Gamma(\nu+1)x^{-\nu-1}(\log x-\psi(\nu+1))$ as real $x\to\infty$ (the
  synopsis's continuity hypothesis on $(0,\delta)$ is not needed). (iii) (5.3, Watson) If
  $-1<\mathrm{Re}\,\nu_0<\mathrm{Re}\,\nu_1<\cdots$ and
  $f(t)\sim\sum c_nt^{\nu_n}$ as $t\to0+$, then
  $\mathcal Lf(s)\sim\sum\Gamma(\nu_n+1)c_ns^{-\nu_n-1}$ as $s\to\infty$ in the sector. For a
  strictly increasing sequence of real parts the $O$-of-next-term convention of
  `HasAsymptoticExpansion` is equivalent to the synopsis's $o$-remainders.
  *Lean shape.*
  ```lean
  theorem LaplaceConvergent.tendsto_cpow_smul_laplace {f : ℝ → E} {s₀ ν : ℂ} {A : E}
      (hf : LaplaceConvergent f s₀) (hν : -1 < ν.re)
      (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) (𝓝[>] 0) (𝓝 A))
      {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun s ↦ s ^ (ν + 1) • laplace f s) (sectorAtTop δ)
        (𝓝 (Complex.Gamma (ν + 1) • A)) := by sorry

  theorem LaplaceConvergent.isEquivalent_laplace_log {f : ℝ → ℝ} {s₀ : ℂ} {ν A : ℝ}
      (hf : LaplaceConvergent (fun t ↦ (f t : ℂ)) s₀) (hν : -1 < ν) (hA : A ≠ 0)
      (hlog : f ~[𝓝[>] 0] fun t ↦ -A * t ^ ν * Real.log t) :
      (fun x : ℝ ↦ laplace (fun t ↦ (f t : ℂ)) x) ~[atTop] fun x : ℝ ↦
        A * Complex.Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1 : ℂ)) *
          (Real.log x - Complex.digamma (ν + 1)) := by sorry

  theorem LaplaceConvergent.hasAsymptoticExpansion_laplace {f : ℝ → E} {s₀ : ℂ}
      (hf : LaplaceConvergent f s₀) {ν : ℕ → ℂ} (hν₀ : -1 < (ν 0).re)
      (hν : StrictMono fun n ↦ (ν n).re) {c : ℕ → E}
      (hexp : Asymptotics.HasAsymptoticExpansion (𝓝[>] 0)
        (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f) {δ : ℝ} (hδ : 0 < δ) :
      Asymptotics.HasAsymptoticExpansion (sectorAtTop δ) (fun n s ↦ s ^ (-(ν n + 1)))
        (fun n ↦ Complex.Gamma (ν n + 1) • c n) (laplace f) := by sorry
  ```
  (`StrictMono` can probably be weakened to `∀ n, -1 < (ν n).re`, as in lean-DLMF.)
  *Present.* TauCeti `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`; Mathlib
  `Complex.hasDerivAt_Gamma_of_re_pos`; lean-DLMF Watson in a sector for $e^{-ct}F$ integrable
  (above; $O$-remainder form; proved).
  *Route.* Split $f=f\mathbf 1_{(0,1]}+f\mathbf 1_{(1,\infty)}$. The tail transform is
  $e^{-s}\mathcal L[f(\cdot+1)](s)$ (4.8) with $\mathcal L[f(\cdot+1)](s)=o(|s|)$ (4.6(iii)), so
  it is $O(|s|^{-N})$ for all $N$ in the sector. The head is integrable with compact support:
  (iii) is the lean-DLMF sector Watson lemma (port, applied with $e_n=\nu_n+1$); (i) needs the
  one-term $o$-version, proved by the substitution $t=u/|s|$ and dominated convergence (the same
  scaling as in lean-DLMF's `isBigO_integral_cexp_smul_sector`). (ii) similarly, with
  $\int_0^\infty u^{\nu}\log u\,e^{-u}=\Gamma'(\nu+1)$ (Mathlib) and the pair 5.12.
  *Size.* M.

* **5.4. Abelian theorem at infinity and final value theorem.** Let $f$ be locally integrable on
  $[0,\infty)$ and $0<\delta\le1$. (i) If $\mathrm{Re}\,\nu>-1$ and $t^{-\nu}f(t)\to A$ as
  $t\to\infty$, then $\mathcal Lf$ converges on $\mathrm{Re}\,s>0$ and
  $s^{\nu+1}\mathcal Lf(s)\to\Gamma(\nu+1)A$ as $s\to0$ in the sector. (ii) If
  $t^{-1}\int_0^tf\to A$, then $\sigma_c\le0$ and $x\mathcal Lf(x)\to A$ as real $x\downarrow0$.
  (iii) If $\int_0^\infty f$ converges (improperly), then $\mathcal Lf(x)\to\int_0^\infty f$ as
  $x\downarrow0$. (iv) Not conversely: $f=\sin$.
  *Lean shape.*
  ```lean
  theorem tendsto_cpow_smul_laplace_sectorNhdsZero {f : ℝ → E} {ν : ℂ} {A : E}
      (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
      (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {δ : ℝ} (hδ : 0 < δ) :
      (∀ s : ℂ, 0 < s.re → LaplaceConvergent f s) ∧
        Tendsto (fun s ↦ s ^ (ν + 1) • laplace f s) (sectorNhdsZero δ)
          (𝓝 (Complex.Gamma (ν + 1) • A)) := by sorry

  theorem tendsto_smul_laplace_of_tendsto_average {f : ℝ → E} {A : E}
      (hf : LocallyIntegrableOn f (Ici 0))
      (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) :
      abscissaOfConv f ≤ 0 ∧
        Tendsto (fun x : ℝ ↦ (x : ℂ) • laplace f x) (𝓝[>] 0) (𝓝 A) := by sorry

  theorem HasLaplace.tendsto_laplace_nhdsGT_zero {f : ℝ → E} {A : E} (hf : HasLaplace f 0 A) :
      Tendsto (fun x : ℝ ↦ laplace f x) (𝓝[>] 0) (𝓝 A) := by sorry
  ```
  *Present.* TauCeti `TauCeti.tendsto_setIntegral_exp_smul` (absolutely integrable case of (iii));
  Mathlib `Complex.tendsto_tsum_powerSeries_nhdsWithin_stolzSet` (series analogue); lean-DLMF
  `DLMF.AlgebraicAnalytic.hasAbelIntegral_of_tendsto` (regularity of Abel means of integrals over
  $\mathbb R$).
  *Route.* (iii) is the Abelian kernel lemma (F6) at $0$ applied to the representation of 4.1 with
  $s_0=0$: $\mathcal Lf(x)=x\int e^{-xt}\varphi$ with $\varphi\to\int_0^\infty f$. (ii) likewise
  with $x^2\int e^{-xt}\Phi(t)\,dt$ and $\Phi(t)/t\to A$. (i) substitute $t=u/|s|$, dominated
  convergence on the large-$t$ part plus the Gamma integral with complex rate; convergence for
  $\mathrm{Re}\,s>0$ since $\|f(t)\|=O(t^{\mathrm{Re}\,\nu})$.
  *Size.* M.

* **5.5. Tauberian theorem of Hardy and Littlewood.** [Family: 5.5, 5.6] (i) Let $f$ be locally
  integrable on $[0,\infty)$ with $\|tf(t)\|\le M$ for a.e. $t\ge\tau$. Then $\mathcal Lf$
  converges absolutely on $\mathrm{Re}\,s>0$, and if $\mathcal Lf(x)\to A$ as real
  $x\downarrow0$, then $\int_0^\infty f$ converges to $A$ ($E$-valued; ABHN Theorem 4.2.9).
  (ii) (5.6, Karamata) Let $g\ge0$ be locally integrable on $[0,\infty)$ with
  $\int_0^\infty e^{-xt}g<\infty$ for $x>0$, $\rho\ge0$ (the synopsis has $\rho>0$; $\rho=0$ is
  monotone convergence), and $x^\rho\int_0^\infty e^{-xt}g\to A$ as $x\downarrow0$. Then
  $t^{-\rho}\int_0^tg\to A/\Gamma(\rho+1)$. In Cesàro form, for $f\ge0$ integrable on $(0,1]$ and
  $\beta>-1$, $\frac{x^{\beta+1}}{\Gamma(\beta+1)}\int e^{-xt}t^\beta f\to f_\infty$ implies
  $t^{-1}\int_0^tf\to f_\infty$.
  *Lean shape.*
  ```lean
  theorem hasLaplace_zero_of_tendsto_laplace {f : ℝ → E} {M τ : ℝ} {A : E}
      (hf : LocallyIntegrableOn f (Ici 0))
      (hM : ∀ᵐ t ∂(volume.restrict (Ici τ)), ‖t • f t‖ ≤ M)
      (hA : Tendsto (fun x : ℝ ↦ laplace f x) (𝓝[>] 0) (𝓝 A)) :
      (∀ s : ℂ, 0 < s.re → LaplaceIntegrable f s) ∧ HasLaplace f 0 A := by sorry

  theorem tendsto_rpow_mul_integral_of_tendsto_laplace {g : ℝ → ℝ} {ρ A : ℝ}
      (hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
      (hg : ∀ x : ℝ, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * g t) (Ioi 0))
      (hρ : 0 ≤ ρ)
      (hA : Tendsto (fun x : ℝ ↦ x ^ ρ * ∫ t in Ioi 0, Real.exp (-(x * t)) * g t)
        (𝓝[>] 0) (𝓝 A)) :
      Tendsto (fun t : ℝ ↦ t ^ (-ρ) * ∫ τ in (0 : ℝ)..t, g τ) atTop
        (𝓝 (A / Real.Gamma (ρ + 1))) := by sorry
  ```
  *Present.* TauCeti `TauCeti.tendsto_sub_one_mul_tsum_rpow_iff_tendsto_sum_div_log` (Karamata's
  argument for a step function, $\rho=1$, private lemmas), Newman
  `TauCeti.LSeries.newmanLaplace_tendsto_integral`; Mathlib Wiener–Ikehara; lean-DLMF
  `tendsto_cesaro_of_abel_mean` (power series, $a_n\ge0$ or bounded; proved).
  *Route.* (ii) Karamata: the hypothesis gives $\int p(e^{-xt})e^{-xt}g(t)\,dt\cdot x^\rho\to
  \frac A{\Gamma(\rho)}\int_0^1p(u)(-\log u)^{\rho-1}du$ for polynomials $p$; approximate
  $\mathbf 1_{[e^{-1},1]}(u)/u$ from above and below by polynomials in $L^1((-\log u)^{\rho-1}du)$
  (Mathlib Weierstrass `exists_polynomial_near_of_continuousOn` plus a one-sided bump), generalizing
  TauCeti's private level-sum lemmas. (i) from (ii) applied to the nonnegative function
  $M/t+\mathrm{Re}\,\langle\ell,tf\rangle$-type combinations, or by Wielandt's proof (Korevaar,
  Tauberian Theory, Ch. I); the vector-valued form follows ABHN §4.2.
  *Size.* M each; L for the family.

* **5.7. Asymptotics of the original from the leading singularity.** Let $\alpha_0\in\mathbb C$,
  $\pi/2<\psi\le\pi$, $S=\{s\ne\alpha_0:|\arg(s-\alpha_0)|\le\psi\}$, $F$ holomorphic on $S$
  with $F(s)\to0$ as $|s|\to\infty$ in $S$, $a>\mathrm{Re}\,\alpha_0$, and
  $f(t)=\lim_{R\to\infty}\frac1{2\pi}\int_{-R}^{R}e^{(a+iy)t}F(a+iy)\,dy$ for $t>T$. If
  $F(s)\sim\sum c_n(s-\alpha_0)^{\nu_n}$ as $s\to\alpha_0$ in $S$ with
  $\mathrm{Re}\,\nu_0<\mathrm{Re}\,\nu_1<\cdots$, then
  $f(t)\sim e^{\alpha_0t}\sum\Gamma(-\nu_n)^{-1}c_nt^{-\nu_n-1}$ as $t\to+\infty$ (also in
  $|\arg t|\le\psi-\pi/2-\delta$). Mathlib's `Complex.Gamma (-n) = 0`
  (`Complex.Gamma_neg_nat_eq_zero`) makes `(Gamma (-ν))⁻¹ = 0` at $\nu\in\mathbb N$, which is
  exactly the convention of the synopsis.
  *Lean shape.*
  ```lean
  theorem hasAsymptoticExpansion_atTop_of_singularity {F : ℂ → E} {f : ℝ → E}
      {α₀ : ℂ} {ψ a T : ℝ} (hψ : π / 2 < ψ) (hψπ : ψ ≤ π)
      (hF : DifferentiableOn ℂ F {s | s ≠ α₀ ∧ |arg (s - α₀)| ≤ ψ})
      (hF₀ : Tendsto F (comap (‖·‖) atTop ⊓ 𝓟 {s | |arg (s - α₀)| ≤ ψ}) (𝓝 0))
      {ν : ℕ → ℂ} (hν : StrictMono fun n ↦ (ν n).re) {c : ℕ → E}
      (hexp : Asymptotics.HasAsymptoticExpansion (𝓝[{s | s ≠ α₀ ∧ |arg (s - α₀)| ≤ ψ}] α₀)
        (fun n s ↦ (s - α₀) ^ ν n) c F)
      (ha : α₀.re < a) (hf : ∀ t > T, Tendsto (fun R : ℝ ↦ (2 * π : ℂ)⁻¹ •
        ∫ y in -R..R, cexp ((a + y * I) * t) • F (a + y * I)) atTop (𝓝 (f t))) :
      Asymptotics.HasAsymptoticExpansion atTop
        (fun n (t : ℝ) ↦ cexp (α₀ * t) * (t : ℂ) ^ (-ν n - 1))
        (fun n ↦ (Complex.Gamma (-ν n))⁻¹ • c n) f := by sorry
  ```
  *Present.* TauCeti `Asymptotics.HasAsymptoticExpansion`; lean-DLMF Watson's lemma for Hankel
  loops (`DLMFMathlib/Analysis/Asymptotics/WatsonHankel.lean`, proved), the Bromwich partial
  integral `bromwichPartialIntegral` and contour lemmas (proved); lean-DLMF's
  `inverseLaplace_of_hasAsymptoticExpansion` is the other direction ($z\to\infty$, $t\to0$).
  *Route.* Deform the Bromwich line into a Hankel loop around $\alpha_0$ along the rays
  $\arg(s-\alpha_0)=\pm\psi$, using holomorphy, $F\to0$ and $t>0$ (Jordan-type estimate on the
  connecting arcs); then the Hankel-loop Watson lemma term by term, with Hankel's integral
  $\frac1{2\pi i}\int_{\mathrm{Ha}}e^uu^{\nu}\,du=1/\Gamma(-\nu)$ (in neither library; derive from
  the loop Watson lemma or from Mathlib's reflection formula). The complex-$t$ extension rotates
  the loop.
  *Size.* L.

* **5.9. Laplace transforms of bounded functions (Widder).** For $r\in C^\infty((0,\infty))$:
  (i) $r=\mathcal Lf$ on $(0,\infty)$ for some $f\in L^\infty(0,\infty)$ (scalar) iff
  $\|r\|_W<\infty$, and then $\|f\|_\infty=\|r\|_W$; (ii) for $E$-valued $r$ and every Banach
  $E$, $\|r\|_W<\infty$ iff $r(x)=x\,\mathcal L\Phi(x)$ ($=\int e^{-xt}\,d\Phi$) for a Lipschitz
  $\Phi$ with $\Phi(0)=0$. The validity of the $L^\infty$ characterization for $E$ exactly when
  $E$ has the Radon–Nikodym property is not selected (the property is not in Mathlib).
  *Lean shape.*
  ```lean
  theorem exists_laplace_eq_iff_widderNorm_lt_top {r : ℝ → ℂ}
      (hr : ContDiffOn ℝ ∞ r (Ioi 0)) :
      (∃ f : ℝ → ℂ, MemLp f ∞ (volume.restrict (Ioi 0)) ∧
        ∀ x : ℝ, 0 < x → laplace f x = r x) ↔ widderNorm r < ⊤ := by sorry

  theorem eLpNorm_top_eq_widderNorm {f : ℝ → ℂ}
      (hf : MemLp f ∞ (volume.restrict (Ioi 0))) :
      eLpNorm f ∞ (volume.restrict (Ioi 0)) = widderNorm (fun x : ℝ ↦ laplace f x) := by sorry

  theorem widderNorm_lt_top_iff_exists_lipschitzWith {r : ℝ → E}
      (hr : ContDiffOn ℝ ∞ r (Ioi 0)) :
      widderNorm r < ⊤ ↔ ∃ (Φ : ℝ → E) (K : ℝ≥0), LipschitzWith K Φ ∧ Φ 0 = 0 ∧
        ∀ x : ℝ, 0 < x → r x = (x : ℂ) • laplace Φ x := by sorry
  ```
  *Present.* TauCeti semigroup bounds
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_iteratedDeriv_resolventFun_le` (the
  necessity estimate for orbits), Hille–Yosida, Bernstein, `TauCeti.chafaiRescaled`; Mathlib
  Rademacher `LipschitzWith.ae_differentiableAt`, Arzelà–Ascoli.
  *Route.* Necessity: 4.4 and $\int t^ke^{-xt}=k!/x^{k+1}$. Sufficiency: the Post–Widder
  primitives $\Phi_k$ are uniformly Lipschitz with constant $\|r\|_W$ and converge (ABHN,
  Theorems 2.2.1 and 2.2.3, via the inversion formula of 4.15 for the integrated transform); in
  the scalar case Rademacher gives $f=\Phi'\in L^\infty$, and the norm equality follows from the
  two inequalities.
  *Size.* L.

* **5.11. Powers, exponentials and trigonometric functions.** [Family: 5.11, 5.12, 5.16] For
  $\mathrm{Re}\,\nu>-1$, $a\in\mathbb C$, with principal powers and logarithm:
  $\mathcal L[t^\nu](s)=\Gamma(\nu+1)s^{-\nu-1}$ and
  $\mathcal L[t^\nu e^{at}](s)=\Gamma(\nu+1)(s-a)^{-\nu-1}$ ($\mathrm{Re}\,s>\mathrm{Re}\,a$);
  $\sin at,\cos at$ ($\mathrm{Re}\,s>|\mathrm{Im}\,a|$), $\sinh at,\cosh at$
  ($\mathrm{Re}\,s>|\mathrm{Re}\,a|$) as in the synopsis; (5.12)
  $\mathcal L[\log t](s)=-(\gamma+\log s)/s$ and
  $\mathcal L[t^\nu\log t](s)=\Gamma(\nu+1)s^{-\nu-1}(\psi(\nu+1)-\log s)$ for
  $\mathrm{Re}\,s>0$; (5.16) $\mathcal L[L_n](s)=(s-1)^n/s^{n+1}$ for $\mathrm{Re}\,s>0$.
  *Lean shape.*
  ```lean
  theorem hasLaplace_cpow_mul_cexp {ν a s : ℂ} (hν : -1 < ν.re) (hs : a.re < s.re) :
      HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * cexp (a * t)) s
        (Complex.Gamma (ν + 1) / (s - a) ^ (ν + 1)) := by sorry

  theorem hasLaplace_sin {a s : ℂ} (hs : |a.im| < s.re) :
      HasLaplace (fun t : ℝ ↦ Complex.sin (a * t)) s (a / (s ^ 2 + a ^ 2)) := by sorry
  -- likewise `hasLaplace_cos`, `hasLaplace_sinh`, `hasLaplace_cosh` (`|a.re| < s.re`)

  theorem hasLaplace_cpow_mul_log {ν s : ℂ} (hν : -1 < ν.re) (hs : 0 < s.re) :
      HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Real.log t) s
        (Complex.Gamma (ν + 1) / s ^ (ν + 1) * (Complex.digamma (ν + 1) - Complex.log s)) := by
    sorry

  theorem hasLaplace_log {s : ℂ} (hs : 0 < s.re) :
      HasLaplace (fun t : ℝ ↦ (Real.log t : ℂ)) s
        (-(Real.eulerMascheroniConstant + Complex.log s) / s) := by sorry

  theorem hasLaplace_laguerre (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
      HasLaplace (fun t : ℝ ↦ ((laguerre n).eval t : ℂ)) s ((s - 1) ^ n / s ^ (n + 1)) := by
    sorry
  ```
  *Present.* TauCeti `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`,
  `TauCeti.integral_Ioi_exp_neg_mul_mul_sin` (real $s$); Mathlib `integral_exp_mul_complex_Ioi`,
  `Complex.hasDerivAt_Gamma_of_re_pos`, `Complex.digamma_one`; lean-DLMF `laplaceTransform_sin`,
  `_cos`, `_sinh`, `_cosh` (same hypotheses as the synopsis; proved).
  *Route.* All integrands are absolutely integrable, so each pair is a Bochner identity plus
  `LaplaceIntegrable.hasLaplace`. Powers and exponentials: TauCeti's complex-rate Gamma integral
  at rate $s-a$. Trigonometric: linearity from the exponential pair (port lean-DLMF). Logarithms:
  differentiate the complex-rate Gamma identity in $\nu$ (both sides holomorphic in $\nu$;
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`), then $\nu=0$ with $\psi(1)=-\gamma$.
  Laguerre: linearity and $\mathcal L[t^k]=k!/s^{k+1}$, binomial theorem.
  *Size.* S for powers, trigonometric and Laguerre; M for the logarithmic pairs.

* **5.13. Bessel functions of argument $at$.** [Family: 5.13, 5.14, 5.15] For $a>0$,
  $\mathrm{Re}\,s>0$, $R=(s^2+a^2)^{1/2}$ principal: $\mathcal L[J_\nu(at)](s)=(R-s)^\nu/(a^\nu R)$
  ($\mathrm{Re}\,\nu>-1$; $J_0$: $1/R$); $\mathcal L[J_\nu(at)/t](s)=(R-s)^\nu/(\nu a^\nu)$
  ($\mathrm{Re}\,\nu>0$); $\mathcal L[t^\nu J_\nu(at)](s)=2^\nu a^\nu\Gamma(\nu+\frac12)/
  (\sqrt\pi(s^2+a^2)^{\nu+1/2})$ ($\mathrm{Re}\,\nu>-\frac12$); $\mathcal L[J_0]$ converges at
  $s=0$ to $1$, not absolutely, and $J_0*J_0=\sin$ on $(0,\infty)$. (5.14) For
  $\mathrm{Re}\,\nu>-1$:
  $\mathcal L[t^{\nu/2}J_\nu(a\sqrt t)](s)=(a/2)^\nu e^{-a^2/(4s)}s^{-\nu-1}$.
  (5.15) With $\psi_a(t)=\frac a{2\sqrt\pi}t^{-3/2}e^{-a^2/(4t)}$:
  $\mathcal L[\psi_a](s)=e^{-a\sqrt s}$ ($a>0$),
  $\mathcal L[(\pi t)^{-1/2}e^{-a^2/(4t)}](s)=e^{-a\sqrt s}/\sqrt s$ ($a\ge0$),
  $\mathcal L[\mathrm{erfc}(a/(2\sqrt t))](s)=e^{-a\sqrt s}/s$ ($a\ge0$), and
  $\psi_a*\psi_b=\psi_{a+b}$ ($a,b>0$).
  *Lean shape.*
  ```lean
  theorem hasLaplace_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
      (hs : 0 < s.re) :
      HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t)) s
        (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν /
          ((a : ℂ) ^ ν * (s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ))) := by sorry

  theorem hasLaplace_besselJ_zero_zero : HasLaplace (fun t : ℝ ↦ Complex.besselJ 0 t) 0 1 ∧
      ¬ LaplaceIntegrable (fun t : ℝ ↦ Complex.besselJ 0 t) 0 := by sorry

  theorem posConvolution_besselJ_zero {t : ℝ} (ht : 0 < t) :
      posConvolution (fun t : ℝ ↦ Complex.besselJ 0 t) (fun t : ℝ ↦ Complex.besselJ 0 t)
        (ContinuousLinearMap.mul ℝ ℂ) t = Complex.sin t := by sorry

  theorem hasLaplace_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re)
      (ha : 0 < a) (hs : 0 < s.re) :
      HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) s
        ((a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1)) := by sorry

  theorem hasLaplace_erfc {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
      HasLaplace (fun t : ℝ ↦ (TauCeti.Real.erfc (a / (2 * Real.sqrt t)) : ℂ)) s
        (cexp (-(a * s ^ (1 / 2 : ℂ))) / s) := by sorry
  ```
  (and `hasLaplace_heatKernel`, `hasLaplace_rpow_neg_half_mul_exp`, the $J_\nu/t$ and
  $t^\nu J_\nu$ pairs, `posConvolution_heatKernel`, similarly).
  *Present.* Mathlib `Complex.besselJ` (definition, analyticity); TauCeti
  `TauCeti.Probability.mgf_id_levyMeasure` with `levyMeasure_eq_withDensity` (first heat-kernel
  pair at real $s$), `TauCeti.Real.erfc`; lean-DLMF `DLMF.Bessel.besselJ_laplace_integral`
  (complex $s$, ${}_2\tilde F_1$ form; proved), `integral_regularized0F1_gamma_scaled` (5.14 at
  real rate; proved), closed forms at real $s$ with sorry in the import closure (above).
  *Route.* 5.14: term-by-term from the ${}_0\tilde F_1$ series of `Complex.besselJ` (HasSum under
  the integral by dominated convergence), or port the lean-DLMF real-rate lemma and extend to
  $\mathrm{Re}\,s>0$ by the identity theorem (holomorphy from 4.4). 5.13: port the lean-DLMF
  ${}_2\tilde F_1$ evaluation and its quadratic-transformation reduction at real $s$, then identity
  theorem; $\mathcal L[J_0](0)=1$ from the Poisson integral
  $J_0(t)=\frac2\pi\int_0^{\pi/2}\cos(t\cos\theta)\,d\theta$, the Dirichlet integral, and 5.4(iii);
  $J_0*J_0=\sin$ from 4.10(ii), 5.11, Lerch 4.7 and continuity of both sides. 5.15: the Lévy
  pair plus the identity theorem; the second pair by integrating the first in $a$ (since
  $\partial_a[(\pi t)^{-1/2}e^{-a^2/4t}]=-\psi_a$); the $\mathrm{erfc}$ pair from
  $\frac d{dt}\mathrm{erfc}(a/2\sqrt t)=\psi_a(t)$ and 4.9(a); $\psi_a*\psi_b$ from 4.10(ii) and
  Lerch.
  *Size.* M each; L for the family because of the Bessel closed forms.

**Not selected.** 5.8 (partly covered by TauCeti's Bernstein theorem
`TauCeti.hausdorff_bernstein_widder_onIoi_existsUnique`; the missing consequences for $f\ge0$ are
a routine corollary of 4.1 and `TauCeti.isCompletelyMonotoneOnIoi_laplaceTransform` through the
`withDensity` bridge and an exponential tilt, with log-convexity from Hölder's inequality
`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`; the statement needs "$f$ not a.e. zero", see
corrections), 5.10 (routine corollary of 4.8: sum the delayed periods as a geometric series;
lean-DLMF `laplaceTransform_of_periodic` is the exponentially bounded case). 5.2 and 5.3 are in
family 5.1, 5.6 in family 5.5, 5.12 and 5.16 in family 5.11, 5.14 and 5.15 in family 5.13.

## 6. The Mellin transform

Mathlib defines `mellin`, `MellinConvergent` (membership in $X_{\mathrm{Re}\,s}$ for
a.e.-strongly measurable $f$, by `mellin_convergent_iff_norm`), `HasMellin`, `mellinInv`
and `Complex.VerticalIntegrable`. It proves the scaling, power and $f(x^a)$ rules as
unconditional identities, convergence and holomorphy with the first derivative under power
bounds at $0$ and $\infty$, the Fourier form `mellin_eq_fourier`, pointwise inversion at
continuity points, the Gamma and beta pairs, the exponential-series identity `hasSum_mellin`
and the functional equation of the completed zeta function. TauCeti adds the
logarithmic-coordinate form, the rule for $x^{-1}f(x^{-1})$, the multiplicative convolution
theorem, the product-kernel rule with a Parseval formula under a continuity hypothesis, the
pair $(1+x)^{-a}$, the complex-rate Gamma integral, the inverse transforms of $\Gamma$,
$\Gamma(s)\Gamma(a-s)$ and $1/(s(s+1))$, and the Laplace relation for real $s$. Missing are
holomorphy and all derivatives under the bare hypothesis $f\in X_{(a,b)}$, the uniform
Riemann–Lebesgue lemma, sectorial decay, the derivative, integral and Mellin-derivative rules,
inversion almost everywhere and from the transform side, uniqueness, the convolution
inversion and product formulas, the whole $L^2$ theory, the relations with the improper cosine,
sine and Hankel kernels and with the one-sided Hilbert transform, most transform pairs, the
general harmonic-sum identity, Ramanujan's master theorem, and exponential sampling. The
sibling project lean-DLMF has proved a large part of this material (see each entry; all
DLMF citations below were checked for `sorry` in their own proofs and in their local import
closures), and lean-codes has a complete proof of Ramanujan's master theorem. The section
needs first a weighted norm, the Mellin convolution, the Mellin differential operator with
its Sobolev-type space, the weighted $L^2$ space with its unitary Mellin map, $K_\nu$, and
the exponential-sampling kernel.

Sources: [mathematical synopsis](SYNOPSIS.md#6-the-mellin-transform);
[coverage inventory](STRUCTURE.md#6-the-mellin-transform).

**Definitions needed.**

- `SFIT.mellinWeightedENorm (c : ℝ) (f : ℝ → E) : ℝ≥0∞`
  $:=\int^-_{(0,\infty)}x^{c-1}\|f(x)\|_e\,dx$, the norm $\|f\|_{X_c}$. Extended-valued, so
  no junk: it is $\top$ exactly off $X_c$. Bridge lemma
  `mellinConvergent_iff_mellinWeightedENorm_lt_top` (for a.e.-strongly measurable $f$)
  from Mathlib's `mellin_convergent_iff_norm`. Membership in $X_{(a,b)}$ is written as the
  hypothesis `∀ σ ∈ Ioo a b, MellinConvergent f σ`, as in lean-DLMF's
  `DLMF.AlgebraicAnalytic.differentiableOn_mellin`; no new predicate.
- `SFIT.mellinConvolution (f : ℝ → ℂ) (g : ℝ → E) : ℝ → E`,
  $x\mapsto\int_{(0,\infty)}u^{-1}f(x/u)\,g(u)\,du$. Junk: the Bochner integral is $0$ at the
  null set of $x$ where it diverges (for $f,g\in X_c$, by Tonelli); harmless because every
  statement about it is almost everywhere or under a Mellin integral. Bridges: to the
  integrand `∫ y in Ioi 0, f y * g (x / y) / y` of TauCeti's `hasMellin_integral_mul_div`
  (substitution $u=x/y$) and to `DLMF.AlgebraicAnalytic.mellinConvolution` (same form).
- `SFIT.mellinDeriv (c : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => x * deriv f x + c * f x`, the
  operator $\Theta_c$, iterated as `(SFIT.mellinDeriv c)^[r]`. Junk: `deriv` is $0$ where
  $f$ is not differentiable; harmless because it is used only for locally absolutely
  continuous $f$ (differentiable a.e.) inside integrals.
- `SFIT.MemMellinSobolev (r : ℕ) (c : ℝ) (g : ℝ → ℂ) : Prop`: $g\in C^{r-1}(0,\infty)$
  (`ContDiffOn ℝ (r - 1) g (Ioi 0)`), `iteratedDeriv (r - 1) g` is
  `AbsolutelyContinuousOnInterval` on every $[a,b]\subset(0,\infty)$ (Mathlib), and both
  `MellinConvergent g c` and `MellinConvergent ((mellinDeriv c)^[r] g) c`. It is stated for
  the regular representative $g$; the class $W^{r,1}_c$ of the synopsis is
  $\{f : f=g \text{ a.e. on }(0,\infty)\}$, and Mellin transforms do not see the difference.
- `SFIT.mellinL2Measure (c : ℝ) : Measure ℝ :=`
  `(volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ (2 * c - 1))`, so that
  $X^2_c$ is `Lp ℂ 2 (mellinL2Measure c)`; and
  `SFIT.mellinL2 (c : ℝ) : Lp ℂ 2 (mellinL2Measure c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)`, the
  map $f\mapsto(2\pi)^{-1/2}\mathcal Mf(c+i\,\cdot)$, built as the composite of the isometry
  $f\mapsto e^{-cu}f(e^{-u})$ (TauCeti's logarithmic coordinates), Mathlib's
  `MeasureTheory.Lp.fourierTransformₗᵢ`, and the dilation $\tau\mapsto\tau/2\pi$ (from
  `mellin_eq_fourier`). No junk beyond the usual a.e. classes.
- `SFIT.mellinSinc (c x : ℝ) : ℝ := x ^ (-c) * Real.sinc (π * Real.log x)`, the kernel
  $\mathrm{lin}_c$ (Mathlib's `Real.sinc` is the unnormalized $\sin y/y$). Junk at $x\le0$
  (`Real.log 0 = 0`) is never used.
- `SFIT.besselK (ν z : ℂ) : ℂ` for 6.12–6.13 and 7.3: not in either library; port
  `DLMF.besselK` (`DLMF/Bessel/Basic/Definitions.lean`, sorry-free closure) or reuse the
  definition proposed for sections 10–11. Laplace, cosine and sine transforms are written
  inline as integrals here, to avoid depending on the section 4 definitions.

* **6.3. Analyticity and decay in the strip.** [Family: 6.3 with the logarithm rule of 6.4.]
  Let $f\in X_{(a,b)}$. Then $\mathcal Mf$ is holomorphic on $a<\mathrm{Re}\,s<b$; for every
  $r\in\mathbb N$, $(\log x)^rf\in X_{(a,b)}$ and
  $(\mathcal Mf)^{(r)}(s)=\mathcal M[(\log x)^rf](s)$. If $f\in X_c$ then
  $\mathcal Mf(c+i\tau)\to0$ as $|\tau|\to\infty$, and if $f\in X_{(a,b)}$ this holds
  uniformly for $c$ in every compact $[\alpha,\beta]\subset(a,b)$. Sectorial decay: let
  $0<\alpha,\beta\le\pi$, let $F$ be holomorphic on $\{z\ne0:-\alpha<\arg z<\beta\}$ with
  $F=f$ on $(0,\infty)$, and suppose that on every closed subsector
  $-\alpha'\le\arg z\le\beta'$ ($\alpha'<\alpha$, $\beta'<\beta$) and for every
  $\varepsilon>0$, $F(z)=O(|z|^{-a-\varepsilon})$ as $z\to0$ and
  $F(z)=O(|z|^{-b+\varepsilon})$ as $z\to\infty$. Then for every $\varepsilon>0$ and
  $[\sigma_1,\sigma_2]\subset(a,b)$, uniformly in $\sigma\in[\sigma_1,\sigma_2]$,
  $\mathcal Mf(\sigma+i\tau)=O(e^{-(\beta-\varepsilon)\tau})$ as $\tau\to+\infty$ and
  $O(e^{(\alpha-\varepsilon)\tau})$ as $\tau\to-\infty$.
  *Lean shape.*
  ```lean
  theorem SFIT.iteratedDeriv_mellin [CompleteSpace E] {f : ℝ → E} {a b : ℝ}
      (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (r : ℕ) {s : ℂ} (hs : s.re ∈ Ioo a b) :
      iteratedDeriv r (mellin f) s = mellin (fun x => (Real.log x : ℂ) ^ r • f x) s := by
    sorry

  theorem SFIT.tendstoUniformlyOn_mellin_vertical {f : ℝ → E} {a b α β : ℝ}
      (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hαβ : Icc α β ⊆ Ioo a b) :
      TendstoUniformlyOn (fun (τ σ : ℝ) => mellin f (σ + τ * I)) 0 (cocompact ℝ)
        (Icc α β) := by
    sorry

  theorem SFIT.isBigO_mellin_of_differentiableOn_sector {f : ℝ → ℂ} {F : ℂ → ℂ}
      {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ π) (hβ : 0 < β) (hβπ : β ≤ π)
      (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
      (hfF : ∀ x : ℝ, 0 < x → f x = F x)
      (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
        F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
      (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
        F =O[cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
      (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
      (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ atTop] fun p => Real.exp (-(β - ε) * p.2) := by
    sorry
  ```
  (and the mirror statement at `atBot` with $e^{(\alpha-\varepsilon)\tau}$).
  *Present.* Mathlib's `mellin_hasDerivAt_of_isBigO_rpow` (first derivative under power
  bounds) and `Real.zero_at_infty_fourier`; lean-DLMF's
  `DLMF.AlgebraicAnalytic.differentiableOn_mellin` (holomorphy under the bare
  $X_{(a,b)}$ hypothesis, ℂ-valued) and `tendsto_mellin_vertical` (one line), both proved
  with sorry-free closure (`DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes`).
  *Route.* Port `differentiableOn_mellin` to $E$-valued $f$; higher derivatives by
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with the majorant
  $|\log x|^{r}x^{\sigma-1}\le C(x^{\sigma_1-1}+x^{\sigma_2-1})$ and induction. Uniform
  Riemann–Lebesgue: by `mellin_eq_fourier`, $\sigma\mapsto g_\sigma$ is continuous into $L^1$
  on $[\alpha,\beta]$ (dominated convergence), so its image is compact, and
  $\|\hat g-\hat h\|_\infty\le\|g-h\|_1$ upgrades pointwise decay to uniform decay. Sectorial
  decay: in the logarithmic variable $u$ ($x=e^u$) the sector becomes the strip
  $-\alpha<\mathrm{Im}\,u<\beta$, and shifting $\mathrm{Im}\,u=0$ to $\mathrm{Im}\,u=\beta'$
  is a rectangle Cauchy argument (Mathlib
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) whose vertical sides vanish
  by the power bounds; the shifted integral carries the factor $e^{-\beta'\tau}$.
  *Size.* M (one real contour-shift argument; the rest is porting and dominated
  differentiation).

* **6.4. Operational rules.** [Family: 6.4, 6.5.] (i) Let $s\in\mathbb C$,
  $f\in X_{\mathrm{Re}\,s}$,
  $f$ locally absolutely continuous on $(0,\infty)$, $xf'(x)\in X_{\mathrm{Re}\,s}$, and
  $x^{\mathrm{Re}\,s}f(x)\to0$ as $x\to0^+$ and as $x\to\infty$. Then
  $\mathcal M[xf'](s)=-s\,\mathcal Mf(s)$. (ii) Let $n\ge1$, $f\in C^{n-1}(0,\infty)$ with
  $f^{(n-1)}$ locally absolutely continuous, $f^{(k)}\in X_{\mathrm{Re}\,s-n+k}$ for
  $0\le k\le n$, and $x^{s-k-1}f^{(n-k-1)}(x)\to0$ at $0^+$ and at $\infty$ for
  $0\le k\le n-1$. Then $\mathcal M[f^{(n)}](s)=(-1)^n(s-1)\cdots(s-n)\,\mathcal Mf(s-n)$;
  the analogous iterate gives $\mathcal M[(x\,d/dx)^nf](s)=(-s)^n\mathcal Mf(s)$. (iii) If
  $\mathrm{Re}\,s<0$ and $f\in X_{\mathrm{Re}\,s+1}$, then $\int_0^xf$ exists, lies in
  $X_{\mathrm{Re}\,s}$, and $\mathcal M[\int_0^xf](s)=-\mathcal Mf(s+1)/s$. (iv) Mellin
  translation: for $f\in X_c$, $h>0$,
  $\mathcal M[h^cf(h\,\cdot)](c+i\tau)=h^{-i\tau}\mathcal Mf(c+i\tau)$. (v) Mellin
  derivative: if $g$ satisfies `MemMellinSobolev r c`, then
  $\mathcal M[\Theta_c^rg](c+i\tau)=(-i\tau)^r\mathcal Mg(c+i\tau)$ for all real $\tau$,
  and $\Theta_c^kg\in X_c$ for $k\le r$; if this holds for every $c'\in[a,b]$, then for
  $a<c,\nu<b$, $\mathcal M[\Theta_c^rg](\nu+i\tau)=(c-\nu-i\tau)^r\mathcal Mg(\nu+i\tau)$.
  *Lean shape.*
  ```lean
  theorem SFIT.mellin_mul_deriv {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
      (hf' : MellinConvergent (fun x => (x : ℂ) * deriv f x) s)
      (hac : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
      (h0 : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) (𝓝[>] 0) (𝓝 0))
      (hinf : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) atTop (𝓝 0)) :
      mellin (fun x => (x : ℂ) * deriv f x) s = -s * mellin f s := by
    sorry

  theorem SFIT.mellin_integral_zero_left {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
      (hf : MellinConvergent f (s + 1)) :
      HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-mellin f (s + 1) / s) := by
    sorry

  theorem SFIT.mellin_iterate_mellinDeriv {r : ℕ} {c : ℝ} {g : ℝ → ℂ}
      (hg : SFIT.MemMellinSobolev r c g) (τ : ℝ) :
      (∀ k ≤ r, MellinConvergent ((SFIT.mellinDeriv c)^[k] g) c) ∧
      mellin ((SFIT.mellinDeriv c)^[r] g) (c + τ * I) =
        (-(τ * I)) ^ r * mellin g (c + τ * I) := by
    sorry
  ```
  with `SFIT.mellin_iteratedDeriv` for (ii) and the strip form of (v) under
  `∀ c' ∈ Icc a b, MemMellinSobolev r c' g`.
  *Present.* Mathlib's `mellin_comp_mul_left` (gives (iv) in two lines),
  `integral_Ioi_mul_deriv_eq_deriv_mul`, `AbsolutelyContinuousOnInterval` and its
  `integral_deriv_eq_sub` (real-valued); the logarithm rule is in entry 6.3.
  *Route.* (i) Integrate by parts on $[\varepsilon,R]$ (split into real and imaginary parts
  for the real-valued AC lemmas) and let $\varepsilon\to0$, $R\to\infty$; (ii) by induction
  from (i) applied to $f^{(k)}$ with `mellin_cpow_smul`; (iii) Fubini on
  $\{0<t<x\}$; (v) in logarithmic coordinates $G(u)=e^{cu}g(e^u)$ one has
  $G'(u)=e^{cu}(\Theta_cg)(e^u)$, so `MemMellinSobolev r c` is $G,G^{(r)}\in L^1(\mathbb R)$;
  the hard step is the intermediate-derivative bound $G^{(k)}\in L^1$, $0<k<r$ (an
  $L^1$ Landau–Kolmogorov inequality on $\mathbb R$), after which the formula is iterated
  (i) at $s=c+i\tau$ for $\Theta_c=x\,d/dx+c$.
  *Size.* M (integration by parts bookkeeping plus one interpolation inequality).

* **6.6. Inversion and uniqueness.** [Family: 6.6, 6.7.] (i) If $f\in X_c$ and
  $\tau\mapsto\mathcal Mf(c+i\tau)$ is integrable, then
  $\frac1{2\pi}\int\mathcal Mf(c+i\tau)x^{-c-i\tau}d\tau=f(x)$ for a.e. $x>0$, and at every
  $x>0$ where $f$ is continuous. (ii) If $f\in X_{(a,b)}$ and $\mathcal Mf$ is integrable on
  every vertical line of the strip, the inversion integral at each $x>0$ does not depend on
  $c\in(a,b)$. (iii) If $f\in X_c$ is of bounded variation on a neighbourhood of $x_0>0$,
  then $\frac1{2\pi i}\int_{c-iT}^{c+iT}\mathcal Mf(s)x_0^{-s}ds\to\frac12(f(x_0+0)+f(x_0-0))$
  as $T\to\infty$. (iv) Uniqueness: $f,g\in X_c$ with $\mathcal Mf=\mathcal Mg$ on
  $\mathrm{Re}\,s=c$ implies $f=g$ a.e. on $(0,\infty)$; $f,g\in X_{(a,b)}$ with transforms
  agreeing on a set with an accumulation point in the open strip implies $f=g$ a.e. (v)
  Transform side (6.7): let $F$ be holomorphic on $a<\mathrm{Re}\,s<b$, with
  $F(\sigma+i\tau)\to0$ as $|\tau|\to\infty$ uniformly on every closed substrip and
  $F(\sigma+i\cdot)\in L^1$ for every $\sigma\in(a,b)$. Then
  $f=\frac1{2\pi i}\int_{(c)}F(s)x^{-s}ds$ is independent of $c\in(a,b)$, $f\in X_{(a,b)}$
  and $\mathcal Mf=F$ on the strip; $|F(s)|\le K|s|^{-2}$ on the strip suffices, and then
  $f$ is continuous on $(0,\infty)$. (vi) Example: for $N\ge1$, $\Gamma$ on
  $-N<\mathrm{Re}\,s<1-N$ is the transform of $e^{-x}-\sum_{k<N}(-x)^k/k!$; and
  $\mathcal M\mathbf 1_{[1,2]}(s)=(2^s-1)/s$ is integrable on no vertical line.
  *Lean shape.*
  ```lean
  theorem SFIT.mellinInv_mellin_ae_eq [CompleteSpace E] {f : ℝ → E} {c : ℝ}
      (hf : MellinConvergent f c) (hF : VerticalIntegrable (mellin f) c) :
      ∀ᵐ x ∂(volume.restrict (Ioi 0)), mellinInv c (mellin f) x = f x := by
    sorry

  theorem SFIT.ae_eq_of_mellin_eq_vertical {f g : ℝ → E} {c : ℝ}
      (hf : MellinConvergent f c) (hg : MellinConvergent g c)
      (h : ∀ τ : ℝ, mellin f (c + τ * I) = mellin g (c + τ * I)) :
      f =ᵐ[volume.restrict (Ioi 0)] g := by
    sorry

  theorem SFIT.hasMellin_mellinInv [CompleteSpace E] {F : ℂ → E} {a b c : ℝ}
      (hc : c ∈ Ioo a b) (hF : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b})
      (hdecay : ∀ α β, Icc α β ⊆ Ioo a b →
        TendstoUniformlyOn (fun (τ σ : ℝ) => F (σ + τ * I)) 0 (cocompact ℝ) (Icc α β))
      (hint : ∀ σ ∈ Ioo a b, VerticalIntegrable F σ) :
      (∀ c' ∈ Ioo a b, ∀ x : ℝ, 0 < x → mellinInv c' F x = mellinInv c F x) ∧
      ∀ s : ℂ, s.re ∈ Ioo a b → HasMellin (mellinInv c F) s (F s) := by
    sorry
  ```
  plus `SFIT.ae_eq_of_mellin_eqOn_of_accPt` (hypotheses `AccPt s₀ (𝓟 S)`,
  `S ⊆ {s | s.re ∈ Ioo a b}`, `s₀.re ∈ Ioo a b`), the independence statement (ii), and the
  port of the bounded-variation limit (iii).
  *Present.* Mathlib's `mellinInv_mellin_eq` (continuity points), `mellinInv_eq_fourierInv`;
  TauCeti's three explicit inverse transforms and Dini-type Fourier inversion
  (`MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier`). Proved in
  siblings: `DLMF.AlgebraicAnalytic.tendsto_mellin_inversion_pv` (exactly (iii), ℂ-valued;
  closure clean), `ae_eq_zero_of_mellin_vertical_eq_zero`
  (`DLMFMathlib.Analysis.MellinUniqueness`, the first half of (iv); clean),
  `DLMF.Gamma.IntegralRepresentations.Gamma_truncated_exp` (the forward pair in (vi);
  clean), lean-codes `ToMathlib.Analysis.MellinBarnes.integral_vertical_eq_of_tendstoUniformlyOn`
  (line shifting) and `mellin_mellinInv_eq` (forward transform of an inverse on its own line),
  all proved with clean closures.
  *Route.* (i): uniqueness (iv) applied to $f-h$ is circular since
  $h=\mathrm{mellinInv}$ need not lie in $X_c$; instead transport to $\mathbb R$ by
  `mellin_eq_fourier` and prove $g=\mathcal F^{-1}\hat g$ a.e. for $g,\hat g\in L^1$ by
  pairing against Gaussians (`VectorFourier.integral_fourierIntegral_smul_eq_flip`) and
  letting the Gaussian width tend to $0$ (the a.e. form is the missing Fourier lemma).
  (ii): both sides are continuous in $x$ and equal $f$ a.e. (iv) second half: identity
  theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`) on the strip, then the
  first half. (v): line shifting gives independence of $c$; the bound
  $|f(x)|\le\frac{x^{-\sigma}}{2\pi}\|F(\sigma+i\cdot)\|_1$ for every $\sigma\in(a,b)$ gives
  $f\in X_{(a,b)}$; then `mellin_mellinInv_eq` (port) on each line. (vi): (v) or
  `Gamma_truncated_exp` with $f\in X_{(-N,1-N)}$.
  *Size.* M (mostly ports; the a.e. Fourier inversion lemma is the one new argument).

* **6.8. Convolution theorem.** [Family: 6.8, 6.9.] (i) If $f,g\in X_c$, then
  $f\star g\in X_c$ and $\mathcal M[f\star g]=\mathcal Mf\,\mathcal Mg$ on
  $\mathrm{Re}\,s=c$; if moreover $\mathcal Mf(c+i\cdot)\in L^1$, then for every $x>0$,
  $(f\star g)(x)=\frac1{2\pi}\int\mathcal Mf(c+i\tau)\mathcal Mg(c+i\tau)x^{-c-i\tau}d\tau$.
  (ii) Example: for $\mathrm{Re}\,\alpha>0$, $x>0$,
  $\int_0^\infty t^{\alpha-1}e^{-t-t/x}dt=\Gamma(\alpha)(1+1/x)^{-\alpha}$, obtained from
  $f=t^\alpha e^{-t}$, $g=e^{-1/t}$ on $-\mathrm{Re}\,\alpha<c<0$. (iii) Parseval (6.9): if
  $g\in X_c$, $f\in X_{1-c}$ and $\tau\mapsto\mathcal Mf(1-c-i\tau)$ is integrable, then
  $\int_0^\infty fg\,dx=\frac1{2\pi}\int\mathcal Mf(1-c-i\tau)\mathcal Mg(c+i\tau)d\tau$.
  (iv) If $f\in X_c$, $g\in X_{\mathrm{Re}\,z-c}$ and $\mathcal Mf(c+i\cdot)\in L^1$, then
  $fg\in X_{\mathrm{Re}\,z}$ and
  $\mathcal M[fg](z)=\frac1{2\pi}\int\mathcal Mf(c+i\tau)\mathcal Mg(z-c-i\tau)d\tau$. (v) For
  $\lambda,\mu>0$, under the hypotheses of (iii),
  $\int_0^\infty f(\lambda x)g(\mu x)dx=\frac1{2\pi i}\int_{(1-c)}F(s)G(1-s)\lambda^{-s}
  \mu^{s-1}ds$.
  *Lean shape.*
  ```lean
  theorem SFIT.mellinConvolution_eq_mellinInv {f g : ℝ → ℂ} {c x : ℝ} (hx : 0 < x)
      (hf : MellinConvergent f c) (hg : MellinConvergent g c)
      (hF : VerticalIntegrable (mellin f) c) :
      SFIT.mellinConvolution f g x = mellinInv c (fun s => mellin f s * mellin g s) x := by
    sorry

  theorem SFIT.hasMellin_mul_eq_integral {f g : ℝ → ℂ} {c : ℝ} {z : ℂ}
      (hf : MellinConvergent f c) (hg : MellinConvergent g (z - c))
      (hF : VerticalIntegrable (mellin f) c) :
      HasMellin (fun x => f x * g x) z
        ((2 * π)⁻¹ * ∫ τ : ℝ, mellin f (c + τ * I) * mellin g (z - (c + τ * I))) := by
    sorry
  ```
  *Present.* TauCeti's `hasMellin_integral_mul_div` (first claim of (i)),
  `hasMellin_integral_mul_comp_mul` (product kernel), `integral_mul_comp_mul_eq_mellinInv`
  (Parseval with continuity hypothesis). Proved in siblings with clean closures:
  `DLMFMathlib.Analysis.MellinParseval.integral_mul_eq_mellin_parseval` (exactly (iii),
  with integrability on either line), `DLMF.AlgebraicAnalytic.integral_mul_comp_mul_eq_mellin`
  (the product-kernel Parseval without continuity), `mellin_mellinConvolution`.
  *Route.* (i) second claim: $\mathcal Mf(c+i\cdot)\in L^1$ makes $f$ a.e. equal to a
  continuous $\tilde f$ with $|\tilde f(y)|\le Cy^{-c}$ (entry 6.6 (i)); then
  $f\star g=\tilde f\star g$ everywhere and Fubini applies. (iii) port. (iv) apply (iii) to
  $x^{z-1}g$ after the bound on $\tilde f$ shows $fg\in X_{\mathrm{Re}\,z}$. (v) scaling by
  `mellin_comp_mul_left`. (ii) TauCeti's complex-rate Gamma integral.
  *Size.* S (ports and assembly, after 6.6 (i)).

* **6.10. Mellin–Plancherel theorem.** Let $c\in\mathbb R$. (i) If $f\in X_c\cap X^2_c$,
  then $\tau\mapsto\mathcal Mf(c+i\tau)$ is square integrable and
  $\int_0^\infty|f|^2x^{2c-1}dx=\frac1{2\pi}\int|\mathcal Mf(c+i\tau)|^2d\tau$. (ii) There is a
  unique unitary $\mathcal M_c:X^2_c\to L^2(\mathbb R)$ with
  $\mathcal M_cf=(2\pi)^{-1/2}\mathcal Mf(c+i\cdot)$ a.e. for $f\in X_c\cap X^2_c$; for every
  $f\in X^2_c$ it is the $L^2$ limit as $\rho\to\infty$ of
  $(2\pi)^{-1/2}\int_{1/\rho}^\rho f(x)x^{c+i\tau-1}dx$, and the inverse is the $X^2_c$ limit of
  $(2\pi)^{-1}\int_{-\rho}^\rho\mathcal Mf(c+i\tau)x^{-c-i\tau}d\tau$. (iii) The polarized
  identity $\int_0^\infty f\bar g\,x^{2c-1}dx=(2\pi)^{-1}\int\mathcal Mf\,\overline{\mathcal Mg}
  \,d\tau$. (iv) If $f\in X^2_c$ and $g\in X_c$, then $f\star g\in X^2_c$ and
  $\mathcal M_c(f\star g)=\mathcal Mg(c+i\cdot)\,\mathcal M_cf$ a.e.
  *Lean shape.*
  ```lean
  theorem SFIT.integral_norm_sq_mul_rpow_eq {f : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
      (hf₂ : MemLp f 2 (SFIT.mellinL2Measure c)) :
      MemLp (fun τ : ℝ => mellin f (c + τ * I)) 2 ∧
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) =
        (2 * π)⁻¹ * ∫ τ : ℝ, ‖mellin f (c + τ * I)‖ ^ 2 := by
    sorry

  theorem SFIT.mellinL2_coeFn {f : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
      (hf₂ : MemLp f 2 (SFIT.mellinL2Measure c)) :
      (SFIT.mellinL2 c (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume]
        fun τ => ((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) * mellin f (c + τ * I) := by
    sorry

  theorem SFIT.tendsto_eLpNorm_truncated_mellin_sub_mellinL2 {c : ℝ}
      (f : Lp ℂ 2 (SFIT.mellinL2Measure c)) :
      Tendsto (fun ρ : ℝ => eLpNorm (fun τ : ℝ => ((2 * π) ^ (-(1 / 2 : ℝ)) : ℝ) *
          (∫ x in Ioo ρ⁻¹ ρ, (x : ℂ) ^ (c + τ * I - 1) * f x) - SFIT.mellinL2 c f τ) 2 volume)
        atTop (𝓝 0) := by
    sorry
  ```
  *Present.* Mathlib's `MeasureTheory.Lp.fourierTransformₗᵢ` with `norm_fourier_eq` and
  `inner_fourier_eq`, and `mellin_eq_fourier`; lean-DLMF's
  `DLMF.AlgebraicAnalytic.integral_sq_eq_mellin` (real $f$, $c=\frac12$, assuming the
  transform integrable; proved) is a special case of (i) only.
  *Route.* The map $f\mapsto e^{-cu}f(e^{-u})$ is a linear isometry
  $X^2_c\to L^2(\mathbb R)$ (change of variables, `MeasurePreserving` for `Real.exp` with
  densities); compose with `fourierTransformₗᵢ` and the dilation by $2\pi$. (i) is then
  Mathlib's statement that the $L^2$ transform agrees with the integral on $L^1\cap L^2$.
  The truncation limits are the $L^2$ continuity of the transform on $\mathbf 1_{[1/\rho,
  \rho]}f\to f$. (iv): Young's inequality on the group $(0,\infty)$ in logarithmic
  coordinates (Mathlib's convolution `MeasureTheory.convolution` on $\mathbb R$) and the
  $L^1\times L^2$ Fourier convolution theorem.
  *Size.* M (measure-transport plumbing around Mathlib's $L^2$ Fourier isometry).

* **6.11. Relations with other transforms.** Let $0<\sigma<1$ and $s=\sigma+i\tau$.
  (i) Improper product kernels: let $h$ be locally integrable on $(0,\infty)$ with
  $\sup_{R>0}|\int_0^Ry^{s-1}h(y)dy|<\infty$ and $\int_0^Ry^{s-1}h(y)dy\to H(s)$ as
  $R\to\infty$; let $f\in X_{1-\sigma}$ with
  $\int_0^R\int_0^\infty x^{\sigma-1}|h(xt)f(t)|\,dt\,dx<\infty$ for every $R$. Then
  $\lim_{R\to\infty}\int_0^Rx^{s-1}\int_0^\infty h(xt)f(t)\,dt\,dx=H(s)\,\mathcal Mf(1-s)$.
  Instances: cosine and sine kernels with $H(s)=\Gamma(s)\cos\frac{\pi s}2$, resp.
  $\pi/(2\Gamma(1-s)\cos\frac{\pi s}2)$, for $f\in X_{1-\sigma}\cap X_1$; the Hankel kernel
  $\sqrt{y}J_\nu(y)$ with $H(s)=2^{s-1/2}\Gamma(\frac{2\nu+2s+1}4)/
  \Gamma(\frac{2\nu-2s+3}4)$ for $-\mathrm{Re}\,\nu-\frac12<\sigma<1$ under the same
  double-integral hypothesis. (ii) One-sided Hilbert transform: for $f\in X^2_\sigma$, the
  limit $Qf(x)=\lim_{\varepsilon\to0}\int_{|t-x|>\varepsilon,\,t>0}f(t)(t-x)^{-1}dt$ exists for
  a.e. $x>0$, $Qf\in X^2_\sigma$, and
  $\mathcal M_\sigma(Qf)=\pi\cot(\pi(\sigma+i\cdot))\,\mathcal M_\sigma f$ a.e. (iii) The
  Laplace relation $\mathcal M[\int_0^\infty e^{-xt}f(t)dt](s)=\Gamma(s)\mathcal Mf(1-s)$
  ($\sigma>0$, $f\in X_{1-\sigma}$) and the Stieltjes relation
  $\mathcal M[\int_0^\infty(x+t)^{-\rho}f(t)dt](s)=\Gamma(s)\Gamma(\rho-s)\Gamma(\rho)^{-1}
  \mathcal Mf(s-\rho+1)$ ($0<\sigma<\mathrm{Re}\,\rho$, $f\in X_{\sigma-\mathrm{Re}\,\rho+1}$)
  are absolutely convergent and are recorded as instances.
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_mellin_integral_kernel_mul {h f : ℝ → ℂ} {H s : ℂ}
      (hh : LocallyIntegrableOn h (Ioi 0))
      (hbdd : ∃ C, ∀ R > 0, ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y‖ ≤ C)
      (hH : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H))
      (hf : MellinConvergent f (1 - s))
      (hdouble : ∀ R > 0, Integrable (Function.uncurry fun x t : ℝ =>
        x ^ (s.re - 1) * ‖h (x * t) * f t‖) ((volume.restrict (Ioc 0 R)).prod
          (volume.restrict (Ioi 0)))) :
      Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
          (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, h (x * t) * f t) atTop
        (𝓝 (H * mellin f (1 - s))) := by
    sorry
  ```
  with instances `SFIT.tendsto_mellin_cosTransform`, `..._sinTransform`,
  `..._hankelTransform` and the $L^2$ statement `SFIT.mellinL2_halfLineHilbert`.
  *Present.* TauCeti's `hasMellin_integral_mul_comp_mul` (absolutely convergent product
  kernels; with TauCeti's `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` this gives
  (iii) Laplace for complex $s$ directly) and `hasMellin_integral_mul_div` with
  `Complex.hasMellin_one_add_cpow_neg` (Stieltjes); lean-DLMF's
  `DLMF.Gamma.IntegralRepresentations.Gamma_cos`/`Gamma_sin` (real $s$),
  `DLMF.Bessel.tendsto_integral_besselJ_mellin` (Weber, improper; own proof sorry-free,
  closure contains the unrelated admission `DLMF.Hypergeometric.large_opposite_parameters_bessel`)
  and `DLMF.AlgebraicAnalytic.tendsto_mellin_inv_one_sub_pv` (the Hilbert multiplier as a
  p.v. Mellin pair; clean).
  *Route.* (i) Fubini on $(0,R)\times(0,\infty)$, then substitute $y=xt$ in the inner
  integral and use dominated convergence with the uniform bound on partial integrals and
  $|f(t)|t^{-\sigma}\in L^1$. The kernels' $H$ are entry 6.12. (ii) Transport by 6.10: the
  operator is convolution on $(0,\infty)$ with the p.v. kernel $(1-u)^{-1}$, whose Mellin
  multiplier is $\pi\cot\pi s$ (the sibling p.v. pair); prove $L^2$ boundedness on the
  multiplier side and identify the truncated operators.
  *Size.* M ((i) is S; the p.v. $L^2$ identification in (ii) is the real argument).

* **6.12. Elementary pairs.** [Family: 6.12, 6.13.] The pairs of 6.12 and 6.13, each with
  its strip, in the absolute or improper sense stated there: $e^{-\pi x^2}\mapsto
  \frac12\pi^{-s/2}\Gamma(\frac s2)$; $e^{-x}-\sum_{k<n}(-x)^k/k!\mapsto\Gamma(s)$ on
  $-n<\mathrm{Re}\,s<1-n$; $e^{ix}\mapsto e^{i\pi s/2}\Gamma(s)$, $\cos x$, $\sin x$
  (improper at $\infty$; $\sin$ on $-1<\mathrm{Re}\,s<1$ in the junk-free form
  $\pi/(2\Gamma(1-s)\cos\frac{\pi s}2)$, which is the correct value $\frac\pi2$ at $s=0$, where
  Lean's $\Gamma(0)=0$ would make $\Gamma(s)\sin\frac{\pi s}2$ wrong); $(1-x)^{-1}\mapsto
  \pi\cot\pi s$ (p.v.); $\log(1+x)\mapsto\pi/(s\sin\pi s)$, $\log|1-x|\mapsto\pi/(s\tan\pi s)$
  on $-1<\mathrm{Re}\,s<0$; $\mathbf 1_{(0,1)}(\log x)^n\mapsto(-1)^nn!\,s^{-n-1}$;
  $J_\nu(ax)$ (Weber, absolute for $\mathrm{Re}\,s<\frac12$, improper up to $\frac32$, value
  $0$ at the zeros of $1/\Gamma(\frac{\nu-s}2+1)$, which Lean's `x / Gamma pole = 0`
  reproduces correctly); $x^{-\nu/2}J_\nu(2\sqrt x)\mapsto\Gamma(s)/\Gamma(1+\nu-s)$;
  $K_\nu(ax)\mapsto2^{s-2}a^{-s}\Gamma(\frac{s-\nu}2)\Gamma(\frac{s+\nu}2)$ on
  $\mathrm{Re}\,s>|\mathrm{Re}\,\nu|$; $2K_0(2\sqrt x)\mapsto\Gamma(s)^2$.
  *Lean shape.* (representatives)
  ```lean
  theorem SFIT.tendsto_integral_cpow_mul_sin {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
      Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
        (𝓝 (π / (2 * Gamma (1 - s) * Complex.cos (π * s / 2)))) := by
    sorry

  theorem SFIT.hasMellin_exp_neg_sub_sum {n : ℕ} {s : ℂ} (hs₀ : -(n + 1 : ℝ) < s.re)
      (hs₁ : s.re < -n) :
      HasMellin (fun x : ℝ => cexp (-x) - ∑ k ∈ Finset.range (n + 1), (-x : ℂ) ^ k / k !)
        s (Gamma s) := by
    sorry

  theorem SFIT.hasMellin_besselK {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hs : |ν.re| < s.re) :
      HasMellin (fun x : ℝ => SFIT.besselK ν (a * x)) s
        (2 ^ (s - 2) * (a : ℂ) ^ (-s) * Gamma ((s - ν) / 2) * Gamma ((s + ν) / 2)) := by
    sorry
  ```
  *Present.* Mathlib: $e^{-x}$, $\mathbf 1_{(0,1]}x^a$, beta on $(0,1)$; TauCeti:
  $e^{-px}$ (complex $p$), $(1+x)^{-a}$, $e^{-x}-1$ for real $s$. Proved in lean-DLMF:
  `Gamma_truncated_exp` (Cauchy–Saalschütz, complex $s$; clean), `Gamma_cos`, `Gamma_sin`
  (real $s$; clean), `tendsto_mellin_inv_one_sub_pv`, `mellin_log_one_add_mul` (with
  complex dilation $a$), `mellin_log_indicator_lt` ($n=1$) in
  `DLMF.AlgebraicAnalytic.Transforms.MellinTable` (clean), `mellin_besselK`/`besselK_mellin`
  in `DLMF.Bessel.KMellin` (clean), `tendsto_integral_besselJ_mellin` and
  `integrableOn_besselJ_mellin` in `DLMF.Bessel.JMellin` (own proofs sorry-free; closure
  contains the unrelated admission noted in 6.11).
  *Route.* Port the sibling proofs. New: complex $s$ for $e^{ix}$, $\cos$, $\sin$ by
  rotating the Gamma integral to the imaginary axis (contour in the quarter plane, Jordan
  bound), or by analytic continuation in $s$ of the real-$s$ identities (both sides
  holomorphic in the strip; improper integrals locally uniformly convergent);
  $\log|1-x|$ by parts from the p.v. pair; $(\log x)^n$ from 6.3 applied to
  `hasMellin_one_Ioc`; $x^{-\nu/2}J_\nu(2\sqrt x)$ and $2K_0(2\sqrt x)$ by
  `mellin_comp_rpow`, `mellin_cpow_smul`, `mellin_comp_mul_left`.
  *Size.* M (many short pieces; the complex-$s$ trigonometric pairs are the only new
  argument; depends on `SFIT.besselK`).

* **6.14. Dirichlet series, zeta function and theta function.** (i) Harmonic sums: let
  $\lambda_k\in\mathbb C$, $\mu_k>0$ (countable index), $f\in X_{\mathrm{Re}\,s}$ and
  $\sum_k|\lambda_k|\mu_k^{-\mathrm{Re}\,s}<\infty$. Then
  $g(x)=\sum_k\lambda_kf(\mu_kx)$ converges absolutely for a.e. $x>0$,
  $g\in X_{\mathrm{Re}\,s}$ and $\mathcal Mg(s)=\Lambda(s)\mathcal Mf(s)$ with
  $\Lambda(s)=\sum_k\lambda_k\mu_k^{-s}$ (this is also the first claim of 7.14). Special
  cases: $\mathcal M[\sum_{n\ge1}f(nx)]=\zeta\mathcal Mf$ and the alternating form with
  $(1-2^{1-s})\zeta(s)$, for $f\in X_{(a,b)}$, $b>1$, $\max(1,a)<\mathrm{Re}\,s<b$.
  (ii) Müntz: if $f$ is of bounded variation on $(0,\infty)$,
  $f(x)=f(0^+)+O(x^\alpha)$ ($\alpha>0$) at $0^+$ and $f(x)=O(x^{-b})$ ($b>1$) at $\infty$,
  then for $0<\mathrm{Re}\,s<1$,
  $\zeta(s)\mathcal Mf(s)=\int_0^\infty x^{s-1}(\sum_{n\ge1}f(nx)-\mathcal Mf(1)/x)dx$.
  (iii) The pairs $1/(e^x-1)\mapsto\Gamma\zeta$ on $\mathrm{Re}\,s>1$, $1/(e^x-1)-1/x$ on
  $(0,1)$, $1/(e^x-1)-1/x+\frac12$ on $(-1,0)$, $1/(e^x+1)\mapsto(1-2^{1-s})\Gamma\zeta$ on
  $\mathrm{Re}\,s>0$, and $\mathcal M\psi(s/2)=\pi^{-s/2}\Gamma(s/2)\zeta(s)$ on
  $\mathrm{Re}\,s>1$ with $\psi(x)=\sum_{n\ge1}e^{-\pi n^2x}$.
  *Lean shape.*
  ```lean
  theorem SFIT.hasMellin_tsum_smul_comp_mul {ι : Type*} [Countable ι] {lam : ι → ℂ}
      {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) {f : ℝ → E} {s : ℂ} (hf : MellinConvergent f s)
      (hΛ : Summable fun k => ‖lam k‖ * μ k ^ (-s.re)) :
      HasMellin (fun x => ∑' k, lam k • f (μ k * x)) s
        ((∑' k, lam k * (μ k : ℂ) ^ (-s)) • mellin f s) := by
    sorry

  theorem SFIT.riemannZeta_mul_mellin_eq_integral {f : ℝ → ℂ} {α b : ℝ} {f₀ : ℂ}
      (hα : 0 < α) (hb : 1 < b) (hbv : BoundedVariationOn f (Ioi 0))
      (h0 : (fun x => f x - f₀) =O[𝓝[>] 0] fun x => x ^ α)
      (hinf : f =O[atTop] fun x => x ^ (-b)) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
      riemannZeta s * mellin f s =
        ∫ x in Ioi 0, (x : ℂ) ^ (s - 1) * (∑' n : ℕ, f ((n + 1) * x) - mellin f 1 / x) := by
    sorry
  ```
  The `∑'` junk value $0$ at the null set of divergent $x$ is harmless because
  `HasMellin` only integrates it.
  *Present.* Mathlib's `hasSum_mellin` family (the kernel $e^{-x}$ only),
  `completedZeta_eq_tsum_of_one_lt_re`, `completedRiemannZeta_one_sub`,
  `riemannZeta_one_sub`, `jacobiTheta_S_smul` (the meromorphic continuation, functional
  equation and theta transformation are therefore covered; the Mellin form of $\psi$ is
  internal to `WeakFEPair.hasMellin`). Proved in lean-DLMF
  (`DLMF.Zeta.IntegralReps.ExponentialKernels`, clean closure):
  `riemannZeta_eq_integral_exp_sub_one` (25.5.1), `riemannZeta_eq_integral_exp_add_one`
  (25.5.3), `riemannZeta_eq_half_add_integral` (25.5.6, with the $e^{-x}$ weight).
  *Route.* (i) Tonelli for the absolute series, `mellin_comp_mul_left` termwise, then
  `integral_tsum`. (ii) for $1<\mathrm{Re}\,s<b$ use (i); subtract
  $\mathcal Mf(1)/x$, whose Mellin transform is a pole, and continue: on $0<\mathrm{Re}\,s<1$
  the function $\sum f(nx)-\mathcal Mf(1)/x$ is $O(1)$ near $0$ (Euler–Maclaurin for BV $f$,
  TauCeti `sum_Icc_eq_eulerMaclaurin_of_hasDerivAt` or a direct Abel-summation estimate)
  and $O(x^{-1})$ at $\infty$; identity theorem across $\mathrm{Re}\,s=1$ using the pole
  cancellation at $s=1$. (iii) from (i), (ii) and the sibling ports; $\psi$ from (i) with
  $f=e^{-\pi x}$, $\mu_n=n^2$.
  *Size.* M (Müntz's continuation is the one real argument).

* **6.15. Ramanujan's master theorem.** Let $0<\delta<1$, $A<\pi$, and let $\varphi$ be
  holomorphic on $\mathrm{Re}\,z>-\delta$ with $|\varphi(z)|\le Ce^{P\,\mathrm{Re}\,z+
  A|\mathrm{Im}\,z|}$ there. Then there is $F$ on $(0,\infty)$ with
  $F(x)=\sum_{k\ge0}\varphi(k)(-x)^k$ (absolutely) for $0<x<e^{-P}$, $F$ extends
  holomorphically to the sector $|\arg x|<\pi-A$, and for $0<\mathrm{Re}\,s<\delta$,
  $F\in X_{\mathrm{Re}\,s}$ and $\mathcal MF(s)=\pi\varphi(-s)/\sin\pi s$. Equivalent
  $\psi$-form with $\varphi=\psi/\Gamma(\cdot+1)$; the example $e^{-x}\mapsto\Gamma$; the
  counterexample $\varphi=\sin\pi z$ ($A=\pi$, series $0$, right side $-\pi$).
  *Lean shape.*
  ```lean
  theorem SFIT.ramanujan_master_theorem {φ : ℂ → ℂ} {δ C P A : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
      (hA : A < π) (hφ : ∀ z : ℂ, -δ < z.re → DifferentiableAt ℂ φ z)
      (hbd : ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|)) :
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {x | x ∈ slitPlane ∧ |x.arg| < π - A} ∧
        (∀ x : ℝ, 0 < x → x < Real.exp (-P) →
          HasSum (fun k : ℕ => φ k * (-(x : ℂ)) ^ k) (F x)) ∧
        ∀ s : ℂ, 0 < s.re → s.re < δ →
          HasMellin (fun x : ℝ => F x) s (π / Complex.sin (π * s) * φ (-s)) := by
    sorry
  ```
  *Present.* lean-codes `ToMathlib.Analysis.SpecialFunctions.RamanujanMaster`:
  `ramanujan_master_theorem` (structure `RamanujanClass` with exactly these hypotheses, open
  half-plane), proved, import closure (5 local modules) sorry-free; it gives the series and
  Mellin claims for the real function `ramanujanFunction φ δ := mellinInv (δ / 2) ...`.
  *Route.* Port; add the holomorphic extension by differentiating the Mellin–Barnes integral
  in $x$ on the sector (the kernel $\pi/\sin\pi s$ supplies $e^{-\pi|\mathrm{Im}\,s|}$ and
  $|x^{-s}|\le|x|^{-\sigma}e^{|\arg x||\mathrm{Im}\,s|}$), then the corollaries.
  *Size.* S (port plus one dominated-differentiation lemma).

* **6.16. Mellin–Poisson summation and exponential sampling.** (i) Let $T>0$, $f$
  continuous on $(0,\infty)$ with `MemMellinSobolev 1 c f`, and
  $\sum_{k\in\mathbb Z}|\mathcal Mf(c+2\pi iTk)|<\infty$. Then
  $\sum_kf(e^{k/T})e^{kc/T}$ converges absolutely and equals
  $T\sum_k\mathcal Mf(c+2\pi iTk)$. (ii) $\mathrm{lin}_c(e^k)=\delta_{k0}$ and
  $\mathcal M_c[\mathrm{lin}_c]=(2\pi)^{-1/2}\mathbf 1_{[-\pi,\pi]}$ in $L^2$ (entry 6.10).
  (iii) If $f\in X_c\cap C(0,\infty)$ and $\mathcal Mf(c+i\tau)=0$ for $|\tau|>\pi T$, then
  for every $x>0$, $f(x)=\sum_kf(e^{k/T})\,\mathrm{lin}_{c/T}(e^{-k}x^T)$ with absolute
  convergence, and $x^c$ times the symmetric partial sums converges uniformly on
  $(0,\infty)$.
  *Lean shape.*
  ```lean
  theorem SFIT.tsum_mellin_poisson {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
      (hf : SFIT.MemMellinSobolev 1 c f) (hfc : ContinuousOn f (Ioi 0))
      (hsum : Summable fun k : ℤ => ‖mellin f (c + 2 * π * T * k * I)‖) :
      Summable (fun k : ℤ => f (Real.exp (k / T)) * Real.exp (k * c / T)) ∧
      ∑' k : ℤ, (f (Real.exp (k / T)) * Real.exp (k * c / T) : ℂ) =
        T * ∑' k : ℤ, mellin f (c + 2 * π * T * k * I) := by
    sorry

  theorem SFIT.hasSum_exponential_sampling {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
      (hf : MellinConvergent f c) (hfc : ContinuousOn f (Ioi 0))
      (hband : ∀ τ : ℝ, π * T < |τ| → mellin f (c + τ * I) = 0) {x : ℝ} (hx : 0 < x) :
      Summable (fun k : ℤ =>
          ‖f (Real.exp (k / T)) * SFIT.mellinSinc (c / T) (Real.exp (-k) * x ^ T)‖) ∧
      HasSum (fun k : ℤ =>
          f (Real.exp (k / T)) * SFIT.mellinSinc (c / T) (Real.exp (-k) * x ^ T)) (f x) := by
    sorry
  ```
  plus the uniform-convergence statement as `TendstoUniformlyOn` over $N\to\infty$ of
  $x^c\sum_{|k|\le N}$ on `Ioi 0`.
  *Present.* Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay` (Poisson under power decay
  of $f$ and $\hat f$) and `mellin_eq_fourier`; no sampling theorem in Mathlib, TauCeti or
  the siblings.
  *Route.* In logarithmic coordinates $G(u)=e^{cu}f(e^u)$: (i) is Poisson summation for
  $G\in W^{1,1}(\mathbb R)$ with $\sum|\hat G(kT)|<\infty$, which needs a Poisson theorem
  beyond Mathlib's decay hypotheses (shared with section 3: periodize $G$, an absolutely
  convergent $W^{1,1}$ periodization whose Fourier coefficients are $\hat G(k)$, then
  Fourier-series convergence by summability of coefficients). (iii) is Shannon sampling for
  $G\in L^1$ with $\hat G$ supported in $[-T/2,T/2]$; absolute convergence from the
  Plancherel–Pólya bound $\sum_k|G(k/T)|\le C\|G\|_1$ for bandlimited $G$; Shannon from
  (i)-type Poisson applied to $\hat G$ periodized. (ii) direct computation with
  `Real.sinc` and 6.10.
  *Size.* L (Poisson in $W^{1,1}$ and Shannon sampling are new theory).

**Not selected.** 6.1 (routine: the missing parts are the norm bound
$|\mathcal Mf(c+i\tau)|\le\|f\|_{X_c}$, its substrip version, convexity of
$\{\sigma:f\in X_\sigma\}$ and the divergence of $\int x^{-1+i\tau}e^{-x}dx$; listed as
foundations), 6.2 (routine: only the norm identity $\|g_\sigma\|_1=\|f\|_{X_\sigma}$ is
missing, a change of variables after TauCeti's `mellinConvergent_iff_integrable_exp_smul`).

## 7. Mellin–Barnes integrals and asymptotics

Mathlib has the complex Gamma function with reflection and beta relations, Stirling's
formula for $n!$, ${}_2F_1$ on the unit disc (`ordinaryHypergeometric`), the regularized
generalized series `Complex.regularizedHGFun`, $J_\nu$, the theta transformation and the
continuation of $\zeta$, and no Mellin–Barnes integral. TauCeti proves Stirling for
`TauCeti.logGamma` on closed sectors and for $\log|\Gamma|$ on vertical strips with
$O(1/|s|)$ remainders, integrability of $\Gamma$ and $\Gamma(s)\Gamma(a-s)$ on vertical
lines, the Mellin–Barnes integrals of $e^{-x}$ and $\Gamma(a)(1+x)^{-a}$ for real $x>0$,
Perron's formula (item 7.4 is covered), Euler's integral for ${}_2F_1$, the residue
`TauCeti.Contour.residue` with a cycle residue theorem, and the framework
`Asymptotics.HasAsymptoticExpansion`. Missing in the libraries: the gamma-ratio and
gamma-product asymptotics on sectors, the convergence theory of Mellin–Barnes integrals,
the Mellin–Barnes integrals for complex $z$ and on loops, Barnes' lemmas, the Barnes
integrals of ${}_2F_1$, ${}_1F_1$ and $U$ with continuation and connection, the Meijer $G$
and Fox $H$ functions and their Mellin transforms, and the Mellin method for asymptotic
expansions. lean-DLMF has proved most of the Barnes and Meijer material on general
deformed contours (`Complex.BarnesContour` in `DLMFMathlib.Analysis.Complex.BarnesContour`,
`DLMF.Hypergeometric.MeijerGParameters` with `meijerGLog`), the Mellin continuation with
residues, contour shifting for inverse Mellin integrals, and Watson's lemma; several of its
modules import files with unrelated admissions (named below), which a port must avoid. The
section needs first a vertical-strip residue theorem in Mellin form (present in lean-DLMF and
lean-codes), a separating-contour structure, and continued hypergeometric functions.

Sources: [mathematical synopsis](SYNOPSIS.md#7-mellinbarnes-integrals-and-asymptotics);
[coverage inventory](STRUCTURE.md#7-mellinbarnes-integrals-and-asymptotics).

**Definitions needed.**

- `SFIT.BarnesContour (left : Fin m → ℂ) (right : Fin n → ℂ)`: a separating contour (vertical
  tails at a baseline, a piecewise $C^1$ central deformation, winding data saying that the
  poles $-\mathrm{left}_i-k$ lie to its left and $\mathrm{right}_j+k$ to its right), with
  `IsIntegrable` and `integral` (lower tail + centre + upper tail). Port of
  `Complex.BarnesContour` (lean-DLMF, clean closure of 123 local modules, built on TauCeti
  winding numbers) together with `Complex.nonempty_barnesContour` (existence when the
  families are disjoint). Junk: `integral` is a sum of Bochner integrals, $0$ on a
  non-integrable tail; every evaluation theorem also asserts `IsIntegrable`.
- `SFIT.MeijerGParameters` (lists $a$, $b$, integers $m\le q$, $n\le p$, validity
  $a_k-b_j\notin\{1,2,\dots\}$), the kernel `SFIT.meijerGKernel P s` (the gamma ratio of
  7.9, reciprocal Gammas written as `(Gamma _)⁻¹` so that it is entire in the denominator
  factors), `SFIT.meijerGLog P w` in the logarithmic variable $w=\log z$ (needed because the
  vertical-line integral converges for $|\arg z|$ up to $(m+n-\frac{p+q}2)\pi$, which may
  exceed $\pi$) and `SFIT.meijerG P z := meijerGLog P (Complex.log z)`. Port of
  `DLMF/GeneralizedHypergeometric/Basic/MeijerG.lean` (clean closure). Convention bridge:
  DLMF 16.17.1 uses $\Gamma(b_j-s)$, $\Gamma(1-a_j+s)$, $z^s$; the synopsis uses
  $\Gamma(b_j+s)$, $\Gamma(1-a_j-s)$, $z^{-s}$; they agree under $s\mapsto-s$. Junk:
  `meijerGLog` is $0$ where no admissible convergent contour exists (choice-free fallback);
  every theorem assumes the convergence region.
- `SFIT.foxHKernel` and `SFIT.foxHLog` likewise, with real weights $\alpha_j,\beta_j>0$;
  `foxH` with all weights $1$ is `meijerG` (bridge lemma). No library or sibling definition.
- `SFIT.regularizedGaussHypergeometric a b c z` on $\mathbb C\setminus[1,\infty)$
  ($={}_2F_1/\Gamma(c)$, entire in $a,b,c$): port of the lean-DLMF definition of the same
  name, with bridge lemmas to Mathlib's `ordinaryHypergeometric` on the unit disc and to
  TauCeti's `Complex.eulerIntegral`. Junk on the cut $[1,\infty)$ (unused).
- `SFIT.kummerU a b z` (Tricomi's $U$): port of `DLMF.Confluent.kummerU`
  (`DLMF/Confluent/Basic/Tricomi.lean`, clean). ${}_1F_1/\Gamma(b)$ is Mathlib's
  `Complex.regularizedHGFun {a} {b} z`.
- `SFIT.besselK` (as in section 6), and $E_1$ as TauCeti's
  `Complex.upperIncompleteGamma 0 z` on the slit plane.

* **7.1. Gamma-function estimates.** Let $0<\delta<\pi$. (i) Multiplicative Stirling:
  $\Gamma(z)/(\sqrt{2\pi}z^{z-1/2}e^{-z})-1=O(|z|^{-1})$ as $|z|\to\infty$,
  $|\arg z|\le\pi-\delta$; and
  $|\Gamma(\sigma+i\tau)|/(\sqrt{2\pi}|\tau|^{\sigma-1/2}e^{-\pi|\tau|/2})-1=O(|\tau|^{-1})$
  uniformly for $\sigma$ in compact sets. (ii) For $a,b\in\mathbb C$,
  $\Gamma(z+a)/(\Gamma(z+b)z^{a-b})-1=O(|z|^{-1})$ in the same sector. (iii) For
  $\alpha_r,\beta_r>0$, $a_r,b_r\in\mathbb C$, put $L(s)=\sum_{r\le p}\log\Gamma(\alpha_rs+a_r)
  -\sum_{r\le q}\log\Gamma(\beta_rs+b_r)$ (TauCeti's holomorphic `logGamma`), $\kappa$, $h$,
  $\vartheta$ as in the synopsis, and
  $A_0=(2\pi)^{(p-q)/2}\prod_r\alpha_r^{a_r-1/2}\prod_r\beta_r^{1/2-b_r}$. Then
  $L(s)=-\kappa s\log s+s(\kappa+\log h)+(\vartheta-\frac12)\log s+\log A_0+O(|s|^{-1})$ on
  $|\arg s|\le\pi-\delta$, and the remainder has an asymptotic expansion in powers of
  $s^{-1}$ (coefficients from Bernoulli polynomials). (The explicit $A_0$ was computed by
  summing shifted Stirling formulas; checked on $\Gamma(s)$, $\Gamma(2s)$, $1/\Gamma(s)$.)
  *Lean shape.*
  ```lean
  theorem SFIT.isBigO_Gamma_add_div_Gamma_add_sub_one {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
      (a b : ℂ) :
      (fun z : ℂ => Gamma (z + a) / (Gamma (z + b) * z ^ (a - b)) - 1)
        =O[cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ π - δ}] fun z => ‖z‖⁻¹ := by
    sorry

  theorem SFIT.isBigO_sum_logGamma_sub {p q : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
      (α : Fin p → ℝ) (hα : ∀ r, 0 < α r) (a : Fin p → ℂ)
      (β : Fin q → ℝ) (hβ : ∀ r, 0 < β r) (b : Fin q → ℂ) :
      (fun s : ℂ => (∑ r, TauCeti.logGamma (α r * s + a r) -
          ∑ r, TauCeti.logGamma (β r * s + b r)) -
        (-(SFIT.gammaKappa α β) * s * Complex.log s +
          s * (SFIT.gammaKappa α β + Real.log (SFIT.gammaH α β)) +
          (SFIT.gammaTheta a b - 1 / 2) * Complex.log s + SFIT.gammaLogA₀ α a β b))
        =O[cobounded ℂ ⊓ 𝓟 {s | |s.arg| ≤ π - δ}] fun s => ‖s‖⁻¹ := by
    sorry
  ```
  where `gammaKappa`, `gammaH`, `gammaTheta`, `gammaLogA₀` are the explicit constants (small
  `def`s with `_def` lemmas). No junk: eventually in the sector every argument
  $\alpha_rs+a_r$ lies in the slit plane, where `logGamma` is the holomorphic logarithm.
  *Present.* TauCeti's `norm_logGamma_sub_stirling_le`, `isBigO_logGamma_sub_stirling`,
  `isBigO_log_norm_Gamma_vertical_strip_sub` (logarithmic forms; (i) is their
  exponentiation). Proved in lean-DLMF: `DLMF.Gamma.Gamma_ratio_expansion`
  (`DLMF.Gamma.Asymptotics.ShiftedStirling`, all orders, positive real ray only; clean),
  `scaledGamma_sector_expansion` and `logGamma_stirling_sector` (all orders on sectors; own
  proofs sorry-free, closure of `DLMF.Gamma.Asymptotics.SectorStirling` contains unrelated
  admissions in `DLMF.Hypergeometric.Asymptotics` and
  `DLMF.IncompleteGamma.UniformCoefficients`), `norm_Gamma_imag_large` (fixed $\sigma$).
  *Route.* Shifted Stirling: $\log\Gamma(w+a)-\log\Gamma(w)=a\log w+O(|w|^{-1})$ on the
  sector from TauCeti's bound at $w$ and $w+a$ and $\log(w+a)=\log w+a/w+O(|w|^{-2})$; (ii)
  by exponentiating the difference of two shifted formulas; (iii) by summing shifted
  Stirling with $w=\alpha_rs$ and $\log(\alpha_rs)=\log\alpha_r+\log s$ (valid on the
  sector), the full expansion from the sibling's all-order sector Stirling. Uniformity in
  $\sigma$ for the vertical form is TauCeti's strip statement.
  *Size.* M (careful branch bookkeeping; no new analysis).

* **7.2. Convergence of Mellin–Barnes integrals.** With $g$ as in the synopsis
  ($\alpha_r,\beta_r>0$) and
  $\Delta=\sum_{r\le n}\alpha_r+\sum_{r\le m}\beta_r-\sum_{r>n}\alpha_r-\sum_{r>m}\beta_r>0$:
  (i) on every vertical line $\mathrm{Re}\,s=c$ containing no pole of $g$, and every
  $w\in\mathbb C$ with $|\mathrm{Im}\,w|<\frac\pi2\Delta$ (so $z=e^w$), the integrand
  $g(c+i\tau)e^{(c+i\tau)w}$ is absolutely integrable, with the bound
  $|g(c+i\tau)|\le C(1+|\tau|)^Ke^{-\frac\pi2\Delta|\tau|}$; (ii) loop from $+\infty$: the
  residue series of $g(s)z^s$ at the poles of the $\Gamma(b_r-\beta_rs)$, $r\le m$,
  converges absolutely and the loop integral converges for all $z\ne0$ when $\kappa>0$, and
  for $0<|z|<h^{-1}$ when $\kappa=0$, where $\kappa=\sum_{r\le q}\beta_r-\sum_{r\le p}\alpha_r$
  and $h=\prod_{r\le p}\alpha_r^{\alpha_r}\prod_{r\le q}\beta_r^{-\beta_r}$ (see the
  corrections file: the synopsis says only "as in item 7.1").
  *Lean shape.*
  ```lean
  theorem SFIT.exists_norm_foxHKernel_vertical_le (P : SFIT.FoxHParameters) {c : ℝ}
      (hc : SFIT.FoxHParameters.LineAvoidsPoles P c) :
      ∃ C K, ∀ τ : ℝ, ‖SFIT.foxHKernel P (c + τ * I)‖ ≤
        C * (1 + |τ|) ^ K * Real.exp (-(π / 2) * P.delta * |τ|) := by
    sorry

  theorem SFIT.integrable_foxHKernel_mul_cexp (P : SFIT.FoxHParameters) {c : ℝ}
      (hc : SFIT.FoxHParameters.LineAvoidsPoles P c) (hΔ : 0 < P.delta) {w : ℂ}
      (hw : |w.im| < π / 2 * P.delta) :
      Integrable fun τ : ℝ => SFIT.foxHKernel P (c + τ * I) * cexp (-((c + τ * I) * w)) := by
    sorry
  ```
  (`LineAvoidsPoles P c`: no pole of a numerator Gamma factor lies on the line; reciprocal
  Gammas are entire, so no condition on them), and the loop statement as absolute
  summability of the residue
  series plus equality with the loop integral on `SFIT.MeijerGContour`-style loops.
  *Present.* TauCeti's `Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow`,
  `verticalIntegrable_Gamma`, `verticalIntegrable_Gamma_mul_Gamma_sub` ($z>0$, two
  integrands). lean-DLMF: `DLMF.Hypergeometric.meijerG_converges_of_region` (all three
  contour kinds for Meijer $G$, i.e. all weights $1$; own proof sorry-free, closure contains
  the unrelated admissions in `DLMF.Hypergeometric.Asymptotics`,
  `DLMF.IncompleteGamma.UniformAsymptotics`, `DLMF.IncompleteGamma.UniformCoefficients`,
  `DLMF.OrthogonalPolynomials.Topics`), `DLMF.Gamma.exists_norm_Gamma_le_strip_of_separated`
  (`DLMF.Gamma.VerticalStrips`, clean).
  *Route.* (i) from the uniform vertical Stirling (7.1 (i), TauCeti strip form) applied to
  each factor $\Gamma(\text{const}\pm\alpha(c+i\tau))$, giving $e^{-\frac\pi2\alpha|\tau|}$
  per numerator factor and $e^{+\frac\pi2\alpha|\tau|}$ per denominator factor, times
  $|e^{(c+i\tau)w}|=e^{c\,\mathrm{Re}\,w-\tau\,\mathrm{Im}\,w}$. (ii) by reflection
  $\Gamma(b-\beta s)=\pi/(\sin(\pi(b-\beta s))\Gamma(1-b+\beta s))$ and 7.1 (iii) along
  the positive axis: the residues behave like $(h|z|)^{k}k^{-\kappa k}$ times powers, giving
  the ratio test; the loop integral by deforming to the residue series with circles between
  poles (Stirling bounds on circles, `MellinBarnesSeries.hasSum` in
  `DLMFMathlib.Analysis.Complex.MellinBarnesSeries`, clean).
  *Size.* M (depends on 7.1).

* **7.3. Basic Mellin–Barnes integrals.** On vertical lines $\mathrm{Re}\,s=c$: (i)
  $e^{-z}=\frac1{2\pi}\int\Gamma(c+i\tau)z^{-c-i\tau}d\tau$ for $c>0$, $\mathrm{Re}\,z>0$;
  (ii) $\Gamma(a)(1+z)^{-a}=\frac1{2\pi}\int\Gamma(s)\Gamma(a-s)z^{-s}d\tau$ for
  $0<c<\mathrm{Re}\,a$, $z$ in the slit plane; (iii)
  $\frac1{2\pi}\int\Gamma(s+a)\Gamma(b-s)z^{-s}d\tau=\Gamma(a+b)z^a(1+z)^{-a-b}$ for
  $-\mathrm{Re}\,a<c<\mathrm{Re}\,b$, $z$ in the slit plane; (iv)
  $\frac1{2\pi}\int\Gamma(s+a)\Gamma(s+b)z^{-s}d\tau=2z^{(a+b)/2}K_{a-b}(2\sqrt z)$ for
  $c>\max(-\mathrm{Re}\,a,-\mathrm{Re}\,b)$, $z$ in the slit plane (principal powers
  throughout; all right sides are holomorphic there). The loop form of (i) for all $z\ne0$ is
  the example $G^{1,0}_{0,1}$ of entry 7.9.
  *Lean shape.*
  ```lean
  theorem SFIT.integral_Gamma_add_mul_Gamma_sub_mul_cpow {a b : ℂ} {c : ℝ}
      (ha : -a.re < c) (hb : c < b.re) {z : ℂ} (hz : z ∈ slitPlane) :
      (2 * π)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I + a) * Gamma (b - (c + τ * I)) *
          z ^ (-(c + τ * I)) = Gamma (a + b) * z ^ a * (1 + z) ^ (-(a + b)) := by
    sorry

  theorem SFIT.integral_Gamma_add_mul_Gamma_add_mul_cpow {a b : ℂ} {c : ℝ}
      (ha : -a.re < c) (hb : -b.re < c) {z : ℂ} (hz : z ∈ slitPlane) :
      (2 * π)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I + a) * Gamma (c + τ * I + b) *
          z ^ (-(c + τ * I)) =
        2 * z ^ ((a + b) / 2) * SFIT.besselK (a - b) (2 * z ^ (1 / 2 : ℂ)) := by
    sorry
  ```
  *Present.* TauCeti's `Complex.mellinInv_Gamma`, `Complex.mellinInv_Gamma_mul_Gamma_sub`
  (real $z>0$). Proved in lean-DLMF: `DLMF.Gamma.integral_Gamma_mul_cpow_neg`
  ((i) for complex $\mathrm{Re}\,w>0$; `DLMF.Gamma.Integrals.ExponentialMellin`, clean),
  `DLMF.Gamma.mellin_barnes_beta` ((iii) for real $x>0$; clean),
  `DLMF.Gamma.Gamma_mul_one_sub_cpow_neg_barnesContour` ((ii) on any Barnes contour for
  $-z$ in the slit plane; own proof sorry-free, closure of `DLMF.Gamma.BarnesContours`
  contains the unrelated admissions listed in 7.2), `besselK_mellin` with Mathlib's
  `mellinInv_mellin_eq` ((iv) for real $z>0$).
  *Route.* Real $z>0$ from the sibling forward transforms and Mathlib inversion; complex $z$
  by analytic continuation in $z$: the integrals are holomorphic on the slit plane
  (dominated differentiation with the 7.2 bound $e^{-\pi|\tau|}$ against
  $|z^{-s}|\le|z|^{-c}e^{|\arg z||\tau|}$; lean-DLMF's `differentiableOn_integral_mul_cpow`
  does this for $\mathrm{Re}\,w>0$), and the identity theorem extends from $(0,\infty)$.
  (iv) needs `SFIT.besselK` holomorphic on $\mathrm{Re}\,z>0$.
  *Size.* S (ports plus one continuation lemma used four times).

* **7.5. Barnes' first lemma.** [Family: 7.5, 7.6.] (i) If none of $a+c,a+d,b+c,b+d$ is a
  non-positive integer, then for every separating contour $C$ for the left families
  $a,b$ and right families $c,d$, the integrand
  $\Gamma(a+s)\Gamma(b+s)\Gamma(c-s)\Gamma(d-s)$ is integrable on $C$ and
  $\frac1{2\pi i}\int_C=\Gamma(a+c)\Gamma(a+d)\Gamma(b+c)\Gamma(b+d)/\Gamma(a+b+c+d)$ (when
  $a+b+c+d$ is a non-positive integer both sides are $0$; Lean's `x / 0 = 0` agrees). (ii)
  Barnes' second lemma, $e=a+b+c+d$, none of $a,b,c,a+d,b+d,c+d$ a non-positive integer, on
  a contour separating the poles of $\Gamma(a+s)\Gamma(b+s)\Gamma(c+s)$ from those of
  $\Gamma(d-s)\Gamma(-s)$, with the value of the synopsis.
  *Lean shape.*
  ```lean
  theorem SFIT.barnes_first_lemma {a b c d : ℂ} (C : SFIT.BarnesContour ![a, b] ![c, d]) :
      C.IsIntegrable (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) ∧
      C.integral (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) /
          (2 * π * I) =
        Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) / Gamma (a + b + c + d) := by
    sorry

  theorem SFIT.barnes_second_lemma {a b c d : ℂ}
      (C : SFIT.BarnesContour ![a, b, c] ![d, 0]) :
      let H := fun s : ℂ => Gamma (a + s) * Gamma (b + s) * Gamma (c + s) * Gamma (d - s) *
        Gamma (-s) / Gamma (a + b + c + d + s)
      C.IsIntegrable H ∧ C.integral H / (2 * π * I) =
        Gamma a * Gamma b * Gamma c * Gamma (a + d) * Gamma (b + d) * Gamma (c + d) /
          (Gamma (b + c + d) * Gamma (a + c + d) * Gamma (a + b + d)) := by
    sorry
  ```
  (the non-positive-integer hypotheses are exactly `SFIT.BarnesContour.nonempty`, so they
  appear in the existence lemma, not here).
  *Present.* lean-DLMF, proved: `DLMF.Gamma.mellin_barnes_four` (straight line, all real
  parts positive; `DLMF.Gamma.Integrals.BarnesIntegrals`, clean, 35 local modules),
  `DLMF.Gamma.BarnesFirst.integral_kernel_div_eq` and `isIntegrable_kernel`
  (`DLMF.Gamma.BarnesContours.FirstLemmaTools`, clean, 239 local modules; re-exported as
  `barnes_first_lemma_contour`), `DLMF.Gamma.BarnesSecond.evaluation` (the five-parameter
  form, which gives (ii) at $e_{\mathrm{DLMF}}=0$; own proof sorry-free; closure contains
  the admissions `barnes_very_well_poised_seven` and `barnes_balanced_nine` in
  `DLMF.Gamma.Integrals.BarnesSummations`, which it imports but does not use).
  *Route.* Port. A cheap first step is the straight-line form (`mellin_barnes_four`, via
  Parseval 6.9 applied to the pairs of 7.3 (iii)); the contour form needs the
  `BarnesContour` port and the shift-by-one recurrence of the sibling proof. For (ii) the
  sibling evaluation must be re-imported without `BarnesSummations`.
  *Size.* M (port of contour infrastructure; the analytic proofs exist).

* **7.7. Barnes integral for the Gauss function.** [Family: 7.7, 7.8.] (i) For $a,b$ not
  non-positive integers and $-z$ in the slit plane, on every separating contour,
  $\Gamma(a)\Gamma(b)\,{}_2\tilde F_1(a,b;c;z)=\frac1{2\pi i}\int_C\Gamma(a+s)\Gamma(b+s)
  \Gamma(-s)\Gamma(c+s)^{-1}(-z)^sds$, where ${}_2\tilde F_1=F/\Gamma(c)$ is the continuation
  to $\mathbb C\setminus[1,\infty)$; the integral is holomorphic in $z$ off $[0,\infty)$.
  (ii) For $a-b\notin\mathbb Z$ and $|\arg(-z)|<\pi$, the connection formula at
  $z^{-1}$ of the synopsis (regularized form, valid also for $c$ a non-positive integer).
  (iii) For $a$ not a non-positive integer and $\mathrm{Re}\,z<0$,
  $\Gamma(a)\,{}_1\tilde F_1(a;b;z)=\frac1{2\pi i}\int_C\Gamma(-s)\Gamma(a+s)\Gamma(b+s)^{-1}
  (-z)^sds$, and as $|z|\to\infty$ in $|\arg(-z)|\le\frac\pi2-\delta$,
  ${}_1\tilde F_1(a;b;z)=\Gamma(b-a)^{-1}(-z)^{-a}\sum_{k<N}\frac{(a)_k(1+a-b)_k}{k!}(-z)^{-k}+
  O(|z|^{-\mathrm{Re}\,a-N})$. (iv) For $a$, $1+a-b$ not non-positive integers and
  $|\arg z|<\frac{3\pi}2$ (logarithmic variable),
  $\Gamma(a)\Gamma(1+a-b)z^aU(a;b;z)=\frac1{2\pi i}\int\Gamma(-s)\Gamma(a+s)\Gamma(1+a-b+s)
  z^{-s}ds$, and $U(a;b;z)=z^{-a}\sum_{k<N}\frac{(a)_k(1+a-b)_k}{k!}(-z)^{-k}+
  O(|z|^{-\mathrm{Re}\,a-N})$ on closed subsectors. (v) The loop form for ${}_1F_1$ for all
  $z\ne0$.
  *Lean shape.*
  ```lean
  theorem SFIT.regularizedGaussHypergeometric_eq_barnesContour {a b c z : ℂ}
      (C : SFIT.BarnesContour ![a, b] ![0]) (hz : -z ∈ slitPlane) :
      C.IsIntegrable (SFIT.gaussBarnesIntegrand a b c z) ∧
      SFIT.regularizedGaussHypergeometric a b c z =
        C.integral (SFIT.gaussBarnesIntegrand a b c z) / (2 * π * I * Gamma a * Gamma b) := by
    sorry

  theorem SFIT.hasSum_gaussHypergeometric_connection {a b c z : ℂ}
      (hab : ∀ k : ℤ, a - b ≠ k) (hz : -z ∈ slitPlane) :
      SFIT.regularizedGaussHypergeometric a b c z =
        Gamma (b - a) / (Gamma b * Gamma (c - a)) * (-z) ^ (-a) *
            SFIT.regularizedGaussHypergeometric a (1 + a - c) (1 + a - b) z⁻¹ *
              Gamma (1 + a - b) +
          Gamma (a - b) / (Gamma a * Gamma (c - b)) * (-z) ^ (-b) *
            SFIT.regularizedGaussHypergeometric b (1 + b - c) (1 + b - a) z⁻¹ *
              Gamma (1 + b - a) := by
    sorry

  theorem SFIT.kummerU_eq_integral_barnes {a b : ℂ} {c : ℝ} (ha : 0 < a.re + c)
      (hab : 0 < (1 + a - b).re + c) (hc : c < 0) {z : ℂ} (hz : 0 < z.re) :
      Gamma a * Gamma (1 + a - b) * z ^ a * SFIT.kummerU a b z =
        (2 * π)⁻¹ * ∫ τ : ℝ, Gamma (-(c + τ * I)) * Gamma (a + c + τ * I) *
          Gamma (1 + a - b + c + τ * I) * z ^ (-(c + τ * I)) := by
    sorry
  ```
  (then continued to $|\arg z|<\frac{3\pi}2$ in the logarithmic variable).
  *Present.* Mathlib's `ordinaryHypergeometric` (disc), `Complex.regularizedHGFun`; TauCeti's
  `Complex.eulerIntegral`. lean-DLMF, own proofs sorry-free:
  `DLMF.Hypergeometric.regularizedGaussHypergeometric_eq_barnesContour` and
  `hasSum_barnesContour_right_residues` (`DLMF.Hypergeometric.BarnesContours`),
  `hasSum_leftResidueCoefficient` (the connection formula as a residue series, for
  $|z|>1$; `DLMF.Hypergeometric.BarnesLeftResidues`) — closures contain the unrelated
  admissions listed in 7.2; `DLMF.Confluent.regularizedHGFun_eq_kummerBarnesContour`
  ($\mathrm{Re}\,z<0$, any contour), `regularized_barnes_integral`, `kummerU_barnes`
  ($x>0$), `kummerU_barnes_exp` (clean closures in
  `DLMF.Confluent.IntegralRepresentations.Barnes*`), `kummerU_poincare` and
  `regularizedHGFun_poincare_sector` (real ray and upper sectors;
  `DLMF.Confluent.Asymptotics.LargeArgument`, closure contains
  `DLMF.Hypergeometric.Asymptotics`).
  *Route.* Port the definitions and the contour evaluations (residue sums to the right via
  `MellinBarnesSeries`). The connection formula on all of $|\arg(-z)|<\pi$: the left
  residue sum gives it for $|z|>1$; both sides are holomorphic on the cut plane, so the
  identity theorem extends it. The expansions: shift the vertical line to the left across
  $N$ poles (DLMFMathlib's `mellinInv_eq_sum_residue_add_of_iSup_norm`), and bound the
  remaining integral by $|z|^{-\mathrm{Re}\,a-N-\varepsilon}$ uniformly on the closed
  sector using 7.2 (i).
  *Size.* M (ports plus the sector-uniform remainder bound).

* **7.9. Meijer's $G$-function.** [Family: 7.9, 7.11.] For valid parameters: (i) the
  three contour integrals of the synopsis (vertical line with $p+q<2(m+n)$ and
  $|\arg z|<(m+n-\frac{p+q}2)\pi$; loop from $-\infty$ for $p<q$, or $p=q\ge1$ and $|z|<1$;
  loop from $+\infty$ for $p>q$, or $p=q\ge1$ and $|z|>1$) converge absolutely, are
  independent of the admissible contour, and agree where two apply; (ii) if the
  $b_j$, $j\le m$, are pairwise incongruent mod $\mathbb Z$ and $p<q$, or $p=q$ and
  $|z|<1$, the residue-sum formula of the synopsis holds with ${}_pF_{q-1}$ (regularized
  form avoids the junk at non-positive lower parameters); (iii) $G^{1,0}_{0,1}(z\,|\,0)=e^{-z}$
  for $z\ne0$, $G^{1,1}_{1,1}(z\,|\,{1-a\atop0})=\Gamma(a)(1+z)^{-a}$ on the slit plane,
  $G^{1,0}_{0,2}(z^2/4\,|\,\nu/2,-\nu/2)=J_\nu(z)$ for $z>0$; (iv) Fox $H$: for
  $\alpha_j,\beta_j>0$ and $\Delta>0$ the vertical-line integral converges absolutely for
  $|\arg z|<\frac\pi2\Delta$, and with all weights $1$ it is $G^{m,n}_{p,q}$.
  *Lean shape.*
  ```lean
  theorem SFIT.meijerGLog_eq_of_contours {P : SFIT.MeijerGParameters} (hP : P.Valid)
      {L M : SFIT.MeijerGContour} (hL : L.Admissible P) (hM : M.Admissible P) {w : ℂ}
      (hwL : SFIT.MeijerGContourRegion P L.kind w) (hwM : SFIT.MeijerGContourRegion P M.kind w) :
      L.integral (SFIT.meijerGKernelLog P w) = M.integral (SFIT.meijerGKernelLog P w) := by
    sorry

  theorem SFIT.meijerGLog_eq_sum_residues {P : SFIT.MeijerGParameters} (hP : P.Valid)
      (hs : P.SimpleBottom) {w : ℂ} (hw : SFIT.MeijerResidueRegion P w) :
      SFIT.meijerGLog P w = ∑ k ∈ Finset.range P.m, SFIT.meijerResidueCoeff P k w *
        Complex.regularizedHGFun (SFIT.meijerResidueUpper P k) (SFIT.meijerResidueLower P k)
          (SFIT.meijerParity P * cexp w) := by
    sorry

  theorem SFIT.meijerG_besselJ {ν : ℂ} {x : ℝ} (hx : 0 < x) :
      SFIT.meijerG ⟨[], [ν / 2, -ν / 2], 1, 0⟩ ((x : ℂ) ^ 2 / 4) = Complex.besselJ ν x := by
    sorry
  ```
  (`Complex.besselJ ν x` is Mathlib's $J_\nu$; the residue lower parameters are made
  regularized so that `regularizedHGFun` times the Gamma product replaces ${}_pF_{q-1}$).
  *Present.* lean-DLMF, own proofs sorry-free: `meijerG_contour_exists`,
  `meijerG_converges_of_region`, `analyticOnNhd_meijerGLog`
  (`DLMF.GeneralizedHypergeometric.MeijerG`), `meijerGContour_integral_eq`
  (`MeijerGContourAgreement`), `meijerG_ordinary_residue_expansion` (16.17.2;
  `MeijerGRelations`), `generalizedHypergeometric_meijerG`; closures contain the unrelated
  admissions listed in 7.2 (and, for `MeijerGRelations`, also in
  `DLMF.GeneralizedHypergeometric.AnalyticProperties` and `DLMF.Confluent.Zeros.ComplexZeros`).
  No Fox $H$ anywhere.
  *Route.* Port the definitions (clean `Basic.MeijerG`) and the contour-agreement and
  residue theorems, pruning imports to avoid the admitted modules. Examples: the residue
  formula with $m=1$ gives ${}_0F_0$, ${}_1F_0$, ${}_0F_1$, then Mathlib's
  `Complex.besselJ` definition through ${}_0\tilde F_1$ for $J_\nu$. Fox $H$: new
  definitions on the vertical line only (loops are not needed for the selected claims), the
  convergence from 7.2 (i), and the bridge `foxH_one_eq_meijerG` by unfolding.
  *Size.* L (large port of contour infrastructure; Fox $H$ itself is S on top of 7.2).

* **7.10. Mellin transform of the $G$-function.** [Also the last claim of 7.11.] Let $P$ be
  valid with $2(m+n)>p+q$, let $w_0\in\mathbb C$ with
  $|\mathrm{Im}\,w_0|<(m+n-\frac{p+q}2)\pi$ ($\omega=e^{w_0}$), and
  $-\min_{j\le m}\mathrm{Re}\,b_j<\mathrm{Re}\,s<1-\max_{k\le n}\mathrm{Re}\,a_k$. Then
  $x\mapsto G(\omega x)$ (that is, $x\mapsto\mathrm{meijerGLog}(w_0+\log x)$) lies in
  $X_{\mathrm{Re}\,s}$ and its Mellin transform at $s$ is $e^{-sw_0}$ times the gamma ratio
  of 7.9. The same holds for $H$ with $\Delta>0$, $|\mathrm{Im}\,w_0|<\frac\pi2\Delta$ and
  the strip $-\min_{j\le m}\mathrm{Re}\,b_j/\beta_j<\mathrm{Re}\,s<
  \min_{k\le n}(1-\mathrm{Re}\,a_k)/\alpha_k$. Consequence: the Mellin convolution and the
  product-kernel integral of two such $G$-functions is a $G$-function with concatenated
  parameters. (The balanced case $2(m+n)=p+q$ is left out: the synopsis does not state its
  extra conditions.)
  *Lean shape.*
  ```lean
  theorem SFIT.hasMellin_meijerGLog {P : SFIT.MeijerGParameters} (hP : P.Valid)
      (hmn : P.p + P.q < 2 * (P.m + P.n)) {w₀ : ℂ}
      (hw₀ : |w₀.im| < ((P.m + P.n : ℝ) - (P.p + P.q : ℝ) / 2) * π) {s : ℂ}
      (hs₁ : ∀ b ∈ P.b.take P.m, -b.re < s.re) (hs₂ : ∀ a ∈ P.a.take P.n, s.re < 1 - a.re) :
      HasMellin (fun x : ℝ => SFIT.meijerGLog P (w₀ + Real.log x)) s
        (cexp (-s * w₀) * SFIT.meijerGKernel P s) := by
    sorry
  ```
  *Present.* Nothing in the libraries or siblings (no Mellin statement in
  `DLMF/GeneralizedHypergeometric`).
  *Route.* In the strip a straight separating line exists, so $G(\omega x)$ is
  `mellinInv c` of $e^{-sw_0}\times$kernel (bridge from the contour definition); the kernel
  is holomorphic on the strip and decays like $e^{-(\frac\pi2\Delta-|\mathrm{Im}\,w_0|)|\tau|}$
  uniformly (7.2 (i)), so entry 6.6 (v) (`SFIT.hasMellin_mellinInv`) gives the claim. The
  convolution consequence: TauCeti's `hasMellin_integral_mul_comp_mul` plus uniqueness
  (6.6 (iv)) and the kernel product identity.
  *Size.* M (depends on 6.6, 7.2, 7.9).

* **7.12. Singular expansion and analytic continuation.** Let $f$ be locally integrable
  on $(0,\infty)$, $f(x)=O(x^{-b'})$ at $\infty$ for every $b'<b$, and
  $f(x)\sim\sum_kA_kx^{a_k}(\log x)^{n_k}$ as $x\to0^+$ in the sense of
  `HasAsymptoticExpansion` along a scale with $\mathrm{Re}\,a_k$ non-decreasing to $\infty$
  (terms with equal $a_k$ ordered by decreasing $n_k$). Then $\mathcal Mf$ continues
  meromorphically to $\mathrm{Re}\,s<b$, holomorphic off $\{-a_k\}$, and the principal part
  at $-a$ is $\sum_{a_k=a}A_k(-1)^{n_k}n_k!\,(s+a)^{-n_k-1}$ (simple poles with residue
  $A_k$ when all $n_k=0$). The mirror statement at $\infty$ (poles at $b_k$, residues
  $-B_k$). If $f(x)=O(x^N)$ at $0^+$ for every $N$ (in particular
  $f\sim e^{-dx^{-\mu}}\sum A_kx^{a_k}$ with $\mathrm{Re}\,d>0$), $\mathcal Mf$ is holomorphic
  on $\mathrm{Re}\,s<b$. If $f(x)\sim e^{-dx^{-\mu}}\sum_kA_kx^{a_k}$ with
  $\mathrm{Re}\,d=0\ne\mathrm{Im}\,d$, $\mu>0$, the continuation to the left is holomorphic
  and $\mathcal Mf(\sigma+i\tau)=O(|\tau|^{(a-\sigma)/\mu-1/2})$, $a=-\mathrm{Re}\,a_0$.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_meromorphic_mellin_continuation {f : ℝ → ℂ} {A a : ℕ → ℂ}
      {n : ℕ → ℕ} {b : ℝ} (hfc : LocallyIntegrableOn f (Ioi 0))
      (ha : Monotone fun k => (a k).re) (hainf : Tendsto (fun k => (a k).re) atTop atTop)
      (hf : HasAsymptoticExpansion (𝓝[>] 0)
        (fun k (x : ℝ) => (x : ℂ) ^ a k * (Real.log x : ℂ) ^ n k) A f)
      (hb : ∀ b' < b, f =O[atTop] fun x => x ^ (-b')) :
      ∃ G : ℂ → ℂ, MeromorphicOn G {s | s.re < b} ∧
        (∀ s : ℂ, -(a 0).re < s.re → s.re < b → G s = mellin f s) ∧
        (∀ s : ℂ, s.re < b → (∀ k, s ≠ -a k) → DifferentiableAt ℂ G s) ∧
        ∀ N : ℕ, ∀ s : ℂ, s.re < b → -(a N).re < s.re → (∀ k < N, s ≠ -a k) →
          G s = mellin (fun x => Set.indicator (Ioc 0 1) (fun x =>
                f x - ∑ k ∈ Finset.range N, A k * (x : ℂ) ^ a k * (Real.log x : ℂ) ^ n k) x) s +
            ∑ k ∈ Finset.range N, A k * (-1) ^ n k * (n k)! / (s + a k) ^ (n k + 1) +
            mellin (Set.indicator (Ioi 1) f) s := by
    sorry
  ```
  (the last clause gives the principal parts explicitly; it is how lean-DLMF's
  `mellinContinuationAtZero` is defined); and
  `SFIT.isBigO_mellin_vertical_of_oscillatory_zero` for the last claim.
  *Present.* lean-DLMF, proved with clean closures
  (`DLMF.AsymptoticApproximations.Mellin.Transforms`, `.ContinuationResidues`):
  `mellinContinuationAtZero`/`AtTop`, `exists_meromorphic_mellinContinuationAtZero`,
  `exists_meromorphic_mellinContinuationAtTop`, `residue_mellinContinuationAtZero` (=
  $A_k$), `residue_mellinContinuationAtTop` (= $-B_k$) for strictly increasing real parts
  and no logarithms; `exists_entire_oscillatoryMellinContinuationAtTop` (oscillatory case
  at $\infty$, continuation only).
  *Route.* Port; add the logarithmic terms (the explicit integral
  $\int_0^1x^{s+a-1}(\log x)^ndx=(-1)^nn!(s+a)^{-n-1}$) and non-strict ordering; the
  oscillatory case at $0$ from the sibling's case at $\infty$ via `mellin_comp_inv`; the
  growth bound by one integration by parts to reach absolute convergence plus a
  stationary-phase estimate of $\int_0^1x^{s-1}e^{-dx^{-\mu}}x^{a_k}dx$ (substitute
  $y=x^{-\mu}$: an incomplete Gamma integral with oscillating exponent, whose size
  $|\tau|^{(a-\sigma)/\mu-1/2}$ comes from the saddle at $y\asymp|\tau|$).
  *Size.* M (port plus the stationary-phase bound).

* **7.13. Asymptotic expansion from the poles of the transform.** Let $F$ be holomorphic on
  the closed strip $c\le\mathrm{Re}\,s\le\beta$ except at finitely many poles
  $\lambda\in P$ with $c<\mathrm{Re}\,\lambda<\beta$ (meromorphic there),
  $F(\sigma+i\tau)\to0$ as $|\tau|\to\infty$ uniformly in $\sigma\in[c,\beta]$,
  $F(c+i\cdot)\in L^1$, and the truncated inversion integrals on $\mathrm{Re}\,s=\beta$
  converge uniformly for $x\ge X$. Then, with $f=\mathrm{mellinInv}\,c\,F$,
  $f(x)+\sum_{\lambda\in P}\mathrm{Res}_{s=\lambda}(F(s)x^{-s})=O(x^{-\beta})$ as
  $x\to\infty$; each residue is $x^{-\lambda}$ times a polynomial in $\log x$ of degree less
  than the order of the pole. Mirror statement at $0^+$ with poles in a left strip and plus
  signs. If $F$ has no poles to the right and the hypotheses hold on lines arbitrarily far
  right, $f=O(x^{-\beta})$ for every $\beta$.
  *Lean shape.*
  ```lean
  theorem SFIT.isBigO_mellinInv_add_sum_residue {F : ℂ → ℂ} {c β X : ℝ} (hcβ : c < β)
      (hX : 0 < X) (P : Finset ℂ) (hP : ∀ p ∈ P, c < p.re ∧ p.re < β)
      (hF : DifferentiableOn ℂ F ({s | c ≤ s.re ∧ s.re ≤ β} \ ↑P))
      (hm : ∀ p ∈ P, MeromorphicAt F p)
      (hdecay : TendstoUniformlyOn (fun (τ σ : ℝ) => F (σ + τ * I)) 0 (cocompact ℝ) (Icc c β))
      (hc : VerticalIntegrable F c)
      (hβ : ∃ L : ℝ → ℂ, TendstoUniformlyOn (fun (T x : ℝ) => ∫ τ in -T..T,
        (x : ℂ) ^ (-(τ * I)) * F (β + τ * I)) L atTop (Ici X)) :
      (fun x : ℝ => mellinInv c F x +
          ∑ p ∈ P, TauCeti.Contour.residue (fun s => (x : ℂ) ^ (-s) * F s) p)
        =O[atTop] fun x => x ^ (-β) := by
    sorry

  theorem SFIT.Mellin.residue_cpow_neg_mul_eq {F : ℂ → ℂ} {p : ℂ} (hF : MeromorphicAt F p)
      (hp : meromorphicOrderAt F p < 0) :
      ∃ Q : Polynomial ℂ, Q.natDegree < (-(meromorphicOrderAt F p).untop₀).toNat ∧
        ∀ x : ℝ, 0 < x → TauCeti.Contour.residue (fun s => (x : ℂ) ^ (-s) * F s) p =
          (x : ℂ) ^ (-p) * Q.eval (Real.log x : ℂ) := by
    sorry
  ```
  *Present.* lean-DLMF, proved, clean closures: `mellinInv_eq_sum_residue_add` and
  `mellinInv_eq_sum_residue_add_of_iSup_norm` (`DLMFMathlib.Analysis.Complex.VerticalResidues`,
  with TauCeti residues), `DLMF.AsymptoticApproximations.mellinInv_shift`,
  `mellinInv_isLittleO`, `mellinInv_add_residues_isLittleO`, `norm_mellinInv_le`
  (`.Mellin.Convolution`, `.Mellin.SmallParameter`). These assume absolute integrability on
  the far line.
  *Route.* Port the residue shift; for the uniform-improper hypothesis, shift between
  $c$ and $\beta$ on truncated rectangles (horizontal sides vanish by `hdecay`) and pass to
  the limit with the uniform convergence, which also bounds the far-line integral times
  $x^{\beta}$ on $x\ge X$. The residue structure lemma from the Laurent expansion
  ($x^{-s}=x^{-p}\sum_j(-\log x)^j(s-p)^j/j!$). The "no poles" corollary by iteration.
  *Size.* M (port plus the improper-line variant).

* **7.14. Harmonic sums.** (The identity $\mathcal Mg=\Lambda\mathcal Mf$ is entry 6.14
  (i).) Let $f$ be locally integrable, $f(x)=O(x^{-b})$ at $\infty$ with $b>1$, and
  $f(x)\sim f(0^+)+\sum_{k\ge1}A_kx^{\alpha_k}$ at $0^+$ with
  $0<\mathrm{Re}\,\alpha_1<\mathrm{Re}\,\alpha_2<\cdots\to\infty$. Let $G$ be the
  continuation of $\mathcal Mf$ (entry 7.12) and suppose $\zeta(s)G(s)$ satisfies the
  hypotheses of 7.13 on the lines used (for instance, $G(\sigma+i\tau)=O(|\tau|^{-K})$ for
  every $K$, uniformly on vertical strips; see the corrections file). Then, as $x\to0^+$,
  for every $N$,
  $\sum_{n\ge1}f(nx)=\frac1x\int_0^\infty f-\frac12f(0^+)+\sum_{k<N}A_k\zeta(-\alpha_k)
  x^{\alpha_k}+O(x^{\mathrm{Re}\,\alpha_N})$. Example: for $\mathrm{Re}\,a>0$,
  $\sum_{n\ge1}e^{-an^2}=\frac12\sqrt{\pi/a}-\frac12+\sqrt{\pi/a}\sum_{n\ge1}e^{-\pi^2n^2/a}$,
  and the trivial zeros of $\zeta$ cancel the poles of $\Gamma(s/2)$.
  *Lean shape.*
  ```lean
  theorem SFIT.isBigO_tsum_comp_nat_mul_sub_eulerMaclaurin {f : ℝ → ℂ} {A α : ℕ → ℂ}
      {f₀ : ℂ} {b : ℝ} (hb : 1 < b) (hfc : LocallyIntegrableOn f (Ioi 0))
      (hinf : f =O[atTop] fun x => x ^ (-b)) (hα₀ : ∀ k, 0 < (α k).re)
      (hα : StrictMono fun k => (α k).re) (hαinf : Tendsto (fun k => (α k).re) atTop atTop)
      (hf : ∀ N, (fun x => f x - f₀ - ∑ k ∈ Finset.range N, A k * (x : ℂ) ^ α k)
        =O[𝓝[>] 0] fun x => x ^ (α N).re)
      {G : ℂ → ℂ} (hG : SFIT.IsMellinContinuation f b G)
      (hdecay : ∀ K σ₁ σ₂ : ℝ, σ₂ < b → (fun p : ℝ × ℝ => G (p.1 + p.2 * I))
          =O[𝓟 (Icc σ₁ σ₂) ×ˢ cocompact ℝ] fun p => |p.2| ^ (-K))
      (N : ℕ) :
      (fun x : ℝ => ∑' n : ℕ, f ((n + 1) * x) - (mellin f 1 / x - f₀ / 2 +
          ∑ k ∈ Finset.range N, A k * riemannZeta (-α k) * (x : ℂ) ^ α k))
        =O[𝓝[>] 0] fun x => x ^ (α N).re := by
    sorry
  ```
  (`SFIT.IsMellinContinuation f b G` records the output of 7.12: meromorphic on
  $\mathrm{Re}\,s<b$ and equal to `mellin f` on the fundamental strip.)
  *Present.* Mathlib's `hasSum_mellin`, `riemannZeta_neg_two_mul_nat_add_one`,
  `jacobiTheta_S_smul` (the theta example over $\mathbb Z$, so the example is routine);
  TauCeti's Euler–Maclaurin `sum_Icc_eq_eulerMaclaurin_of_hasDerivAt` (classical form) and
  `norm_riemannZeta_le` ($\mathrm{Re}\,s>1$). lean-DLMF's
  `DLMF.AsymptoticApproximations.powerSum_asymptotic` (clean) is a different (partial-sum)
  statement.
  *Route.* 6.14 (i) on $1<\mathrm{Re}\,s<b$; continue $\zeta(s)G(s)$ by 7.12; poles at $1$
  (residue $\mathcal Mf(1)$), $0$ (residue $\zeta(0)f(0^+)=-\frac12f(0^+)$) and $-\alpha_k$;
  then the left-shift form of 7.13. The needed input is polynomial growth of $\zeta$ on
  vertical strips away from $s=1$: from `riemannZeta_one_sub` with 7.1 (vertical Stirling)
  on $\mathrm{Re}\,s<0$, `norm_riemannZeta_le` on $\mathrm{Re}\,s>1$, and Mathlib's
  Phragmén–Lindelöf on strips (`PhragmenLindelof.vertical_strip`) in between.
  *Size.* M (depends on 6.14, 7.12, 7.13; the $\zeta$ growth lemma is the one new estimate).

* **7.15. Asymptotics of Mellin-convolution integrals.** (i) General: for
  $I(\lambda)=\int_0^\infty f(t)h(\lambda t)dt$, with $f$ and $h$ having expansions at $0$
  and $\infty$ in the sense of 7.12 and transforms satisfying the decay hypotheses of 7.13
  on the lines used, $I(\lambda)$ has, as $\lambda\to\infty$, the expansion
  $-\sum\mathrm{Res}(\mathcal Mf(1-s)\mathcal Mh(s)\lambda^{-s})$ over the poles to the right
  of the common strip, including $\log\lambda$ terms at coincident poles, with
  $O(\lambda^{-\beta})$ remainders (and the mirror statement at $0^+$). (ii) Watson's lemma:
  if $f$ is locally integrable on $(0,\infty)$, $e^{-Ct}f(t)\in L^1(0,\infty)$ for some $C$,
  and $f(t)\sim\sum_na_nt^{\lambda_n}$ as $t\to0^+$ with
  $-1<\mathrm{Re}\,\lambda_0<\mathrm{Re}\,\lambda_1<\cdots\to\infty$, then
  $\int_0^\infty f(t)e^{-zt}dt\sim\sum_na_n\Gamma(\lambda_n+1)z^{-\lambda_n-1}$ as
  $|z|\to\infty$ in $|\arg z|\le\frac\pi2-\delta$ (in particular as $\lambda\to+\infty$). (iii)
  For $0<c<1$ and $z$ in the slit plane,
  $e^z\Gamma(0,z)=\frac1{2\pi}\int\Gamma(c+i\tau)\frac{\pi}{\sin\pi(c+i\tau)}z^{-c-i\tau}d\tau$
  (and on $|\arg z|<\frac{3\pi}2$ in the logarithmic variable);
  $e^zE_1(z)=\sum_{k\ge0}\frac{z^k}{k!}(\psi(k+1)-\log z)$ for $z$ in the slit plane; and
  $e^zE_1(z)=\sum_{k<N}(-1)^kk!z^{-k-1}+O(|z|^{-N-1})$ on $|\arg z|\le\frac{3\pi}2-\delta$.
  *Lean shape.*
  ```lean
  theorem SFIT.hasAsymptoticExpansion_laplace_of_watson {f : ℝ → ℂ} {a e : ℕ → ℂ} {C δ : ℝ}
      (hδ : 0 < δ) (hint : IntegrableOn (fun t => Real.exp (-C * t) • f t) (Ioi 0))
      (he₀ : -1 < (e 0).re) (he : StrictMono fun n => (e n).re)
      (heinf : Tendsto (fun n => (e n).re) atTop atTop)
      (hf : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) => (t : ℂ) ^ e n) a f) :
      HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ π / 2 - δ})
        (fun n (z : ℂ) => z ^ (-(e n + 1))) (fun n => Gamma (e n + 1) * a n)
        (fun z => ∫ t in Ioi 0, cexp (-(z * t)) * f t) := by
    sorry

  theorem SFIT.exp_mul_upperIncompleteGamma_zero_eq_integral {c : ℝ} (hc₀ : 0 < c)
      (hc₁ : c < 1) {z : ℂ} (hz : z ∈ slitPlane) :
      cexp z * Complex.upperIncompleteGamma 0 z =
        (2 * π)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I) * (π / Complex.sin (π * (c + τ * I))) *
          z ^ (-(c + τ * I)) := by
    sorry

  theorem SFIT.hasSum_exp_mul_upperIncompleteGamma_zero {z : ℂ} (hz : z ∈ slitPlane) :
      HasSum (fun k : ℕ => z ^ k / k ! * (Complex.digamma (k + 1) - Complex.log z))
        (cexp z * Complex.upperIncompleteGamma 0 z) := by
    sorry
  ```
  (the exponents $\lambda_n$ are named `e` since `λ` is a Lean keyword.)
  *Present.* TauCeti's `hasMellin_integral_mul_comp_mul`, `Complex.upperIncompleteGamma`,
  `Asymptotics.HasAsymptoticExpansion`. lean-DLMF, proved: Watson's lemma in
  `DLMF.AsymptoticApproximations.Integrals.Watson` (clean):
  `hasAsymptoticExpansion_integral_exp_smul_rpow_seq` (real increasing exponents) and
  `hasAsymptoticExpansion_integral_cexp_smul_cpow_seq` (complex exponents, sector
  `sectorAtTop δ`) — together exactly (ii); `mellin_convolution`,
  `convolution_add_residues_isLittleO` (`.Mellin.Convolution`, clean);
  `laplace_expansion_residues_of_asymptoticExpansion` (`.Mellin.LaplaceResidueExpansion`;
  own proof sorry-free, closure contains `DLMF.Hypergeometric.Asymptotics`);
  `DLMF.ExpIntegrals.expIntE1_hasSum` (6.6.2) and `expIntE1_logSector_asymptotic` (6.12.1 on
  the logarithmic sector; own proofs sorry-free, closures contain
  `DLMF.Hypergeometric.Asymptotics`).
  *Route.* (ii) port. (i) combine 6.8 product-kernel rule, 7.12 for both factors, the
  residue structure lemma and 7.13; coincident poles produce the $\log\lambda$ terms
  automatically through the residue of the product. (iii) the MB integral by 7.3-style
  continuation from $z>0$, where it is the Mellin–Parseval formula for
  $e^z\Gamma(0,z)=\int_0^\infty e^{-zt}(1+t)^{-1}dt$ (TauCeti's definition after $t\mapsto zt$
  for $z>0$); the convergent series from the double poles at $-k$ (left shift, remainder
  $\to0$ because the left integrals are $O(|z|^{N}/N!)$-small); the asymptotic series
  from the simple poles at $k+1$ (right shift, 7.13), or port the sibling $E_1$ results with
  a bridge `upperIncompleteGamma 0 = DLMF.Confluent.expIntegralE 1` on the slit plane.
  *Size.* M (mainly assembly of 6.8, 7.12, 7.13 and ports).

**Not selected.** 7.4 (covered by TauCeti's `tendsto_truncatedPerronKernel` and
`tendsto_truncatedPerron_LSeries`).

## 8. The Hilbert transform

Mathlib has the $L^2$ Fourier transform in the synopsis normalization, the Cauchy density (the
Poisson kernel $P_y$), Fourier series on `AddCircle` and $J_\nu$; it has no Hilbert transform,
no principal-value integral on the line and no conjugate function. TauCeti defines the Hilbert
transform on $L^2(\mathbb R,F)$ only as a Fourier multiplier: `TauCeti.rieszTransform F (1 : ℝ)`
has symbol $-i\,\mathrm{sgn}\,\xi$ (`TauCeti.rieszSymbol_real`) and kernel $1/(\pi z)$
(`TauCeti.rieszKernel_real`), which is exactly the sign of item 8.1. For it TauCeti proves the
$L^2$ isometry, $H^\dagger=-H$, $\sum_jR_j^2=-I$ (hence $H^2=-I$), the kernel formula off a
compact support, weak type $(1,1)$ and $L^p$ bounds on $L^2\cap L^p$ with unspecified constants,
the interval-indicator pair off the interval, and the failure of $L^1$ bounds. The sibling
project lean-DLMF goes much further for the principal value itself, all proved (local import
closures sorry-free, checked with `localcheck.py`): `DLMF.AlgebraicAnalytic.hilbertTruncated`
and `DLMF.AlgebraicAnalytic.hilbertTransform` (`limUnder` of the truncations) with the kernel
$1/(\pi(t-x))$, **the opposite sign**: in the notation below
$\mathcal H_{\rm DLMF}f=-Hf$. Proved there: almost-everywhere existence of the principal value
for $f\in L^p$, $1\le p<\infty$ (`ae_tendsto_hilbertTruncated`, via
`ae_tendsto_hilbertTruncated_of_integrable` in `Transforms/HilbertMaximal`), the identification
$\mathcal H_{\rm DLMF}f=-R_1f$ a.e. for $f\in L^2$
(`hilbertTransform_ae_eq_neg_rieszTransform`, `Transforms/HilbertL2`), a.e. convergence of the
conjugate Poisson integrals (`ae_tendsto_conjugatePoisson_hilbertTransform`), the Pichorides
upper bound $\int|\mathcal H f|^p\le A_p^p\int|f|^p$ (`hilbertTransform_lp_bound`, with
`pichoridesConstant`, resting on `DLMFMathlib.Analysis.Fourier.Pichorides`), inversion and the
Fourier multiplier for $C^1$ compactly supported $f$ (`hilbertTransform_hilbertTransform`,
`tendsto_fourier_hilbertTransform`, both in DLMF's $e^{+ixt}$ normalization), all for
$\mathbb C$-valued $f$. The DLMF Pichorides constant is the same as the synopsis's: it bounds
the operator norm, and the sign of the kernel does not affect norms. Missing everywhere: sharpness
of $A_p$, the $L^p$ extension as an operator, the maximal Hilbert transform, Titchmarsh's
theorem, the product identities, the eigenbasis $\phi_n$, the conjugate function on the circle,
and every transform pair except the interval indicator off the interval.

**Design decision (principal value versus multiplier).** The SFIT library should define the
principal value as the primary object, pointwise and for $E$-valued functions, and should *not*
redefine the $L^2$ operator: the $L^2$ Hilbert transform is `TauCeti.rieszTransform F (1 : ℝ)`,
and the bridge theorem 8.3(a) below identifies the two almost everywhere. All $L^2$ algebra
($H^2=-I$, adjoint, projections, Titchmarsh) is then done on the TauCeti side and transported
through the bridge; all pointwise statements (pairs, maximal function, Kober, finite Hilbert
transform) are done on the principal-value side. Port the DLMF proofs with the sign flipped
(SFIT $H=-\mathcal H_{\rm DLMF}=R_1$), generalizing from $\mathbb C$ to a Banach space $E$
where the proof allows, and credit lean-DLMF in the module docstrings.

Sources: [mathematical synopsis](SYNOPSIS.md#8-the-hilbert-transform); [coverage inventory](STRUCTURE.md#8-the-hilbert-transform).

**Definitions needed.**

- `SFIT.hilbertTruncated (f : ℝ → E) (ε x : ℝ) : E :=
  π⁻¹ • ∫ y in {y | ε < |x - y|}, (x - y)⁻¹ • f y`, for `[NormedAddCommGroup E]
  [NormedSpace ℝ E]`. Junk: the Bochner integral is `0` when $y\mapsto f(y)/(x-y)$ is not
  integrable off the $\varepsilon$-neighbourhood; harmless because every theorem assumes
  $f\in L^p$, $1\le p<\infty$, where the integral converges absolutely (DLMFMathlib
  `MeasureTheory.integrableOn_Ioi_div_of_memLp` is the needed lemma). The sets
  $\{\varepsilon\le|x-y|\}$ and DLMF's $\{\varepsilon<|t-x|\}$ differ by a null set; the bridge
  is `SFIT.hilbertTruncated f ε x = -DLMF.AlgebraicAnalytic.hilbertTruncated f x ε` (S).
- `SFIT.HasHilbertTransformAt (f : ℝ → E) (L : E) (x : ℝ) : Prop :=
  Tendsto (fun ε => hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L)`, the honest statement that the
  principal value exists and equals $L$.
- `SFIT.hilbertTransform (f : ℝ → E) (x : ℝ) : E`, the principal value where it exists and `0`
  otherwise (`open Classical in if h : ∃ L, HasHilbertTransformAt f L x then h.choose else 0`).
  Prefer the junk value `0` to DLMF's bare `limUnder`, whose junk value is an unspecified
  element; then `hilbertTransform_eq` (from `HasHilbertTransformAt`) is the elimination lemma,
  and `HasHilbertTransformAt.neg_dlmf` gives the bridge
  `SFIT.hilbertTransform f x = -DLMF.AlgebraicAnalytic.hilbertTransform f x` *only at points
  where the limit exists* (a.e. for $f\in L^p$). Every pointwise value statement must be stated
  with `HasHilbertTransformAt`, never as an equation for `hilbertTransform` alone, since
  `hilbertTransform f x = 0` holds vacuously wherever the principal value fails to exist.
- The $L^2$ operator: no new definition. Use `TauCeti.rieszTransform F (1 : ℝ)` on
  `Lp F 2 (volume : Measure ℝ)` for `[InnerProductSpace ℂ F] [CompleteSpace F]`; a scoped
  notation `𝓗₂` is acceptable, a wrapper `def` is not.
- The $L^p$ operator, $1<p<\infty$: `SFIT.hilbertLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
  Lp E p (volume : Measure ℝ) →L[ℝ] Lp E p (volume : Measure ℝ)`, defined from the
  principal value (`MemLp.toLp` of `hilbertTransform f` once 8.4 gives $Hf\in L^p$), with
  junk the zero map for $p\le1$ or $p=\infty$ (stated theorems assume $1<p<\infty$).
- `SFIT.maximalHilbertTransform (f : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  ⨆ ε > 0, ‖hilbertTruncated f ε x‖ₑ`, extended-valued so that the supremum has no junk.
- `SFIT.pichoridesConstant (p : ℝ) : ℝ := if p ≤ 2 then tan (π / (2 * p)) else cot (π / (2 * p))`,
  ported from `DLMF.AlgebraicAnalytic.pichoridesConstant` (same normalization). Junk for
  $p\le1$; theorems assume $1<p$.
- `SFIT.pvInvDistribution : TemperedDistribution ℝ ℂ`, the distribution
  $W_0=\frac1\pi\mathrm{p.v.}\frac1x$, $\varphi\mapsto\pi^{-1}\int_0^\infty
  (\varphi(t)-\varphi(-t))/t\,dt$ (absolutely convergent, so no junk), with its continuity
  estimate from $|\varphi(t)-\varphi(-t)|\le2|t|\sup|\varphi'|$.
- `SFIT.conjugatePoissonKernel (y x : ℝ) : ℝ := π⁻¹ * (x / (x ^ 2 + y ^ 2))`; the Poisson kernel
  is Mathlib's `ProbabilityTheory.cauchyPDFReal 0 y x` (bridge lemma, no new definition).
  DLMFMathlib `Real.conjugatePoissonKernelLine x y t` is $Q_y(t-x)$, i.e. $-Q_y(x-t)$; port with
  the sign recorded.
- For 8.8 and 8.13: `SFIT.upperHardyTwo : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))`, the
  functions whose Fourier transform vanishes a.e. on $(-\infty,0)$ (defined through Mathlib's
  `MeasureTheory.Lp.fourierTransformₗᵢ`), and the projections `P₊`, `P₋` as
  `(1/2) • (1 ± I • 𝓗₂)`; no holomorphic definition is needed in the definition itself.
- For 8.14: `SFIT.circleConjugate (f : ℝ → E) (x : ℝ) : E`, the principal value
  $\frac1{2\pi}\lim_{\varepsilon\to0+}\int_{\varepsilon\le|s|\le\pi}f(x-s)\cot\frac s2\,ds$ for
  $2\pi$-periodic $f$ (junk `0` as for `hilbertTransform`), and its $L^2$ form on
  `UnitAddCircle` built from TauCeti's `TauCeti.hardySubmodule.starProjection` (period $1$; the
  rescaling $\theta=2\pi t$ is a bridge lemma).
- Special functions for 8.16: Struve $\mathbf H_\nu$, $Y_\nu$, $\mathrm{Ei}$, ${}_1F_1$ are not in
  Mathlib or TauCeti. Port from lean-DLMF (`DLMF.Struve.struveH`, `DLMF.Bessel.besselY`,
  `DLMF.Confluent.Real.expIntegralEi`, `DLMF.Confluent.kummerM`; their defining modules are
  sorry-free) into the lowest SFIT special-function layer, or wait for upstream. Dawson is
  `TauCeti.dawson`; $E_1(z)=\Gamma(0,z)$ is `Complex.upperIncompleteGamma 0 z`.

* **8.1. Definition and pointwise existence.** Let $E$ be a real Banach space. (a) For
  $f\in L^p(\mathbb R,E)$, $1\le p<\infty$, and $\varepsilon>0$, $y\mapsto f(y)/(x-y)$ is
  integrable on $\{|x-y|\ge\varepsilon\}$ for every $x$. (b) For $\varphi\in\mathcal
  S(\mathbb R,\mathbb C)$ the principal value exists at every $x$ and
  $H\varphi(x)=\pi^{-1}\int_0^\infty(\varphi(x-t)-\varphi(x+t))/t\,dt=\langle
  W_0,\varphi(x-\cdot)\rangle$; the map $\varphi\mapsto H\varphi$ is the convolution
  $W_0*\varphi$. (c) If $f\in L^1(\mathbb R,E)$ and $f$ is Hölder continuous of some order
  $\gamma\in(0,1]$ on a neighbourhood of $x$, the principal value exists at $x$.
  *Lean shape.*
  ```lean
  theorem integrableOn_inv_sub_smul_of_memLp {f : ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
      (hf : MemLp f p) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
      IntegrableOn (fun y => (x - y)⁻¹ • f y) {y | ε ≤ |x - y|} := by sorry

  theorem SchwartzMap.hasHilbertTransformAt (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
      HasHilbertTransformAt φ
        (π⁻¹ * ∫ t in Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t) x := by sorry

  theorem SchwartzMap.hilbertTransform_eq_pvInvDistribution (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
      hilbertTransform φ x = pvInvDistribution (reflectSubCLM x φ) := by sorry

  theorem hasHilbertTransformAt_of_holderOnWith {f : ℝ → E} (hf : Integrable f) {x δ : ℝ}
      (hδ : 0 < δ) {C r : ℝ≥0} (hr : 0 < r) (hH : HolderOnWith C r f (Metric.ball x δ)) :
      HasHilbertTransformAt f (π⁻¹ • ∫ t in Ioi 0, t⁻¹ • (f (x - t) - f (x + t))) x
  ```
  (`reflectSubCLM x : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ)`, $\varphi\mapsto\varphi(x-\cdot)$, is a small
  helper built with `SchwartzMap.compCLMOfAntilipschitz`, as Mathlib builds
  `SchwartzMap.compSubConstCLM`.)
  *Present.* DLMFMathlib `MeasureTheory.integrableOn_Ioi_div_of_memLp` (a), and
  `MeasureTheory.tendsto_integral_cut_div_eq_integral_symmetric_div` (continuous, integrable,
  differentiable at the point; $\mathbb K$-valued) which gives (b); all proved.
  *Route.* (a), (b): port with the sign flip; (b) also needs the continuity of $W_0$ on
  $\mathcal S$ to define `pvInvDistribution`. (c): split at $\delta$; on $(0,\delta)$ the odd
  difference is $O(t^{\gamma-1})$, integrable; the tail is absolutely integrable.
  *Size.* M; three short arguments plus the new tempered distribution and its API.

* **8.2. Almost-everywhere existence, $L^p$ convergence, maximal operator.** For
  $f\in L^p(\mathbb R,E)$, $1\le p<\infty$, `HasHilbertTransformAt f (hilbertTransform f x) x`
  for a.e. $x$. For $1<p<\infty$, $H^{(\varepsilon)}f\to Hf$ in $L^p$ as $\varepsilon\to0+$, and
  $\|H^{(*)}f\|_{L^p}\le C\max(p,(p-1)^{-2})\|f\|_{L^p}$ with an absolute constant $C$.
  *Lean shape.*
  ```lean
  theorem ae_hasHilbertTransformAt {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
      (hf : MemLp f p) : ∀ᵐ x, HasHilbertTransformAt f (hilbertTransform f x) x := by sorry

  theorem tendsto_eLpNorm_hilbertTruncated_sub {f : ℝ → E} {p : ℝ≥0∞} (hp : 1 < p)
      (hp' : p ≠ ∞) (hf : MemLp f p) :
      Tendsto (fun ε => eLpNorm (fun x => hilbertTruncated f ε x - hilbertTransform f x) p)
        (𝓝[>] 0) (𝓝 0) := by sorry

  theorem exists_eLpNorm_maximalHilbertTransform_le : ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 < p →
      p ≠ ∞ → ∀ f : ℝ → E, MemLp f p →
      eLpNorm (maximalHilbertTransform f) p ≤
        C * ENNReal.ofReal (max p.toReal ((p.toReal - 1) ^ (-2 : ℤ))) * eLpNorm f p := by
    sorry
  ```
  *Present.* The a.e. existence is proved for $\mathbb C$-valued $f$ in lean-DLMF
  (`DLMF.AlgebraicAnalytic.ae_tendsto_hilbertTruncated`), resting on TauCeti's weak-type bound
  and Mathlib's Lebesgue differentiation. Nothing for $L^p$ convergence or $H^{(*)}$.
  *Route.* Port a.e. existence with the sign flip (S for $\mathbb C$; the $E$-valued version needs
  the DLMF $L^2$ bridge redone for Hilbert-space values and an approximation argument for a
  general Banach $E$, or restrict to `[InnerProductSpace ℂ E]`). For $H^{(*)}$: Cotlar's
  inequality $H^{(*)}f\le M(Hf)+CMf$ from the Poisson comparison already in
  `Transforms/HilbertMaximal` and TauCeti's `eLpNorm_maximalFunction_le`, then 8.4. The constant
  $\max(p,(p-1)^{-2})$ requires tracking the Marcinkiewicz/Riesz–Thorin constants (TauCeti gives
  existence only); prove the qualitative bound first. $L^p$ convergence follows from the maximal
  bound and dominated convergence.
  *Size.* L; the maximal inequality with an explicit $p$-dependence is genuine new theory.

* **8.3. Fourier multiplier, bridge to $L^2$, pairing identities.** (a) For
  $f\in L^2(\mathbb R,F)$, $F$ a complex Hilbert space, $Hf=R_1f$ a.e., where $R_1$ is
  `TauCeti.rieszTransform F (1 : ℝ)`; hence $\widehat{Hf}=-i\,\mathrm{sgn}\,\xi\,\hat f$,
  $\|Hf\|_2=\|f\|_2$, $H^2=-I$ and $H^\dagger=-H$ for the principal value. (b) For
  $1<p<\infty$, $1/p+1/q=1$, $f_1\in L^p$, $f_2\in L^q$ (complex-valued):
  $\int Hf_1\,f_2=-\int f_1\,Hf_2$, $\int Hf_1\,Hf_2=\int f_1f_2$, and $H(Hf_1)=-f_1$ a.e.
  *Lean shape.*
  ```lean
  theorem hilbertTransform_ae_eq_rieszTransform {F : Type*} [NormedAddCommGroup F]
      [InnerProductSpace ℂ F] [CompleteSpace F] {f : ℝ → F} (hf : MemLp f 2) :
      hilbertTransform f =ᵐ[volume] ⇑(TauCeti.rieszTransform F (1 : ℝ) (hf.toLp f)) := by sorry

  theorem integral_hilbertTransform_mul {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p)
      (hq : 1 < q) {f g : ℝ → ℂ} (hf : MemLp f p) (hg : MemLp g q) :
      ∫ x, hilbertTransform f x * g x = -∫ x, f x * hilbertTransform g x := by sorry

  theorem integral_hilbertTransform_mul_hilbertTransform {p q : ℝ≥0∞} [p.HolderConjugate q]
      (hp : 1 < p) (hq : 1 < q) {f g : ℝ → ℂ} (hf : MemLp f p) (hg : MemLp g q) :
      ∫ x, hilbertTransform f x * hilbertTransform g x = ∫ x, f x * g x := by sorry

  theorem hilbertTransform_hilbertTransform_ae {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
      {f : ℝ → ℂ} (hf : MemLp f p) :
      hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by sorry
  ```
  *Present.* (a) is proved for $F=\mathbb C$ in lean-DLMF as
  `hilbertTransform_ae_eq_neg_rieszTransform` (DLMF sign), with the isometry
  `integral_norm_hilbertTransform_sq`; TauCeti has the multiplier algebra. (b) absent.
  *Route.* (a): port (sign flip makes it $+R_1$), then generalize the Poisson/Lebesgue-point
  argument of `Transforms/HilbertL2` and `DLMFMathlib.Analysis.Fourier.HilbertRiesz` to
  $F$-valued data. (b): prove on $L^2\cap L^p$ dense subsets using (a) and TauCeti's
  `adjoint_rieszTransform`, then extend by 8.4 continuity; $H^2=-I$ on $L^p$ likewise.
  *Size.* M; the port is mechanical, the density extension needs 8.4.

* **8.4. M. Riesz theorem with the sharp constant; Cotlar's identity.** For $1<p<\infty$,
  $f\in L^p(\mathbb R,\mathbb C)$ implies $Hf\in L^p$ and $\|Hf\|_p\le A_p\|f\|_p$ with
  $A_p$=`pichoridesConstant p`; the resulting operator on $L^p$ extends $H|_{\mathcal S}$ and has
  norm exactly $A_p$ (for $\mathbb C$-valued, and also for $\mathbb R$-valued, functions).
  Consequently $\|H\|_{L^p\to L^p}\le2p$ for $p\ge2$ and $\le2p/(p-1)$ for $1<p\le2$. For real
  $f\in\mathcal S(\mathbb R)$, $(Hf)^2=f^2+2H(f\,Hf)$ pointwise.
  *Lean shape.*
  ```lean
  theorem memLp_hilbertTransform {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {f : ℝ → ℂ}
      (hf : MemLp f p) : MemLp (hilbertTransform f) p

  theorem eLpNorm_hilbertTransform_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {f : ℝ → ℂ}
      (hf : MemLp f p) :
      eLpNorm (hilbertTransform f) p ≤
        ENNReal.ofReal (pichoridesConstant p.toReal) * eLpNorm f p

  theorem norm_hilbertLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
      ‖hilbertLp (E := ℂ) (ENNReal.ofReal p)‖ = pichoridesConstant p := by sorry

  theorem hilbertTransform_sq_eq (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
      hilbertTransform f x ^ 2 =
        f x ^ 2 + 2 * hilbertTransform (fun y => f y * hilbertTransform f y) x := by sorry
  ```
  *Present.* The upper bound is proved in lean-DLMF:
  `DLMF.AlgebraicAnalytic.hilbertTransform_lp_bound` (in the integral-of-$p$-th-power form
  $\int|\mathcal Hf|^p\le A_p^p\int|f|^p$, sign-independent), with
  `DLMFMathlib.Analysis.Fourier.Pichorides`. TauCeti: $\|R_1\|_{L^2\to L^2}=1$
  (`TauCeti.norm_rieszTransform_real`). The lower bound and Cotlar are absent.
  *Route.* Port the upper bound and recast in `eLpNorm` (S). Build `hilbertLp` (needs
  `MemLp` of the image and linearity a.e., from 8.2). Sharpness: Pichorides' extremals, the
  boundary values of $z\mapsto((1+z)/(1-z))^{2\gamma/\pi}$-type conformal powers on the upper
  half-plane, truncated to lie in $L^p$, with a limiting computation of the ratio; only the
  case $1<p\le2$ is needed, $p\ge2$ follows by duality from 8.3(b). Cotlar: the case $f=g$ of
  Tricomi's identity 8.11, valid pointwise for Schwartz $f$ because both sides are continuous.
  *Size.* L; the sharpness computation is the hard step, the rest is S–M on top of the port.

* **8.5. Weak type $(1,1)$, Davis's constant, distribution of $H\mathbf 1_E$.** There is $C$
  with $|\{|Hf|>\lambda\}|\le C\lambda^{-1}\|f\|_1$ for all $f\in L^1(\mathbb R,E)$ and
  $\lambda>0$, and the same for $H^{(*)}$. The best constant for $H$ (real $f$) is
  $C_{\rm D}=(\sum_{k\ge0}(2k+1)^{-2})/(\sum_{k\ge0}(-1)^k(2k+1)^{-2})=\pi^2/(8G)$, $G$ Catalan's
  constant. For measurable $E\subset\mathbb R$ with $|E|<\infty$ and $\alpha>0$,
  $|\{|H\mathbf 1_E|>\alpha\}|=2|E|/\sinh(\pi\alpha)$.
  *Lean shape.*
  ```lean
  theorem exists_mul_volume_lt_norm_hilbertTransform_le : ∃ C : ℝ≥0, ∀ (f : ℝ → ℂ),
      Integrable f → ∀ t : ℝ≥0,
        t * volume {x | (t : ℝ≥0∞) < ‖hilbertTransform f x‖ₑ} ≤ C * ∫⁻ x, ‖f x‖ₑ := by sorry

  theorem volume_lt_abs_hilbertTransform_indicator {s : Set ℝ} (hs : MeasurableSet s)
      (hs' : volume s ≠ ∞) {α : ℝ} (hα : 0 < α) :
      volume {x | α < |hilbertTransform (s.indicator (1 : ℝ → ℝ)) x|} =
        ENNReal.ofReal (2 * volume.real s / Real.sinh (π * α)) := by sorry
  ```
  plus the maximal version and `IsGreatest`/`IsLeast` form of Davis's constant.
  *Present.* TauCeti `TauCeti.exists_mul_volume_lt_enorm_rieszTransform_le` for $f\in L^2$;
  lean-DLMF uses it internally (`exists_rieszWeakTypeBound` is private in
  `Transforms/HilbertMaximal`).
  *Route.* Weak type on $L^1$: approximate by $L^1\cap L^2$, use 8.2 a.e. existence and 8.3(a);
  Fatou on level sets (S–M). Maximal version via Cotlar's inequality from 8.2. Stein–Weiss
  distribution: $H\mathbf 1_E$ for $E$ a finite union of intervals is
  $\pi^{-1}\log|\prod(x-a_j)/(x-b_j)|$, a rational function's logarithm, and the level-set
  measure is computed by counting preimages (the classical Boole/Loomis argument); extend by
  approximation. Davis's constant is research-level (Brownian motion or subharmonic extremal
  problem); select it last or leave it as an admitted statement with the lower bound only.
  *Size.* L (Davis); M for the other two claims.

* **8.6. The endpoints $p=1$ and $p=\infty$; Kober and Hille–Tamarkin.** $H$ is unbounded on
  $L^\infty$ (for $a<b$, $H\mathbf 1_{[a,b]}$ is unbounded near $a$). If $f\in L^1$ and
  $Hf\in L^1$ then $\int f=0$ (Kober); $\int f=0$ does not imply $Hf\in L^1$. If $f$ and $Hf$
  lie in $L^1$, then $H(Hf)=-f$ a.e. (Hille–Tamarkin).
  *Lean shape.*
  ```lean
  theorem integral_eq_zero_of_integrable_hilbertTransform {f : ℝ → ℂ} (hf : Integrable f)
      (hHf : Integrable (hilbertTransform f)) : ∫ x, f x = 0 := by sorry

  theorem exists_integrable_integral_eq_zero_not_integrable_hilbertTransform :
      ∃ f : ℝ → ℝ, Integrable f ∧ ∫ x, f x = 0 ∧ ¬ Integrable (hilbertTransform f) := by sorry

  theorem hilbertTransform_hilbertTransform_ae_of_integrable {f : ℝ → ℂ} (hf : Integrable f)
      (hHf : Integrable (hilbertTransform f)) :
      hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by sorry
  ```
  *Present.* The $L^1$ unboundedness is in TauCeti
  (`not_integrable_rieszTransform_indicatorConstLp`,
  `not_exists_eLpNorm_one_rieszTransform_real_le`); nothing else.
  *Route.* Kober: $\widehat{Hf}=-i\,\mathrm{sgn}\,\xi\,\hat f$ for $f\in L^1$ in the sense of
  tempered distributions (via 8.1(b) and the multiplier on $\mathcal S$); if $Hf\in L^1$ its
  transform is continuous, forcing $\hat f(0)=0$. Hille–Tamarkin: the same multiplier identity
  applied twice, then Fourier uniqueness on $L^1$. Counterexample: King's example
  after Pitt, (4.432)–(4.435); a difference of two interval indicators is no counterexample,
  since its transform has integrable logarithmic singularities and $O(x^{-2})$ decay.
  *Size.* M; the distributional multiplier on $L^1$ is the one real step.

* **8.7. Poisson and conjugate Poisson kernels.** For $y>0$ let $P_y$=`cauchyPDFReal 0 y`
  and $Q_y(x)=x/(\pi(x^2+y^2))$. For $f\in L^p(\mathbb R,\mathbb R)$, $1\le p<\infty$, the
  function $F_f(z)=\frac i\pi\int f(t)(z-t)^{-1}\,dt$ is holomorphic on $\{\mathrm{Im}\,z>0\}$
  and equals $(P_y*f)(x)+i(Q_y*f)(x)$; $f*Q_y-H^{(y)}f\to0$ in $L^p$ and a.e. as $y\to0+$, so
  $P_y*f+iQ_y*f\to f+iHf$ a.e. Moreover $\widehat{Q_y}(\xi)=-i\,\mathrm{sgn}(\xi)e^{-2\pi
  y|\xi|}$, `HasHilbertTransformAt` $P_y$ $Q_y(x)$ at every $x$, and $f*Q_y=(Hf)*P_y$ for
  $f\in L^p$, $1<p<\infty$.
  *Lean shape.*
  ```lean
  theorem differentiableOn_cauchyIntegral {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
      (hf : MemLp f p) :
      DifferentiableOn ℂ (fun z : ℂ => (I / π) * ∫ t : ℝ, (f t : ℂ) / (z - t))
        {z | 0 < z.im} := by sorry

  theorem tendsto_eLpNorm_conj_poisson_sub_hilbertTruncated {f : ℝ → ℝ} {p : ℝ≥0∞}
      (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p) :
      Tendsto (fun y => eLpNorm (fun x => (∫ t, conjugatePoissonKernel y (x - t) * f t) -
        hilbertTruncated f y x) p) (𝓝[>] 0) (𝓝 0) := by sorry

  theorem hasHilbertTransformAt_cauchyPDFReal {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
      HasHilbertTransformAt (fun t => ProbabilityTheory.cauchyPDFReal 0 y t)
        (conjugatePoissonKernel y x) x := by sorry
  ```
  plus `𝓕 (conjugatePoissonKernel y) = …` and the convolution identity.
  *Present.* lean-DLMF proves the a.e. convergence of conjugate Poisson integrals to
  $\mathcal H_{\rm DLMF}f$ (`ae_tendsto_conjugatePoisson_hilbertTransform`) and, for $L^2$, the
  identity "conjugate Poisson of $f$ = Poisson of $-R_1f$"
  (`Real.integral_conjugatePoissonKernelLine_mul_eq_poissonKernelLine_mul_neg_rieszTransform`);
  TauCeti has `charFun_cauchyMeasure`, giving $\widehat{P_y}$.
  *Route.* Port the DLMF results (sign flip: DLMF's kernel is $Q_y(t-x)$). The $L^p$ comparison
  $f*Q_y-H^{(y)}f$: the difference kernel $Q_y-\pi^{-1}x^{-1}\mathbf 1_{|x|\ge y}$ is an
  integrable, odd, radially decreasing-majorized approximate identity of mass zero, so it
  converges in $L^p$ and a.e. (Mathlib's approximate-identity lemmas or TauCeti's Cauchy
  approximate identity). Holomorphy: differentiation under the integral (DLMFMathlib
  `CauchyBoundary` has similar lemmas). $\widehat{Q_y}$: from $\widehat{P_y}$ and the $L^2$
  multiplier (8.3(a)).
  *Size.* M.

* **8.8. Titchmarsh's theorem.** For $F\in L^2(\mathbb R,\mathbb C)$ the following are
  equivalent: (i) $\mathrm{Im}\,F=H(\mathrm{Re}\,F)$ a.e.; (ii) $\mathrm{Re}\,F=-H(\mathrm{Im}\,F)$
  a.e.; (iii) $\hat F=0$ a.e. on $(-\infty,0)$; (iv) there is $G$ holomorphic on
  $\{\mathrm{Im}\,z>0\}$ with $\sup_{y>0}\int|G(x+iy)|^2dx<\infty$ and $G(x+iy)\to F(x)$ for a.e.
  $x$ as $y\to0+$. Then $G(z)=\int_0^\infty\hat F(\xi)e^{2\pi iz\xi}d\xi$. Example:
  $F(x)=(x+a+ib)^{-1}$, $a\in\mathbb R$, $b>0$.
  *Lean shape.*
  ```lean
  theorem tfae_upperHardyTwo (F : Lp ℂ 2 (volume : Measure ℝ)) :
      List.TFAE
        [ (fun x => ((F x).im : ℂ)) =ᵐ[volume]
            hilbertTransform (fun x => ((F x).re : ℂ)),
          (fun x => ((F x).re : ℂ)) =ᵐ[volume]
            -hilbertTransform (fun x => ((F x).im : ℂ)),
          F ∈ upperHardyTwo,
          ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.im} ∧
            (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ y > (0 : ℝ), ∫⁻ x, ‖G (x + y * I)‖ₑ ^ 2 ≤ C) ∧
            ∀ᵐ x, Tendsto (fun y : ℝ => G (x + y * I)) (𝓝[>] 0) (𝓝 (F x)) ] := by sorry
  ```
  with `upperHardyTwo` membership meaning $\hat F=0$ a.e. on $(-\infty,0)$, and a separate
  formula for $G$ (Bochner integral, absolutely convergent since $\hat F\in L^2$ and
  $e^{-2\pi y\xi}\in L^2(0,\infty)$).
  *Present.* TauCeti: the circle Hardy space with disc function and boundary convergence
  (`TauCeti.hardySubmodule`, `Hardy/DiskFunction`), the $L^2$ multiplier; Mathlib: $L^2$ Fourier
  transform. Nothing on the half-plane.
  *Route.* (i)⇔(iii)⇔(ii): multiplier algebra with 8.3(a): $F+iHF$ has symbol
  $2\cdot\mathbf 1_{\xi>0}$ (S). (iii)⇒(iv): define $G$ by the Fourier integral; holomorphy by
  differentiation under the integral, uniform $L^2$ bound by Plancherel, a.e. boundary
  convergence from $G(\cdot+iy)=P_y*F$ and 8.7 (M). (iv)⇒(iii): Paley–Wiener for the half-plane:
  $\widehat{G(\cdot+iy)}(\xi)=e^{-2\pi y\xi}\hat F(\xi)$ via Cauchy's theorem on rectangles and
  the uniform bound — this is the hard direction; Fatou-type a.e. convergence must be identified
  with the $L^2$ limit.
  *Size.* L; the half-plane Paley–Wiener direction is substantial new theory.

* **8.9. Symmetries, uniqueness, moments and convolution.** [Family: 8.9, 8.10.] With
  $\tau_af(x)=f(x-a)$, $S_af(x)=f(ax)$ ($a>0$), $Rf(x)=f(-x)$: $H\tau_a=\tau_aH$, $HS_a=S_aH$,
  $HR=-RH$ (pointwise at points of existence). For even $f$ and $x\ne0$,
  $Hf(x)=\frac{2x}\pi\mathrm{p.v.}\int_0^\infty\frac{f(y)}{x^2-y^2}dy$; for odd $f$,
  $Hf(x)=\frac2\pi\mathrm{p.v.}\int_0^\infty\frac{yf(y)}{x^2-y^2}dy$. A bounded linear operator on
  $L^2(\mathbb R,\mathbb C)$ commuting with all $\tau_a$ and all $S_a$ ($a>0$) and anticommuting
  with $R$ is $cH$; one commuting with $\tau_a$ and $S_a$ on $L^p$, $1<p<\infty$, is $aI+bH$.
  (8.10) If $f\in L^1$ and $f,xf\in L^p$ for some $1<p<\infty$, then
  $H(xf)(x)=xHf(x)-\pi^{-1}\int f$; more generally for $x^nf\in L^p$ with convergent moments
  $\int t^mf$, $m<n$, $H(x^nf)=x^nHf-\pi^{-1}\sum_{k<n}x^k\int t^{n-1-k}f$; and
  $H(f*h)=(Hf)*h$ for $f\in L^p$, $1<p<\infty$, $h\in L^1$.
  *Lean shape.*
  ```lean
  theorem HasHilbertTransformAt.comp_mul_left {f : ℝ → E} {L : E} {a x : ℝ} (ha : 0 < a)
      (h : HasHilbertTransformAt f L (a * x)) :
      HasHilbertTransformAt (fun y => f (a * y)) L x := by sorry

  theorem eq_smul_hilbertL2_of_commute {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      Lp ℂ 2 (volume : Measure ℝ)} (htr : ∀ a : ℝ, T ∘L translateL2 a = translateL2 a ∘L T)
      (hdil : ∀ a : ℝ, 0 < a → T ∘L dilateL2 a = dilateL2 a ∘L T)
      (hrefl : T ∘L reflectL2 = -(reflectL2 ∘L T)) :
      ∃ c : ℂ, T = c • TauCeti.rieszTransform ℂ (1 : ℝ) := by sorry

  theorem HasHilbertTransformAt.pow_mul {f : ℝ → ℂ} {n : ℕ} {x : ℝ} {L : ℂ}
      (hmom : ∀ m < n, Integrable fun t : ℝ => (t : ℂ) ^ m * f t)
      (hf : ∀ m ≤ n, MemLp (fun t : ℝ => (t : ℂ) ^ m * f t) 2)
      (h : HasHilbertTransformAt f L x) :
      HasHilbertTransformAt (fun t : ℝ => (t : ℂ) ^ n * f t)
        ((x : ℂ) ^ n * L - π⁻¹ * ∑ k ∈ Finset.range n,
          (x : ℂ) ^ k * ∫ t, (t : ℂ) ^ (n - 1 - k) * f t) x := by sorry
  ```
  (pointwise the identity needs only absolute convergence of the truncations of $t^mf$, which
  the `MemLp` hypotheses give by 8.1(a); the synopsis's single exponent $p$ is one choice.)
  (`translateL2`, `dilateL2`, `reflectL2` are the obvious `LinearIsometryEquiv`s on `Lp`; check
  whether Mathlib already has `Lp.compMeasurePreserving` forms and use those.)
  *Present.* Nothing; TauCeti's multiplier definition is the ingredient.
  *Route.* Pointwise rules: change of variables in the truncated integrals (S). Even/odd
  formulas: fold the truncation (S). Uniqueness: a translation-invariant bounded operator on
  $L^2$ is a Fourier multiplier $m\in L^\infty$ (needs the $L^2$ characterization of
  translation-invariant operators — not in Mathlib; M–L), dilation invariance makes $m$
  constant on each half-line, reflection forces the odd combination; the $L^p$ version via
  density in $L^2\cap L^p$. Moments: algebra on truncations plus 8.2 (S). Convolution: on $L^2$ by
  multipliers, then extend (M).
  *Size.* M overall; the operator uniqueness statement alone is M–L.

* **8.11. Bedrosian, Tricomi and Poincaré–Bertrand.** [Family: 8.11, 8.12; Cotlar in 8.4 is a
  corollary.] (Bedrosian) $f,g\in L^2$, $a>0$, $\hat f=0$ a.e. on $|\xi|>a$, $\hat g=0$ a.e. on
  $|\xi|<a$: then $H(fg)=f\,Hg$ a.e. (Tricomi) $f\in L^{p_1}$, $g\in L^{p_2}$, $p_1,p_2>1$,
  $1/p_1+1/p_2<1$: $H(f\,Hg+g\,Hf)=Hf\,Hg-fg$ a.e.; if moreover $Hf=\alpha f$, $Hg=\beta g$,
  $\alpha+\beta\ne0$, then $H(fg)=\frac{\alpha\beta-1}{\alpha+\beta}fg$. (8.12) For
  $\varphi_1\in L^p$, $\varphi_2\in L^q$, $1<p,q<\infty$, $1/p+1/q=1$, a.e. in $t$: the iterated
  principal values satisfy the Poincaré–Bertrand interchange formula of the synopsis with the
  extra term $-\varphi_1(t)\varphi_2(t)$.
  *Lean shape.*
  ```lean
  theorem hilbertTransform_mul_of_fourier_support {f g : ℝ → ℂ} (hf : MemLp f 2)
      (hg : MemLp g 2) {a : ℝ} (ha : 0 < a)
      (hfs : ∀ᵐ ξ, a < |ξ| → 𝓕 (hf.toLp f) ξ = 0) (hgs : ∀ᵐ ξ, |ξ| < a → 𝓕 (hg.toLp g) ξ = 0) :
      hilbertTransform (f * g) =ᵐ[volume] f * hilbertTransform g := by sorry

  theorem hilbertTransform_tricomi {p₁ p₂ : ℝ≥0∞} (h₁ : 1 < p₁) (h₂ : 1 < p₂)
      (h₁' : p₁ ≠ ∞) (h₂' : p₂ ≠ ∞) (h : p₁⁻¹ + p₂⁻¹ < 1) {f g : ℝ → ℂ}
      (hf : MemLp f p₁) (hg : MemLp g p₂) :
      hilbertTransform (f * hilbertTransform g + g * hilbertTransform f) =ᵐ[volume]
        hilbertTransform f * hilbertTransform g - f * g := by sorry
  ```
  and a Poincaré–Bertrand statement with the inner principal value written as
  `hilbertTransform (fun x => φ₁ x / (x - t) ...)` — note the inner integral in the second
  term of 8.12 is a principal value at $x=t$ and at $x=y$ simultaneously; state it through the
  partial-fraction form proved below rather than as a raw double limit.
  *Present.* Nothing.
  *Route.* Bedrosian: Fourier support of $fg$ and multiplier on $L^2$ (S–M; $fg\in L^1$, so work
  with $\widehat{fg}=\hat f*\hat g$, which needs the $L^2\times L^2\to L^1$ convolution theorem).
  Tricomi: for Schwartz $f,g$, $(f+iHf)(g+iHg)$ is the boundary value of a product of $H^2$-type
  functions, so its $H$ is $-i$ times itself (8.8); take real and imaginary parts; extend by
  Hölder and 8.4 continuity. Poincaré–Bertrand: by the partial fraction
  $\frac1{(x-t)(y-x)}=\frac1{y-t}(\frac1{x-t}+\frac1{y-x})$ the inner integral is
  $(Kf(t)-Kf(y))/(y-t)$ with $K=-H$, which reduces the formula to Tricomi; the interchange
  itself is the hard measure-theoretic point. The hypothesis $1/p+1/q=1$ (rather than $<1$) is
  King's; verify that the products are handled in $L^1$ via 8.2 before formalizing.
  *Size.* M (Bedrosian, Tricomi); L for the literal Poincaré–Bertrand interchange.

* **8.13. Eigenfunctions and Riesz projections.** On $L^2(\mathbb R,\mathbb C)$ the spectrum of
  $H$ is $\{i,-i\}$, both eigenvalues of infinite multiplicity; $P_\pm=\frac12(I\pm iH)$ are
  complementary orthogonal projections with $\widehat{P_\pm f}=\mathbf 1_{\{\pm\xi>0\}}\hat f$
  and $H=-i(P_+-P_-)$; $\mathrm{range}\,P_+$ is the space of 8.8. The functions
  $\phi_n(x)=(1+ix)^n/(1-ix)^{n+1}$, $n\in\mathbb Z$, are a complete orthogonal system with
  $\|\phi_n\|_2=\sqrt\pi$, and $H\phi_n=-i\phi_n$ ($n\ge0$), $H\phi_n=i\phi_n$ ($n<0$).
  *Lean shape.*
  ```lean
  theorem spectrum_rieszTransform_real :
      spectrum ℂ (TauCeti.rieszTransform ℂ (1 : ℝ)) = {I, -I} := by sorry

  /-- `π^{-1/2} φₙ` as a Hilbert basis indexed by `ℤ`. -/
  theorem exists_orthonormal_cayley : ∃ v : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ n, ⇑(v n) =ᵐ[volume] fun t : ℝ =>
        ((√π)⁻¹ : ℂ) * ((1 + I * t) ^ n / (1 - I * t) ^ (n + 1))) ∧
      Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by sorry

  theorem hasHilbertTransformAt_cayley {n : ℤ} (x : ℝ) :
      HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1))
        ((if 0 ≤ n then -I else I) * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))) x := by sorry
  ```
  (`zpow` on `ℂ`; the `def` is a construction, so it carries no `sorry` in the final code: build
  it with `HilbertBasis.mk` from orthonormality and completeness.)
  *Present.* TauCeti: the circle Hardy space, `TauCeti.hardyBasis`, Riesz projection Fourier
  coefficients; $H^2=-I$ for $R_1$ (gives $\sigma\subseteq\{\pm i\}$).
  *Route.* Projections and spectrum: multiplier algebra with symbols $\mathbf 1_{\pm\xi>0}$ (S).
  Eigenvalue of $\phi_n$: the pole location and 8.8 (or a direct residue computation of the
  principal value, M). Completeness: the Cayley map $x\mapsto(x-i)/(x+i)$ carries
  $L^2(\mathbb R,dx)$ unitarily onto $L^2(\mathbb T)$ with weight, sending $\phi_n$ to a multiple
  of $e^{in\theta}$; then Mathlib's `fourierBasis` (M).
  *Size.* M.

* **8.14. Conjugate function on the circle.** For $f\in L^1(\mathbb T)$,
  $\mathbb T=\mathbb R/2\pi\mathbb Z$, the principal value
  $\tilde f(x)=\frac1{2\pi}\mathrm{p.v.}\int_{-\pi}^\pi f(x-s)\cot\frac s2ds$ exists a.e.; on
  $L^2(\mathbb T)$ (and on trigonometric polynomials) $c_m(\tilde f)=-i\,\mathrm{sgn}(m)c_m(f)$,
  so $\widetilde{\cos n\theta}=\sin n\theta$, $\widetilde{\sin n\theta}=-\cos n\theta$ ($n\ge1$),
  $\tilde1=0$. For $f\in L^p(\mathbb T)$, $1<p<\infty$: $\tilde{\tilde f}=-f+c_0(f)$, and
  $\|f\mapsto\tilde f\|_{L^p\to L^p}=A_p$ (8.4). The $L^p$ boundedness is equivalent to $L^p$
  convergence of Fourier partial sums for every $f\in L^p(\mathbb T)$. The conjugate Poisson
  kernel $2r\sin s/(1-2r\cos s+r^2)\to\cot(s/2)$ as $r\to1-$.
  *Lean shape.*
  ```lean
  theorem fourierCoeff_circleConjugateL2 (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      (m : ℤ) : fourierCoeff (circleConjugateL2 f) m = -I * (Int.sign m : ℂ) * fourierCoeff f m
  theorem ae_circleConjugate_eq_circleConjugateL2 ...  -- p.v. form agrees a.e. on L²
  theorem norm_circleConjugateLp {p : ℝ} (hp : 1 < p) : ‖circleConjugateLp p‖ = pichoridesConstant p
  theorem tendsto_eLpNorm_partialFourierSum_sub {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) ... :
      Tendsto (fun N : ℕ => eLpNorm (fourierPartialSum N f - f) p) atTop (𝓝 0)
  ```
  *Present.* Mathlib: `fourierCoeff`, `fourierBasis`, `hasSum_fourier_series_L2`, the
  Herglotz–Riesz kernel `herglotzRieszKernel`. TauCeti: `TauCeti.hardySubmodule`,
  `TauCeti.fourierCoeff_hardySubmodule_starProjection`. Nothing on $L^p$, $p\ne2$.
  *Route.* $L^2$ part: define via the Hardy projection, coefficients from TauCeti (S). p.v. form
  and a.e. existence: compare $\frac12\cot\frac s2$ with $1/s$ (bounded difference on
  $[-\pi,\pi]$) and transfer 8.2 from the line (M). $L^p$ boundedness with the same constant:
  transference (the circle norm $\le$ line norm by Zygmund/Marcinkiewicz transference, and
  $\ge$ by blowing up); the norm equality is the hard step. Partial sums: the standard
  modulation identity $S_N=\frac12(e_{-N}\tilde{}(e_N\cdot)\ldots)$ (M).
  *Size.* L; $L^p$ theory on the circle with the sharp constant is a second development
  parallel to 8.4.

* **8.15. Elementary pairs.** For $a>0$, $b>0$, $a'<b'$, $\alpha\in\mathbb R\setminus\{0\}$:
  $H\big(\frac b{b^2+x^2}\big)=\frac x{b^2+x^2}$, $H\big(\frac x{b^2+x^2}\big)=-\frac b{b^2+x^2}$,
  $H\mathbf 1_{[a',b']}(x)=\pi^{-1}\log(|x-a'|/|x-b'|)$ for $x\ne a',b'$ (inside the interval too),
  $H\big(\frac{\sin\pi x}{\pi x}\big)=\frac{1-\cos\pi x}{\pi x}$,
  $H((x+i\alpha)^{-1})=-i\,\mathrm{sgn}(\alpha)(x+i\alpha)^{-1}$, all pointwise as principal values;
  $H(\cos ax)=\sin ax$, $H(\sin ax)=-\cos ax$, $H(e^{iax})=-ie^{iax}$, $H1=0$ as limits of symmetric
  truncations $\lim_{R\to\infty}$ of $\frac1\pi\int_{\varepsilon\le|x-y|\le R}$, or as tempered
  distributions.
  *Lean shape.*
  ```lean
  theorem hasHilbertTransformAt_indicator_Icc {a b x : ℝ} (hab : a < b) (ha : x ≠ a)
      (hb : x ≠ b) :
      HasHilbertTransformAt ((Icc a b).indicator (1 : ℝ → ℝ))
        (π⁻¹ * Real.log (|x - a| / |x - b|)) x := by sorry

  theorem hasHilbertTransformAt_sinc (x : ℝ) :
      HasHilbertTransformAt (fun t => Real.sinc (π * t))
        (if x = 0 then 0 else (1 - Real.cos (π * x)) / (π * x)) x := by sorry

  theorem hasHilbertTransformAt_inv_add_mul_I {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
      HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + α * I)⁻¹)
        (-I * Real.sign α * ((x : ℂ) + α * I)⁻¹) x := by sorry
  ```
  and for the bounded oscillatory pairs a predicate
  `HasHilbertTransformAtSymm f L x := Tendsto (fun p : ℝ × ℝ => π⁻¹ • ∫ y in {y | p.1 ≤
  |x - y| ∧ |x - y| ≤ p.2}, …) (𝓝[>] 0 ×ˢ atTop) (𝓝 L)`.
  *Present.* TauCeti `ae_rieszTransform_indicatorConstLp_eq_log_smul`: the indicator pair a.e.
  off the interval. The value at $x=0$ in the sinc pair is $0$ (odd extension), which the
  synopsis leaves implicit.
  *Route.* Direct computation of truncated integrals with explicit primitives
  (`integral_inv`, `Real.log`, arctan) and limits; sinc via 8.1(b)-style odd difference or via
  8.3 and $\widehat{\mathrm{sinc}}=\mathbf 1_{[-1/2,1/2]}$; $(x+i\alpha)^{-1}$ via 8.8 or residues.
  The trigonometric pairs: explicit $\int\sin(ay)/y$ (Dirichlet integral, Mathlib
  `integral_sin_div_mul…`/TauCeti sine integral) for the symmetric double limit.
  *Size.* S–M; elementary but numerous.

* **8.16. Special-function pairs.** For $a>0$: $H(e^{-ax^2})(x)=\frac2{\sqrt\pi}F(\sqrt ax)
  =2\sqrt{a/\pi}\,x\,{}_1F_1(1;\frac32;-ax^2)$ with Dawson's $F$;
  $H[J_0(a\cdot)]=\mathbf H_0(a\cdot)$,
  $H[\mathbf H_0(a\cdot)]=-J_0(a\cdot)$; for $\mathrm{Re}\,\nu>-\frac12$,
  $H[|t|^{-\nu}J_\nu(a|t|)](x)=\mathrm{sgn}(x)|x|^{-\nu}\mathbf H_\nu(a|x|)$; for
  $-\frac12<\mathrm{Re}\,\nu<\frac12$, $H[|t|^\nu Y_\nu(a|t|)](x)=-\mathrm{sgn}(x)|x|^\nu
  J_\nu(a|x|)$ and $H[\mathrm{sgn}(t)|t|^\nu J_\nu(a|t|)](x)=|x|^\nu Y_\nu(a|x|)$ ($x\ne0$); for
  $f=e^{-at}\mathbf 1_{[0,\infty)}$, $Hf(x)=\pi^{-1}e^{-ax}\mathrm{Ei}(ax)$ ($x>0$) and
  $-\pi^{-1}e^{a|x|}E_1(a|x|)$ ($x<0$); for $f=\mathbf 1_{[0,\infty)}/(1+t)$,
  $Hf(x)=\log x/(\pi(1+x))$ ($x>0$). (All principal values exist at every stated $x$; the
  $J_0$, $\mathbf H_0$ inputs lie in $L^p$ only for $p>2$, which 8.1(a) covers.)
  *Lean shape.*
  ```lean
  theorem hasHilbertTransformAt_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
      HasHilbertTransformAt (fun t : ℝ => (Real.exp (-a * t ^ 2) : ℂ))
        (2 / √π * TauCeti.dawson (√a * x)) x := by sorry

  theorem hasHilbertTransformAt_rpow_neg_besselJ {ν : ℂ} (hν : -1 / 2 < ν.re) {a : ℝ}
      (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
      HasHilbertTransformAt (fun t : ℝ => (|t| : ℂ) ^ (-ν) * Complex.besselJ ν (a * |t|))
        (Real.sign x * (|x| : ℂ) ^ (-ν) * struveH ν (a * |x|)) x := by sorry
  ```
  and analogues for $Y_\nu$, Ei, $E_1$ (`Complex.upperIncompleteGamma 0`) and $1/(1+t)$.
  *Present.* `TauCeti.dawson` and `Complex.besselJ`; in lean-DLMF (sorry-free closures unless
  noted): `DLMF.Struve.struveH`, `DLMF.Bessel.besselY`, `DLMF.Confluent.Real.expIntegralEi`,
  `DLMF.Confluent.kummerM`, `DLMF.Bessel.besselJ_eq_poisson_integral` (Poisson integral, closure
  OK); `DLMF.Struve.struveH_eq_poisson` (closure contains a sorry in
  `DLMF.Hypergeometric.Asymptotics`), `DLMF.Confluent.dawsonF_eq_kummerM` (same caveat). No
  Hilbert pairs anywhere.
  *Route.* Bessel–Struve: Poisson integrals $|t|^{-\nu}J_\nu(a|t|)=c\int_0^1(1-s^2)^{\nu-1/2}
  \cos(ats)ds$ and the same with $\sin$ for $\mathbf H_\nu$, then $H\cos=\sin$ (8.15) under the
  $s$-integral (Fubini with the symmetric-truncation form, since the $\cos$ pair is not an
  $L^p$ statement) — M; the $Y_\nu$ pairs follow from $H^2=-I$ on $L^p$ (8.3(b)) once
  $Y_\nu$'s integral representation is available. Gaussian: $\widehat{e^{-ax^2}}$ and the
  multiplier, or the ODE $u'=1-2xu$ of Dawson (`TauCeti` has $F'=1-2zF$). Exponential pairs:
  substitution and the definition of Ei/E₁ as principal value / incomplete gamma.
  *Size.* M; depends on porting Struve, $Y_\nu$ and Ei with their integral representations.

**Not selected.** None; 8.10 is in family 8.9 and 8.12 in family 8.11.

## 9. The Stieltjes transform and the finite Hilbert transform

Mathlib's `MeasureTheory.resolventTransform` is the Cauchy–Stieltjes transform of a measure,
holomorphic off the support for finite measures. TauCeti adds Stieltjes inversion in interval
form, atoms, uniqueness and the moment expansion for finite measures on $\mathbb R$, and a
theory of Stieltjes functions $a/t+b+\int(t+x)^{-1}d\mu$ for positive measures on $[0,\infty)$:
holomorphic extension (`TauCeti.stieltjesExtension`), derivatives, $S=\mathcal L\circ\mathcal L$,
uniqueness, invariance under $f(1/t)/t$; Euler's beta integrals give the power pairs at real
arguments. The sibling lean-DLMF has, all proved with sorry-free import closures,
`DLMF.AlgebraicAnalytic.stieltjesTransform f s = ∫ t in Ioi 0, f t / (s + t)` (Bochner, $\rho=1$)
with holomorphy and the derivative formula on the slit plane under absolute convergence at one
real point (`differentiableOn_stieltjesTransform`, `iteratedDeriv_stieltjesTransform`), the jump
inversion under absolute convergence (`tendsto_stieltjesTransform_jump`, which is 9.5 in
DLMF's normalization, identical to SFIT's), $S=\mathcal L(\mathcal Lf)$ for $\mathrm{Re}\,s>0$
(`stieltjesTransform_eq_laplace_laplace`), the power pair for complex $\beta$ and $z$
(`DLMF.AlgebraicAnalytic.integral_cpow_sub_one_div_add`), the principal-value Mellin pair
$(1-x)^{-1}\mapsto\pi\cot\pi s$ (`tendsto_mellin_inv_one_sub_pv`, `Transforms/MellinTable`), and
DLMF §2.6's exact-remainder asymptotic expansions of $Sf$
(`DLMF.AsymptoticApproximations.stieltjesTransform_eq_of_lt_one`, `…_eq_of_eq_one`, with
coefficients from an analytic Mellin continuation). Neumann's integral
$Q_n(z)=\frac12\int_{-1}^1P_n(t)/(z-t)dt$ off $(-\infty,1]$ is
`DLMF.Legendre.legendreQ_nat_eq_integral` (own proof sorry-free, but its import closure contains
a sorry in `DLMF.OrthogonalPolynomials.Topics`). Missing everywhere: the generalized transform
$S_\rho$, conditionally convergent (improper) Stieltjes integrals, Widder's real inversion, the
Abelian–Tauberian theorems for $S_\rho$, the finite Hilbert transform and all its theory, and
most pairs. The section needs the Stieltjes definitions below and the Hilbert definitions of
section 8.

Sources: [mathematical synopsis](SYNOPSIS.md#9-the-stieltjes-transform-and-the-finite-hilbert-transform); [coverage inventory](STRUCTURE.md#9-the-stieltjes-transform-and-the-finite-hilbert-transform).

**Definitions needed.**

- `SFIT.HasStieltjesTransform (ρ : ℂ) (f : ℝ → E) (s : ℂ) (L : E) : Prop :=
  Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ) • f t) atTop (𝓝 L)`, for
  `[NormedAddCommGroup E] [NormedSpace ℂ E]`: the improper integral of the synopsis. The
  improper form is required: $\sin(k\sqrt t)/(t+z)$ (9.10) is not Lebesgue integrable, so a
  Bochner definition would give the junk value `0` there.
- `SFIT.stieltjesTransform (ρ : ℂ) (f : ℝ → E) (s : ℂ) : E`, the limit where it exists and `0`
  otherwise (same pattern as `hilbertTransform`), with
  `stieltjesTransform_eq_integral : IntegrableOn (fun t => (s + t) ^ (-ρ) • f t) (Ioi 0) →
  stieltjesTransform ρ f s = ∫ t in Ioi 0, (s + t) ^ (-ρ) • f t` (Mathlib
  `intervalIntegral_tendsto_integral_Ioi`). Notation $Sf$ = `stieltjesTransform 1`. Bridges:
  `stieltjesTransform 1 f s = DLMF.AlgebraicAnalytic.stieltjesTransform f s` under absolute
  convergence (for $s+t\in$ slit plane, `(s + t) ^ (-1 : ℂ) = (s + t)⁻¹`), and to
  `TauCeti.stieltjesExtension μ 0 0` for positive measures. On the cut $s\in(-\infty,0]$ the
  power $(s+t)^{-\rho}$ is Mathlib's principal `cpow` (with `0 ^ (-ρ) = 0` for $\rho\ne0$);
  theorems assume `s ∈ Complex.slitPlane`.
- `SFIT.stieltjesTransformMeasure (ρ : ℂ) (μ : Measure ℝ) (s : ℂ) : ℂ`, the improper
  Lebesgue–Stieltjes version $\lim_R\int_{[0,R]}(s+t)^{-\rho}d\mu$ for a locally finite measure
  $\mu$ on $[0,\infty)$ (nondecreasing $\alpha$, $d\alpha=\mu$, including the atom at $0$);
  signed $\alpha$ of locally bounded variation is the difference of two such (state theorems
  for `μ₁ - μ₂` data rather than introducing signed measures). Use Mathlib's
  `StieltjesFunction.measure` to pass from $\alpha$ to $\mu$.
- `SFIT.finiteHilbertTransform (f : ℝ → E) : ℝ → E :=
  hilbertTransform ((Ioo (-1 : ℝ) 1).indicator f)`, exactly the synopsis's
  $H(f\mathbf 1_{(-1,1)})|_{(-1,1)}$; values outside $(-1,1)$ are those of $H$ (harmless; all
  theorems restrict to $x\in(-1,1)$). $L^p(-1,1)$ is
  `MemLp f p (volume.restrict (Ioo (-1) 1))`. All value statements use `HasHilbertTransformAt`
  for the indicator, because `finiteHilbertTransform … x = 0` would otherwise be satisfied by
  the junk value.
- Legendre $P_n$ on $[-1,1]$: lean-DLMF's `DLMF.Legendre.legendrePolynomial (n : ℕ) : ℝ[X]`
  `= (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ) |>.comp ((1 - X) / 2)`, with
  special values in `SFIT.Stieltjes.Basic.FiniteHilbert` (`eval_one_legendrePolynomial`). The Ferrers function
  $\mathsf Q_n$ on $(-1,1)$ can be defined by Neumann's formula itself (9.13 then becomes the
  closed form), or ported as `DLMF.Legendre.ferrersQ n 0`.

* **9.1. Convergence and analyticity of $S_\rho$.** Let $\rho>0$ (or $\rho\in\mathbb C$,
  $\mathrm{Re}\,\rho>0$, if the proof permits) and $\alpha$ of bounded variation on every
  $[0,R]$, $\alpha(0)=0$ (densities $f\in L^1_{\rm loc}[0,\infty)$ are the case
  $\alpha=\int_0^tf$). If $S_\rho\alpha(s_0)$ converges (improperly) for one
  $s_0\in\mathbb C\setminus(-\infty,0]$, then it converges for every $s$ in the slit plane,
  locally uniformly; $S_\rho\alpha$ is holomorphic there with
  $\frac{d^k}{ds^k}S_\rho\alpha=(-1)^k(\rho)_kS_{\rho+k}\alpha$; and $\alpha(t)=o(t^\rho)$ as
  $t\to\infty$. Conversely $\alpha(t)=O(t^{\rho-\delta})$, $\delta>0$, implies convergence.
  $S_\rho\mathbf 1_{(0,\infty)}(s)=s^{-\rho}$ (atom at $0$); for real nondecreasing $\alpha$ with
  $0$ a point of increase, $0$ is a singular point (no holomorphic extension to a neighbourhood
  of $0$).
  *Lean shape.*
  ```lean
  theorem HasStieltjesTransform.exists_of_mem_slitPlane {ρ : ℂ} (hρ : 0 < ρ.re) {f : ℝ → E}
      (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : E}
      (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) {s : ℂ}
      (hs : s ∈ slitPlane) : ∃ L', HasStieltjesTransform ρ f s L' := by sorry

  theorem differentiableOn_stieltjesTransform … :
      DifferentiableOn ℂ (stieltjesTransform ρ f) slitPlane := by sorry

  theorem iteratedDeriv_stieltjesTransform … (k : ℕ) (hs : s ∈ slitPlane) :
      iteratedDeriv k (stieltjesTransform ρ f) s =
        ((-1) ^ k * (ascPochhammer ℂ k).eval ρ) • stieltjesTransform (ρ + k) f s := by sorry

  theorem isLittleO_integral_of_hasStieltjesTransform … :
      (fun t => ∫ u in (0 : ℝ)..t, f u) =o[atTop] fun t : ℝ => t ^ ρ.re := by sorry
  ```
  plus measure versions and `isBigO … → ∃ L, HasStieltjesTransform …`.
  *Present.* lean-DLMF (proved): holomorphy and derivatives for $\rho=1$ under absolute
  convergence at a real point. TauCeti: positive measures, $\rho=1$
  (`analyticOnNhd_stieltjesExtension`, `iteratedDeriv_integral_inv_add`,
  `integrable_stieltjesWeight_of_integrable_div`).
  *Route.* Widder's argument: with $A(t)=\int_0^t(s_0+u)^{-\rho}d\alpha(u)$ bounded and
  convergent, integrate by parts $\int(s+t)^{-\rho}d\alpha=\int\big(\frac{s_0+t}{s+t}\big)^\rho dA$;
  the factor has total variation $O(1)$ on $[0,\infty)$ locally uniformly in $s$, giving
  convergence and local uniformity; holomorphy and derivatives from locally uniform limits
  (Mathlib `TendstoLocallyUniformlyOn.differentiableOn`, `iteratedDeriv` of a locally uniform
  limit). $o(t^\rho)$ by integrating back. Singular point at $0$: Pringsheim-type argument
  for positive measures (Taylor coefficients at $s=1$ are positive-type), M.
  *Size.* M; integration by parts against BV functions on $[0,\infty)$ is the technical core.

* **9.2. Iterated Laplace representation.** **Corrected hypothesis** (see corrections file):
  if $f$ is locally integrable on $[0,\infty)$ and $f(t)=O(t^a)$ as $t\to\infty$ for some
  $a<\rho-1$, then for $\mathrm{Re}\,s>0$,
  $S_\rho f(s)=\Gamma(\rho)^{-1}\int_0^\infty x^{\rho-1}e^{-sx}\mathcal Lf(x)\,dx$; in particular
  $Sf=\mathcal L(\mathcal Lf)$. More generally, if $S_\rho\alpha(s)$ converges, then
  $S_\rho\alpha(s)=\int_0^\infty x^{\rho-1}g(x)e^{-sx}dx$ for $\mathrm{Re}\,s>0$ with
  $g(x)=\Gamma(\rho)^{-1}\int_0^\infty e^{-xt}d\alpha(t)$. Conversely, if the Laplace–Stieltjes
  integral $g(x)$ converges for every $x>0$ and $\int_0^\infty x^{\rho-1}g(x)e^{-sx}dx$ converges
  for $\mathrm{Re}\,s>0$, that function extends holomorphically to the slit plane as $S_\rho\alpha$.
  (With only $a<\rho$ the statement fails: $\rho=1$, $f\equiv1$, $a=0$ gives a divergent $Sf$.)
  *Lean shape.*
  ```lean
  theorem stieltjesTransform_eq_integral_laplace {ρ : ℂ} (hρ : 0 < ρ.re) {f : ℝ → ℂ}
      (hf : LocallyIntegrableOn f (Ici 0)) {a : ℝ} (ha : a < ρ.re - 1)
      (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
      stieltjesTransform ρ f s = (Complex.Gamma ρ)⁻¹ *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (ρ - 1) * cexp (-s * x) *
          ∫ t in Ioi (0 : ℝ), cexp (-(x * t : ℂ)) * f t := by sorry
  ```
  (Mathlib has no Laplace transform at the pin, so the inner integral is written out; use the
  SFIT section 4 definition once it exists) and the measure form with improper convergence.
  *Present.* lean-DLMF `stieltjesTransform_eq_laplace_laplace` ($\rho=1$, absolute convergence);
  TauCeti `RepresentsLaplaceOnIoi.integral_exp_neg_mul_mul` ($\rho=1$, positive measures).
  *Route.* Euler's integral $(s+t)^{-\rho}=\Gamma(\rho)^{-1}\int_0^\infty x^{\rho-1}e^{-(s+t)x}dx$
  (Mathlib `Complex.Gamma_eq_integral` after scaling, principal powers with $\mathrm{Re}(s+t)>0$)
  and Fubini under the corrected hypothesis (S). Measure/conditional version: Abel summation
  against $A(t)$ as in 9.1 (M). Converse: 9.1 applied after identifying $g$ (M).
  *Size.* M.

* **9.3. Relations with the Hilbert and Mellin transforms.** Let $f$ vanish on $(-\infty,0)$.
  (a) For $x>0$, if $Sf(x)$ converges then $Sf(x)=-\pi Hf(-x)$ (the truncation at $-x$ is
  inactive for small $\varepsilon$, so the principal value exists). (b) For $x>0$ at which
  $Hf(x)$ exists and $f$ is, say, continuous at $x$ (so that both one-sided boundary values
  exist), $Hf(x)=-\frac1{2\pi}(Sf(xe^{i\pi})+Sf(xe^{-i\pi}))$ with
  $Sf(xe^{\pm i\pi})=\lim_{\varepsilon\to0+}Sf(-x\pm i\varepsilon)$. (c) For $0<\mathrm{Re}\,s<1$
  and absolutely convergent integrals, $\mathcal M[Sf](s)=\frac\pi{\sin\pi s}\mathcal Mf(s)$ and
  $\mathcal M[Hf|_{(0,\infty)}](s)=-\cot(\pi s)\mathcal Mf(s)$.
  *Lean shape.*
  ```lean
  theorem hasHilbertTransformAt_neg_of_hasStieltjesTransform {f : ℝ → ℂ}
      (h0 : ∀ t < 0, f t = 0) {x : ℝ} (hx : 0 < x) {L : ℂ}
      (h : HasStieltjesTransform 1 f x L) : HasHilbertTransformAt f (-(π : ℂ)⁻¹ * L) (-x)

  theorem mellin_stieltjesTransform {f : ℝ → ℂ} {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
      (hf : MellinConvergent f s) (hS : MellinConvergent (fun x => stieltjesTransform 1 f x) s)
      (habs : Integrable (fun p : ℝ × ℝ => …) …) :
      mellin (fun x => stieltjesTransform 1 f x) s = π / Complex.sin (π * s) * mellin f s

  theorem mellin_hilbertTransform_Ioi … :
      mellin (fun x => hilbertTransform f x) s = -Complex.cot (π * s) * mellin f s
  ```
  The absolute-convergence hypothesis for the Hilbert–Mellin pair must be stated on the double
  integral away from the diagonal plus a principal-value domination; the cleanest honest form
  assumes $f\in C_c^1(0,\infty)$ first and extends.
  *Present.* lean-DLMF: `integral_cpow_sub_one_div_add` (the kernel integral for $Sf$),
  `tendsto_mellin_inv_one_sub_pv` (the $\pi\cot\pi s$ kernel), DLMFMathlib `CauchyBoundary`
  (Plemelj-type boundary limits of Cauchy integrals: `tendsto_integral_Ioi_div_sub_add_sign_mul_I`).
  *Route.* (a) definition chase (S). (b) Plemelj on the half-line: port the DLMFMathlib
  boundary-limit lemmas (M). (c) Fubini plus the two kernel integrals; the Hilbert case needs
  an interchange of principal value and Mellin integral (M).
  *Size.* M.

* **9.4. Uniqueness.** (a) If $S_\rho f$ and $S_\rho g$ converge absolutely at some point and
  agree on the slit plane (or on $(0,\infty)$, equivalently by 9.1), then $f=g$ a.e. on
  $(0,\infty)$. (b) If $\alpha$ is of bounded variation on every $[0,R]$, normalized
  ($\alpha(0)=0$, $\alpha(t)=\frac12(\alpha(t+)+\alpha(t-))$), $S\alpha$ converges, and
  $S\alpha(s_0+nl)=0$ for some $s_0,l>0$ and all $n\in\mathbb N$, then $\alpha\equiv0$.
  *Lean shape.*
  ```lean
  theorem ae_eq_of_stieltjesTransform_eq {ρ : ℂ} (hρ : 0 < ρ.re) {f g : ℝ → E}
      (hf : IntegrableOn (fun t => (1 + t) ^ (-ρ.re) • f t) (Ioi 0)) (hg : …)
      (h : ∀ x : ℝ, 0 < x → stieltjesTransform ρ f x = stieltjesTransform ρ g x) :
      f =ᵐ[volume.restrict (Ioi 0)] g := by sorry
  ```
  and (b) for `μ₁ μ₂ : Measure ℝ` with locally finite mass and the progression hypothesis,
  conclusion `μ₁.restrict (Ici 0) = μ₂.restrict (Ici 0)`.
  *Present.* TauCeti `TauCeti.Measure.ext_of_integral_inv_add_eventuallyEq` (positive measures,
  agreement near $1$).
  *Route.* (a): by 9.1 the transforms agree on the slit plane; the jump formula 9.5 (or the
  Stieltjes inversion of TauCeti after reflection) recovers $f$ a.e. — or reduce through 9.2 to
  injectivity of the Laplace transform (S–M). (b): $S\alpha=\mathcal L(\mathcal L\alpha)$ (9.2),
  then Lerch's theorem: a Laplace transform vanishing on an arithmetic progression vanishes
  identically (substitute $u=e^{-lx}$ and use Weierstrass/Müntz density on $[0,1]$), then
  Laplace injectivity; the normalization makes $\alpha$ determined pointwise.
  *Size.* M; Lerch's theorem is the one real lemma, possibly shared with section 4.

* **9.5. Inversion by the jump across the cut.** Let $f$ be integrable on every $[0,T]$ and let
  $Sf(x)$ converge (improperly) for $x>0$. Then $Sf$ is defined on the slit plane, and at every
  $x>0$ where $f(x\pm0)$ exist,
  $\lim_{\varepsilon\to0+}\frac{Sf(-x-i\varepsilon)-Sf(-x+i\varepsilon)}{2\pi i}
  =\frac{f(x+0)+f(x-0)}2$.
  *Lean shape.*
  ```lean
  theorem tendsto_stieltjesTransform_jump {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
      (hS : ∀ x : ℝ, 0 < x → ∃ L, HasStieltjesTransform 1 f x L) {x : ℝ} (hx : 0 < x)
      {fp fm : ℂ} (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) :
      Tendsto (fun ε : ℝ => (stieltjesTransform 1 f (-x - ε * I) -
          stieltjesTransform 1 f (-x + ε * I)) / (2 * π * I)) (𝓝[>] 0)
        (𝓝 ((fp + fm) / 2)) := by sorry
  ```
  *Present.* Proved in lean-DLMF as `DLMF.AlgebraicAnalytic.tendsto_stieltjesTransform_jump`
  with the stronger hypothesis $\int_0^\infty|f|/(1+t)<\infty$ (same normalization and
  conclusion). TauCeti: interval-averaged inversion and atoms for finite measures on
  $\mathbb R$.
  *Route.* Port (S); then remove absolute convergence: split $f=f\mathbf 1_{[0,2x]}+f\mathbf
  1_{(2x,\infty)}$; the first part is the ported case, the second is holomorphic across
  $-x$ by 9.1 (its transform converges at $s=x$ and the kernel is regular near $-x$), so its
  jump is $0$ (S–M).
  *Size.* S–M.

* **9.6. Widder's real inversion formula.** Under the hypotheses of 9.5, at every Lebesgue
  point $t>0$ of $f$,
  $f(t)=\lim_{k\to\infty}\frac{(-1)^{k-1}t^{k-1}}{k!(k-2)!}\frac{d^{2k-1}}{dt^{2k-1}}[t^kSf(t)]$
  ($k\ge2$), and the expression equals $\frac{(2k-1)!t^{k-1}}{k!(k-2)!}\int_0^\infty
  \frac{u^kf(u)}{(t+u)^{2k}}du$.
  *Lean shape.*
  ```lean
  theorem widderOperator_eq_integral … (k : ℕ) (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
      (-1) ^ (k - 1) * t ^ (k - 1) / (k ! * (k - 2)!) *
          iteratedDeriv (2 * k - 1) (fun u : ℝ => (u : ℂ) ^ k * stieltjesTransform 1 f u) t =
        (2 * k - 1)! * t ^ (k - 1) / (k ! * (k - 2)!) *
          ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * f u / ((t + u) ^ (2 * k)) := by sorry

  theorem tendsto_widderOperator {f : ℝ → ℂ} … {t : ℝ} (ht : 0 < t)
      (hleb : Tendsto (fun r => ⨍ u in Metric.ball t r, ‖f u - f t‖) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun k : ℕ => widderOp k f t) atTop (𝓝 (f t)) := by sorry
  ```
  *Present.* TauCeti `iteratedDeriv_integral_inv_add` (derivatives for positive measures);
  lean-DLMF `iteratedDeriv_stieltjesTransform`.
  *Route.* Derivative identity: differentiate under the integral (9.1) and the polynomial-
  division computation of $\partial_t^{2k-1}[t^k/(t+u)]$ (S). Limit: the kernel
  $K_k(t,u)=\frac{(2k-1)!t^{k-1}u^k}{k!(k-2)!(t+u)^{2k}}$ has mass $1$ (beta integral, TauCeti
  `integral_rpow_mul_one_add_rpow`) and concentrates at $u=t$; approximate-identity argument at
  Lebesgue points, with the tail controlled by the convergence of $Sf$ (M).
  *Size.* M.

* **9.8. Abelian and Tauberian theorems.** Let $\alpha(0)=0$, $0<\gamma\le\rho$,
  $c=\Gamma(\rho)/(\Gamma(\gamma)\Gamma(\rho-\gamma+1))$, $S_\rho\alpha(s)$ convergent for $s>0$.
  Then for every $A$: $\limsup_{s\to\infty}|s^\gamma S_\rho\alpha(s)-A|\le
  \limsup_{t\to\infty}|\alpha(t)/(ct^{\rho-\gamma})-A|$, and likewise with $s,t\to0+$ (the
  Stieltjes kernel is scale invariant, so large $s$ pairs with large $t$). Also
  $s^{\rho+n}\frac{d^n}{ds^n}S_\rho\alpha(s)\to(-1)^n(\rho)_n\alpha(0+)$ as $s\to0+$. Tauberian:
  if $f\in L^1_{\rm loc}(0,\infty)$, $Sf$ converges, $f(t)>-K/t$ for $t>0$, and $sSf(s)\to A$ as
  $s\to\infty$, then $\int_0^\infty f$ converges (improperly) and equals $A$.
  *Lean shape.* Real $\rho$, $\gamma$ (the constants are real Gamma values):
  ```lean
  theorem limsup_abs_rpow_mul_stieltjes_sub_le {ρ γ : ℝ} (hγ : 0 < γ) (hγρ : γ ≤ ρ)
      (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0) (hconv : …) (A : ℝ) :
      limsup (fun s : ℝ => ((|s ^ γ * (stieltjesTransformMeasure ρ μ s).re - A| : ℝ) : EReal))
          atTop ≤
        limsup (fun t : ℝ => ((|μ.real (Icc 0 t) / (c ρ γ * t ^ (ρ - γ)) - A| : ℝ) : EReal))
          atTop := by sorry

  theorem tendsto_integral_of_stieltjes_tauberian {f : ℝ → ℝ}
      (hf : LocallyIntegrableOn f (Ioi 0)) (hS : ∀ s > (0 : ℝ), ∃ L, HasStieltjesTransform 1
        (fun t => (f t : ℂ)) s L) {K : ℝ} (hK : ∀ t > 0, -K / t < f t) {A : ℝ}
      (hA : Tendsto (fun s : ℝ => s * (stieltjesTransform 1 (fun t => (f t : ℂ)) s).re) atTop
        (𝓝 A)) :
      Tendsto (fun R => ∫ t in (0 : ℝ)..R, f t) atTop (𝓝 A) := by sorry
  ```
  (use `EReal`-valued `limsup` so that unbounded right sides are not junk; a real `limsup` of
  an unbounded function is `0` in Lean).
  *Present.* TauCeti `tendsto_integral_inv_add_atTop_nhds_zero` only. Section 5's Karamata
  machinery (when built) is related but for Laplace.
  *Route.* Abelian: write $S_\rho\alpha=\rho\int\alpha(t)(s+t)^{-\rho-1}dt$ (integration by parts,
  9.1), substitute $t=su$, and split $\alpha(su)=cA(su)^{\rho-\gamma}+$error; the beta integral
  gives the main term (S–M). Derivative statement similar. Tauberian: Widder VIII Thm 21-type
  proof by the Hardy–Littlewood one-sided condition, through 9.6's kernel or a direct
  Karamata-type polynomial approximation (M–L).
  *Size.* M (Abelian), L (Tauberian).

* **9.9. Asymptotic expansions at infinity.** (a) If the moments $m_k=\int_0^\infty t^kf$,
  $0\le k\le n$, converge (improperly), then for $x>0$
  $Sf(x)=\sum_{k<n}(-1)^km_kx^{-k-1}+\varepsilon_n(x)$ with
  $|\varepsilon_n(x)|\le x^{-n-1}\sup_{t>0}|\int_0^ts^nf(s)ds|$. (b) If $f$ is integrable near $0$,
  $0<\alpha<1$, and $\psi_k(t)=f(t)-\sum_{j<k}a_jt^{-j-\alpha}=O(t^{-k-\alpha})$ as $t\to\infty$
  for every $k$, then with $b_k=\int_0^\infty t^{k-1}\psi_k(t)dt$, for every $n\ge1$,
  $Sf(x)=\frac\pi{\sin\pi\alpha}\sum_{k<n}(-1)^ka_kx^{-k-\alpha}-\sum_{k=1}^n(-1)^kb_kx^{-k}
  +O(x^{-n-\alpha})$ as $x\to+\infty$.
  *Lean shape.*
  ```lean
  theorem norm_stieltjesTransform_sub_sum_le {f : ℝ → E} {n : ℕ} (hmom : ∀ k ≤ n,
      ∃ m, Tendsto (fun R => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ k • f t) atTop (𝓝 m)) {x : ℝ}
      (hx : 0 < x) :
      ‖stieltjesTransform 1 f x - ∑ k ∈ Finset.range n,
          ((-1 : ℂ) ^ k * (x : ℂ) ^ (-(k : ℂ) - 1)) • moment k f‖ ≤
        x ^ (-(n : ℝ) - 1) * ⨆ t > (0 : ℝ), ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n • f s‖ := by sorry
  ```
  (the real `⨆` is bounded here because the partial moments converge; prove `BddAbove`
  separately, or use `ℝ≥0∞`), and for (b) an `=O[atTop]` statement with the two sums.
  *Present.* lean-DLMF (proved): `stieltjesTransform_eq_of_lt_one` — the exact identity
  $Sf(z)=\frac\pi{\sin\pi\alpha}\sum(-1)^sa_sz^{-s-\alpha}-\sum(s-1)!c_sz^{-s}+R_n(z)$ under its
  `IsStieltjesExpansion`/`IsMellinContinuation` hypotheses, with $c_s$ defined from the Mellin
  continuation $M$; TauCeti's resolvent moment expansion off the real axis.
  *Route.* (a) Taylor expansion of $1/(x+t)$ and one integration by parts (S). (b) Port the
  DLMF identity, prove the remainder is $O(x^{-n-\alpha})$, and identify
  $(s-1)!\,c_s=(-1)^sb_s$ by evaluating the Mellin continuation at the integers (M); or prove
  directly by the subtraction $\psi_k$ and 9.10's power pair (M).
  *Size.* M.

* **9.10. Stieltjes and generalized Stieltjes transform pairs.** [Family: 9.10, 9.11.] For
  $z\in\mathbb C\setminus(-\infty,0]$, principal powers and logarithms, $a,k>0$, $\rho>0$:
  $S[t^{\beta-1}](z)=\frac\pi{\sin\pi\beta}z^{\beta-1}$ ($0<\mathrm{Re}\,\beta<1$);
  $S[\frac1{t+a}](z)=\frac{\log(z/a)}{z-a}$ (value $1/a$ at $z=a$); $S[e^{-at}](z)=e^{az}E_1(az)$;
  $S[\frac1{t^2+a^2}](z)=\frac1{z^2+a^2}(\frac{\pi z}{2a}-\log\frac za)$ (removable at $\pm ia$);
  $S[\sin(k\sqrt t)](z)=\pi e^{-k\sqrt z}$ (improper integral);
  $S[\frac{\cos(k\sqrt t)}{\sqrt t}](z)=\frac\pi{\sqrt z}e^{-k\sqrt z}$;
  $S_\rho[t^{\beta-1}](z)=\frac{\Gamma(\beta)\Gamma(\rho-\beta)}{\Gamma(\rho)}z^{\beta-\rho}$
  ($0<\mathrm{Re}\,\beta<\rho$); $S_\rho[e^{-at}](z)=a^{\rho-1}e^{az}\Gamma(1-\rho,az)$.
  *Lean shape.*
  ```lean
  theorem hasStieltjesTransform_cpow {β : ℂ} {ρ : ℝ} (h0 : 0 < β.re) (h1 : β.re < ρ)
      {z : ℂ} (hz : z ∈ slitPlane) :
      HasStieltjesTransform ρ (fun t : ℝ => (t : ℂ) ^ (β - 1))
        z (Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * z ^ (β - ρ)) := by sorry

  theorem hasStieltjesTransform_exp_neg {ρ : ℂ} {a : ℝ} (ha : 0 < a) {z : ℂ}
      (hz : z ∈ slitPlane) :
      HasStieltjesTransform ρ (fun t : ℝ => cexp (-(a * t : ℂ))) z
        ((a : ℂ) ^ (ρ - 1) * cexp (a * z) * Complex.upperIncompleteGamma (1 - ρ) (a * z)) := by
    sorry

  theorem hasStieltjesTransform_sin_sqrt {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ∈ slitPlane) :
      HasStieltjesTransform 1 (fun t : ℝ => (Real.sin (k * √t) : ℂ)) z
        (π * cexp (-k * z ^ (1 / 2 : ℂ))) := by sorry
  ```
  For the $\rho=1$, $e^{-at}$ case the right side should be checked against
  `Complex.upperIncompleteGamma 0` on the slit plane (TauCeti defines it there for every
  parameter); for $a z$ with $z$ in the slit plane, $az$ stays in the slit plane.
  *Present.* lean-DLMF `integral_cpow_sub_one_div_add` (first pair, complex $\beta$, $z$; proved);
  TauCeti `integral_rpow_div_add`, `integral_rpow_mul_one_add_rpow` (real cases at real
  points), `Complex.upperIncompleteGamma`.
  *Route.* Real $z>0$ by substitution and beta/incomplete-gamma integrals, then the identity
  theorem on the slit plane via 9.1 (S each). The $\sin(k\sqrt t)$ pair: substitution $t=u^2$
  and the classical $\int_{\mathbb R}u\sin(ku)/(u^2+z)du=\pi e^{-k\sqrt z}$ (contour integral or
  the cosine pair differentiated; TauCeti has Jordan's lemma infrastructure), with an improper
  integral (M).
  *Size.* S–M; the oscillatory pairs are the only non-routine ones.

* **9.12. Finite Hilbert transform: existence, boundedness, basic values.** For
  $f\in L^p(-1,1)$, $1\le p<\infty$, $\mathcal Tf(x)$ exists for a.e. $x\in(-1,1)$; for
  $1<p<\infty$, $\mathcal T$ is bounded on $L^p(-1,1)$. For every $x\in(-1,1)$ the principal
  values exist and $\mathcal T[(1-y^2)^{-1/2}](x)=0$, $\mathcal T[(1-y^2)^{1/2}](x)=x$,
  $\mathcal T[1](x)=\pi^{-1}\log\frac{1+x}{1-x}$, and $\mathcal T[yf](x)=x\mathcal Tf(x)-\pi^{-1}
  \int_{-1}^1f$ wherever $\mathcal Tf(x)$ exists ($f\in L^1(-1,1)$). Hence $\mathcal T$ is not
  injective on $L^p(-1,1)$ for $1\le p<2$.
  *Lean shape.*
  ```lean
  theorem hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq {x : ℝ}
      (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => (√(1 - y ^ 2))⁻¹) 0 x := by
    sorry

  theorem hasHilbertTransformAt_indicator_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => √(1 - y ^ 2)) x x := by sorry

  theorem exists_ne_zero_hasHilbertTransformAt_indicator_eq_zero {p : ℝ≥0∞} (hp : p < 2) :
      ∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo (-1) 1)) ∧
        ¬ (f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) ∧
        ∀ x ∈ Ioo (-1 : ℝ) 1, HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) 0 x := by sorry
  ```
  *Present.* TauCeti `integral_Ioo_one_sub_sq_rpow` ($\int(1-y^2)^{-1/2}=\pi$); 8.15's indicator
  pair gives $\mathcal T[1]$.
  *Route.* Existence and boundedness: restrictions of 8.2 and 8.4 (S). Values: substitute
  $y=\cos\theta$ and compute $\frac1\pi\mathrm{p.v.}\int_0^\pi\frac{\cos n\theta}{\cos\phi-\cos
  \theta}d\theta=-\frac{\sin n\phi}{\sin\phi}$ (Glauert's integral) once, which also gives 9.13
  (M); the $yf$ rule is the 8.10 algebra (S).
  *Size.* M; Glauert's principal-value integral is the core computation.

* **9.13. Chebyshev and Legendre relations.** For $n\ge1$ and $x\in(-1,1)$:
  $\mathcal T[T_n(y)(1-y^2)^{-1/2}](x)=-U_{n-1}(x)$ and
  $\mathcal T[(1-y^2)^{1/2}U_{n-1}(y)](x)=T_n(x)$. For $n\ge0$,
  $\mathsf Q_n(x)=\frac12\mathrm{p.v.}\int_{-1}^1\frac{P_n(t)}{x-t}dt=\frac\pi2\mathcal T[P_n](x)$,
  $\mathsf Q_n=\frac12(Q_n(x+i0)+Q_n(x-i0))=\frac12P_n(x)\log\frac{1+x}{1-x}-W_{n-1}(x)$ with
  $W_{n-1}=\sum_{j=1}^nP_{j-1}P_{n-j}/j$, and $\mathcal T[pP_k]=\frac2\pi p\,\mathsf Q_k$ for every
  polynomial $p$ of degree $\le k$.
  *Lean shape.*
  ```lean
  theorem hasHilbertTransformAt_chebyshevT_div_sqrt {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
      (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
          (Polynomial.Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
        (-(Polynomial.Chebyshev.U ℝ (n - 1 : ℤ)).eval x) x := by sorry

  theorem hasHilbertTransformAt_mul_legendreP (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n)
      {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t => (p * legendrePolynomial n).eval t)
        (2 / π * p.eval x * (1 / 2 * (legendrePolynomial n).eval x * Real.log ((1 + x) / (1 - x)) -
          ∑ j ∈ Finset.Icc 1 n, ((legendrePolynomial (j - 1)).eval x * (legendrePolynomial (n - j)).eval x) / j))
        x := by sorry
  ```
  *Present.* Mathlib `Polynomial.Chebyshev.T_real_cos`, `U_real_cos`; lean-DLMF
  `DLMF.Legendre.legendreQ_nat_eq_integral` (off the cut; closure has a sorry elsewhere),
  `DLMF.Legendre.ferrersQ`.
  *Route.* Chebyshev: $y=\cos\theta$ and Glauert's integral from 9.12 (S once 9.12 is done).
  Legendre: $\mathcal T[P_n]$ by the polynomial-division trick
  $\frac{P_n(t)}{x-t}=\frac{P_n(x)}{x-t}-\frac{P_n(x)-P_n(t)}{x-t}$, giving
  $P_n(x)\mathcal T[1](x)$ minus a polynomial; identify the polynomial with $2W_{n-1}/\pi$ by the
  recurrence (Christoffel–Darboux-type induction; the DLMF Neumann proof has the same
  structure) (M). The boundary-value identity with $Q_n(x\pm i0)$: Plemelj from DLMFMathlib
  `CauchyBoundary` and Neumann's integral (S–M). The $pP_k$ statement: orthogonality.
  *Size.* M.

* **9.15. Inversion of the airfoil equation (Tricomi).** Let $g\in L^q(-1,1)$, $q>4/3$. For
  every $C$, $f(x)=\frac C{\sqrt{1-x^2}}-\frac1{\sqrt{1-x^2}}\mathcal T[\sqrt{1-s^2}g](x)$ lies in
  $L^p(-1,1)$ for every $1<p<4/3$ and $\mathcal Tf=g$ a.e. on $(-1,1)$. Conversely, if
  $f\in L^p(-1,1)$, $p>1$, and $\mathcal Tf=g$ a.e., then $f$ has this form with
  $C=\pi^{-1}\int_{-1}^1f$. The two Kutta forms
  $f=\frac{C'}{\sqrt{1-x^2}}-\sqrt{\frac{1+x}{1-x}}\,\mathcal T[\sqrt{\frac{1-y}{1+y}}g]$ and its
  mirror describe the same family; for Hölder continuous $g$ on $[-1,1]$ the choice $C'=0$
  ($C''=0$) gives the solution bounded near $-1$ ($+1$). If a solution lies in $L^p$, $p>2$, then
  $\int_{-1}^1g(1-y^2)^{-1/2}=0$ and $f=-\sqrt{1-x^2}\,\mathcal T[g(1-y^2)^{-1/2}]$; so
  $\mathcal T$ is injective on $L^p(-1,1)$, $p\ge2$.
  *Lean shape.*
  ```lean
  theorem memLp_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
      (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) {p : ℝ≥0∞} (hp : 1 < p)
      (hp' : p < 4 / 3) : MemLp (airfoilSolution C g) p (volume.restrict (Ioo (-1) 1)) := by
    sorry

  theorem finiteHilbertTransform_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
      (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) :
      finiteHilbertTransform (airfoilSolution C g) =ᵐ[volume.restrict (Ioo (-1) 1)] g := by
    sorry

  theorem eq_airfoilSolution_of_finiteHilbertTransform_eq {p : ℝ≥0∞} (hp : 1 < p)
      {f g : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
      (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
      f =ᵐ[volume.restrict (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ x in (-1)..1, f x) g := by
    sorry
  ```
  with `airfoilSolution C g x := C / √(1 - x ^ 2) - finiteHilbertTransform
  (fun s => √(1 - s ^ 2) * g s) x / √(1 - x ^ 2)` (an auxiliary `def` of the formula, junk
  outside $(-1,1)$ harmless).
  *Present.* Nothing beyond Chebyshev orthogonality (Mathlib) and beta integrals (TauCeti).
  *Route.* The key is the finite Tricomi identity 9.14 (restriction of 8.11) with
  $\varphi_1=(1-y^2)^{1/2}$, giving $\mathcal T[\sqrt{1-y^2}\,\mathcal T\varphi]=\ldots$ and hence
  $\mathcal T$ of the candidate; integrability of $f$ via Hölder with the weight
  $(1-x^2)^{-1/2}\in L^r$, $r<2$, and 8.4. Converse: apply the same identity to
  $\varphi_1=\sqrt{1-y^2}$, $\varphi_2=f$ and solve. Kutta forms: algebra plus the null solution
  (9.12). Endpoint boundedness for Hölder $g$: Muskhelishvili-type end behaviour of Cauchy
  integrals (M). The $p>2$ part: compatibility from pairing with $(1-y^2)^{-1/2}$, the null
  vector of the adjoint (S–M).
  *Size.* L; several M-sized steps, all depending on 8.4 and 8.11.

**Not selected.** 9.7 (routine changes of variable and integrations by parts on top of the
definitions and 9.1; the shift rule is already restated correctly in the synopsis), 9.11
(in family 9.10), 9.14 (routine corollary of 8.11: for $\varphi_i$ supported in $(-1,1)$,
$\mathcal T(\varphi_1\mathcal T\varphi_2)=H(\varphi_1H\varphi_2)$ on $(-1,1)$), 9.16 (routine
corollary of 8.8 with the even/odd formulas of 8.9 for the Kramers–Kronig pair, and of the
Poisson representation $G=P_y*F$ from 8.7 and 8.8 for the imaginary-axis formula).

## Bessel and Legendre foundations for sections 10–12

The three sections rest on Bessel and Legendre theory that the libraries lack but that the
sibling project lean-DLMF largely proves. The status below was checked on 2026-12-11 with
`#print axioms` (run through `lake env lean` from the lean-DLMF and lean-SFVK roots against the
existing oleans): every declaration listed as *proved* depends only on `propext`,
`Classical.choice` and `Quot.sound`. The script `localcheck.py` flags most lean-DLMF Bessel and
Legendre modules because their import closures contain three admitted leaves
(`DLMF.Hypergeometric.Asymptotics`: two large-parameter Bessel asymptotics;
`DLMF.OrthogonalPolynomials.Topics`: the Vietoris inequality; `DLMF.IncompleteGamma.Uniform*`);
none of the declarations cited here uses them. A declaration-level axiom audit is therefore
mandatory for anything imported or ported from lean-DLMF.

* **Bessel functions (lean-DLMF, proved).** `DLMF.Bessel.besselK ν z` for every complex order,
  integer orders by the limit in the order (`Bessel/Basic/Definitions.lean`); the Bessel and
  modified Bessel equations and `J_ν' = (ν/z)J_ν - J_{ν+1}` (`besselJ_ode`, `besselK_ode` for
  non-integer order, `hasDerivAt_besselJ`, `two_deriv_besselJ`); the representations
  `K_ν(z) = ∫₀^∞ e^{-z cosh t} cosh(νt) dt` for all `ν`, `Re z > 0` (`besselK_eq_integral_cosh`,
  `besselK_eq_half_integral`) and the bounds `norm_besselK_le`, `norm_besselK_le_exp`
  (`KIntegralRep`); `besselK_eq_integral_Ioi_one` (DLMF 10.32.8); the Mellin transform
  `besselK_mellin`, `mellin_besselK`, `verticalIntegrable_mellin_besselK` (`KMellin`); Hankel's
  expansion `hasAsymptoticExpansion_besselK`; Poisson's integral `besselJ_eq_poisson_exponential`,
  `regularized0F1_eq_poisson_cos`; Bessel's integral `besselJ_int_eq_integral_cos`; the
  large-argument bounds `isBigO_besselJ_atTop`, `besselJ_sub_cos_isBigO` (DLMF 10.7.8) and
  `exists_norm_besselJ_mul_bounds`; Lommel's integral and Fourier–Bessel orthogonality
  `integral_mul_besselJ_mul_besselJ`, `integral_besselJ_orthogonal`, `integral_mul_besselJ_sq`;
  the complete positive-zero enumeration `exists_strictMono_besselJ_positive_zeros`; Graf's
  addition theorem `hasSum_besselJ_graf`; the product integral `besselJ_mul_besselJ_eq_integral`.
* **Bessel integrals (lean-DLMF, proved).** Lipschitz–Hankel
  `integrableOn_and_integral_exp_mul_besselJ_mul` (real Laplace parameter) and
  `besselJ_laplace_integral` (`Re s > 0`, regularized Gauss form); Weber's first exponential
  integral `besselJ_gaussian_integral_complex` and `sonine_integral` (DLMF 10.22.51); Sonine's
  first finite integral in angular form `besselJ_sonine_angular`; the equal-argument
  Weber–Schafheitlin integral `integral_besselJ_mul_besselJ_cpow`; the Mellin transform of `J_ν`
  on the full strip `tendsto_integral_besselJ_mellin`, `integrableOn_besselJ_mellin`;
  `integral_exp_mul_besselJ_div`; the Laguerre–Hankel integral
  `DLMF.OrthogonalPolynomials.integral_laguerreExtended_hankel`.
* **Radial Fourier transforms (proved).** lean-DLMF
  `DLMF.SphericalHarmonics.fourierInv_radial_mul_surface_harmonic` and
  `integral_sphere_exp_mul_harmonic` (Fourier–Bessel reduction with a harmonic factor, for
  `𝓕⁻`); lean-SFVK `SFVK.MotionGroups.fourier_radial`, `fourier_angularMode` (for `𝓕`) and
  `hankelTransform_laguerre`, with the definition `SFVK.MotionGroups.hankelTransform` (the same
  integral as `SFIT.hankelTransform` below).
* **Admitted in the siblings.** lean-SFVK `hankelTransform_hankelTransform` and
  `lintegral_hankelTransform` (Hankel inversion and Plancherel on `C_c^∞(0,∞)`); lean-DLMF
  `tendsto_sum_fourierBesselCoefficient` (the Fourier–Bessel series theorem) and the special case
  `tendsto_sum_besselJ_div_zero_mul_succ'` that uses it.
* **Legendre and conical functions (lean-DLMF, proved).** `DLMF.Hypergeometric.
  regularizedGaussHypergeometric` (the regularized `₂F₁` continued to `ℂ ∖ [1,∞)`);
  `DLMF.Legendre.legendreP`, `associatedP`, `olverQ`, `associatedQ`, `ferrersP`, `conicalP`
  (Ferrers conical function on `(-1,1)`), with `associatedP_zero_order`; Laplace's integral
  `legendreP_laplace` (`x ≥ 1`, all complex degrees); DLMF 14.12.4 `associatedP_cosh_integral`;
  DLMF 14.12.5 `associatedP_fractional_integral`; the hyperbolic Mehler form of `Q_ν`,
  `mehlerRepresentation_ofReal`; DLMF 14.12.1 `ferrersP_mehler_dirichlet`; the half-order values
  `associatedP_half_order_15`, `associatedP_half_order_16`; DLMF 14.20.6
  `conical_associated_connection`, 14.20.9 `conical_mehler_integral`, 14.20.13
  `conical_stieltjes_integral`, 14.20.14 `conical_product_transform`. lean-DLMF also defines the
  generalized Mehler–Fock pair `mehlerFockTransform`, `mehlerFockInverse` (DLMF 14.20.11–12)
  without any theorem about them. TauCeti's `Complex.eulerIntegral` (allowed library) already
  represents the conical and Olevskii kernels for `x > -1` and `y ≥ 0`, since both have
  `0 < Re b < Re c`; lean-DLMF bridges it to its regularized Euler integral
  (`regularizedGaussHypergeometricIntegral_eq_eulerIntegral`).

lean-DLMF is a dependency of lean-SFIT; how its functions enter these sections is described in
the [build plan for sections 10–12](#build-plan-for-sections-1012).

## 10. The Hankel transform

Mathlib supplies the kernel `Complex.besselJ` for complex order and argument, with its series,
analyticity on the slit plane, value at `0`, integer-order reflection and the recurrence
`2aJ_a = x(J_{a-1} + J_{a+1})`; also the Fourier transform with `Function.IsRadial`, polar
coordinates, Fourier inversion and Plancherel on inner product spaces, the Gaussian transform,
the Mellin transform with inversion, and the Gauss and confluent hypergeometric series. TauCeti
adds `Real.besselI`, polar integration of integrable functions and the Mellin convolution and
Parseval formulas. Neither library defines the Hankel transform or proves any analytic fact
about `J_ν` beyond the series (no derivative formula, no differential equation, no bound, no
integral representation, no zeros), so all fifteen statements are missing. The sibling projects
change the picture substantially: lean-DLMF proves the Bessel analysis listed above and most of
the classical integrals of items 10.8–10.13 as statements about `besselJ`, and lean-SFVK proves
the Fourier transform of radial functions and of planar angular modes in terms of a Hankel
transform; the inversion theorem, Plancherel, the Hankel convolution and the Fourier–Bessel
series are proved nowhere. The section first needs the transform itself, its weighted `L²`
space, and a uniform bound for `x^{1/2} J_ν(x)`.

Sources: [mathematical synopsis](SYNOPSIS.md#10-the-hankel-transform); [coverage inventory](STRUCTURE.md#10-the-hankel-transform).

**Definitions needed.**

- `SFIT.hankelTransform (ν : ℂ) (f : ℝ → E) (k : ℝ) : E :=
  ∫ r in Ioi 0, ((r : ℂ) * besselJ ν (k * r)) • f r`, for `[NormedAddCommGroup E]
  [NormedSpace ℂ E]`. Bochner integral: the junk value `0` where the integrand is not integrable;
  every theorem either assumes integrability (10.1 supplies it from `r^{1/2} f ∈ L¹`) or states
  a conditionally convergent integral as a limit of `∫₀^R`. The value at `k ≤ 0` is not used.
  It is the integral of `SFVK.MotionGroups.hankelTransform`; that file is not a dependency, so
  only the name is shared.
- `SFIT.radialMeasure : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  (fun r => ENNReal.ofReal r)`, the measure `r dr`; and
  `SFIT.hankelTransformL2 (ν : ℝ) : Lp ℂ 2 radialMeasure →L[ℂ] Lp ℂ 2 radialMeasure`, defined
  as the extension by continuity from simple functions with bounded support in `(0,∞)`
  (`DenseRange` plus `ContinuousLinearMap.extend`) when `-1/2 ≤ ν`, and `0` otherwise (junk
  value: every theorem assumes `-1/2 ≤ ν`). The isometry equivalence is a theorem (10.4).
- `SFIT.besselJNormalized (ν z : ℂ) : ℂ := Gamma (ν + 1) * regularizedHGFun ∅ {ν + 1}
  (-(z / 2) ^ 2)`, the entire function `𝔧_ν = Γ(ν+1)(2/z)^ν J_ν(z)` with `𝔧_ν(0) = 1`
  (no junk at `z = 0`; at `ν ∈ {-1,-2,…}` it is `0`, harmless since 10.14 assumes
  `ν > -1/2`); lean-DLMF's `besselJCore` is `₀F̃₁(μ+1; -s/4)` and bridges by `s = z²`.
  `SFIT.hankelMeasure ν := (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal
  (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))))`, `SFIT.hankelTriangleKernel ν x y z`
  (the `D_ν` of 10.14, defined by `if |x - y| < z ∧ z < x + y then … else 0`, with Heron's
  area), and `SFIT.hankelConvolution ν f g x` as the double Bochner integral (junk `0` off
  integrability).
- `SFIT.finiteHankelTransform (ν : ℂ) (a : ℝ) (f : ℝ → E) (k : ℝ) : E :=
  ∫ r in 0..a, ((r : ℂ) * besselJ ν (k * r)) • f r`. Zeros enter through a hypothesis
  `hj : StrictMono j ∧ …` (the predicate shape of lean-DLMF's `IsPositiveBesselZeroSequence`,
  which can be restated in SFIT; existence is lean-DLMF's
  `exists_strictMono_besselJ_positive_zeros`), not through a chosen enumeration.

* **10.1. Definition and boundedness.** Let `ν ≥ -1/2`. There is `A_ν` with
  `x^{1/2}|J_ν(x)| ≤ A_ν` for all `x > 0`. If `f` is measurable on `(0,∞)` with
  `r^{1/2} f ∈ L¹(0,∞)`, then for every `k > 0` the integral `𝓗_ν f(k)` converges absolutely,
  `|𝓗_ν f(k)| ≤ A_ν k^{-1/2} ∫₀^∞ r^{1/2}|f(r)| dr`, and `𝓗_ν f` is continuous on `(0,∞)`.
  *Lean shape.*
  ```lean
  theorem SFIT.exists_sqrt_mul_norm_besselJ_le {ν : ℝ} (hν : -1 / 2 ≤ ν) :
      ∃ A : ℝ, ∀ x : ℝ, 0 < x → Real.sqrt x * ‖besselJ ν x‖ ≤ A := by sorry

  theorem SFIT.integrableOn_hankelTransform_integrand {ν : ℝ} (hν : -1 / 2 ≤ ν)
      {f : ℝ → E} (hf : IntegrableOn (fun r => Real.sqrt r • f r) (Ioi 0)) {k : ℝ}
      (hk : 0 < k) :
      IntegrableOn (fun r => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioi 0) := by sorry

  theorem SFIT.norm_hankelTransform_le {ν : ℝ} (hν : -1 / 2 ≤ ν) :
      ∃ A : ℝ, ∀ (f : ℝ → E), IntegrableOn (fun r => Real.sqrt r • f r) (Ioi 0) →
        ∀ k : ℝ, 0 < k →
          ‖hankelTransform ν f k‖ ≤ A / Real.sqrt k * ∫ r in Ioi 0, Real.sqrt r * ‖f r‖ := by
    sorry

  theorem SFIT.continuousOn_hankelTransform {ν : ℝ} (hν : -1 / 2 ≤ ν) {f : ℝ → E}
      (hf : IntegrableOn (fun r => Real.sqrt r • f r) (Ioi 0)) :
      ContinuousOn (hankelTransform ν f) (Ioi 0) := by sorry
  ```
  The integrability hypothesis of the bound cannot be dropped: without it the right side is the
  junk value `0` while the left side may be a nonzero conditionally integrable value.
  *Present.* lean-DLMF `exists_norm_besselJ_mul_bounds` (`|J_ν(ct)| ≤ M t^{Re ν}` near `0`,
  `≤ K t^{-1/2}` beyond `T`) and Mathlib's continuity of `besselJ` on the slit plane.
  *Route.* Combine the two regimes with compactness on `[T₀, T]` for `A_ν`; then domination by
  `A_ν k^{-1/2} r^{1/2}|f|` and `MeasureTheory.continuousOn_of_dominated` (dominate uniformly
  for `k` in a compact subinterval).
  *Size.* S, given the lean-DLMF bounds.

* **10.2. Hankel inversion theorem.** Let `ν ≥ -1/2`, `r^{1/2} f ∈ L¹(0,∞)`, `r₀ > 0`, and let
  `f` have bounded variation on a neighbourhood of `r₀`, with one-sided limits `f(r₀±)`. Then
  `lim_{K→∞} ∫₀^K 𝓗_ν f(k) J_ν(kr₀) k dk = ½[f(r₀+) + f(r₀-)]`. In particular
  `𝓗_ν 𝓗_ν f = f` at every continuity point where the outer integral converges absolutely.
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_integral_hankelTransform_mul_besselJ {ν : ℝ} (hν : -1 / 2 ≤ ν)
      {f : ℝ → ℂ} (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ : ℝ}
      (hr₀ : 0 < r₀) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ)))
      {fm fp : ℂ} (hm : Tendsto f (𝓝[<] r₀) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r₀) (𝓝 fp)) :
      Tendsto (fun K => ∫ k in (0 : ℝ)..K, (k * besselJ ν (k * r₀)) * hankelTransform ν f k)
        atTop (𝓝 ((fm + fp) / 2)) := by sorry
  ```
  (`hm`, `hp` only name the limits, which bounded variation guarantees.)
  *Present.* lean-SFVK admits the case `f ∈ C_c^∞(0,∞)`, `ν > -1`
  (`hankelTransform_hankelTransform`). lean-DLMF proves Lommel's integral on `[0,1]`
  (`integral_mul_besselJ_mul_besselJ`), DLMF 10.7.8 (`besselJ_sub_cos_isBigO`) and the bounds
  of 10.1.
  *Route.* Fubini on `[0,K] × (0,∞)` (10.1 bound) gives `∫ f(ρ) ρ D_K(r₀,ρ) dρ` with the Hankel
  Dirichlet kernel `D_K(r,ρ) = ∫₀^K J_ν(kr)J_ν(kρ)k dk`, which Lommel's integral (rescaled)
  evaluates in closed form. Away from `ρ = r₀`, DLMF 10.7.8 turns `D_K` into
  `sin(K(ρ - r₀))/(π √(r₀ρ)(ρ - r₀))` plus a kernel that tends to `0` by the Riemann–Lebesgue
  lemma (Mathlib `tendsto_integral_exp_inner_smul_cocompact`); near `ρ = r₀` the
  Dirichlet–Jordan theorem for Fourier integrals (gap 1.10) applies to the bounded-variation
  function `ρ ↦ ρ^{1/2} f(ρ)`. The region `ρ → 0` needs the small-argument bound with
  `ν ≥ -1/2`. The hard step is the uniform control of the error term of 10.7.8 in `D_K`.
  *Size.* L: a real localization argument with two asymptotic regimes.

* **10.3. Parseval relation and Plancherel theorem.** [Family: 10.3, 10.4] (i) Let `ν ≥ -1/2`,
  `r^{1/2} f ∈ L¹` and `k^{1/2} G ∈ L¹`. Then
  `∫₀^∞ f(r) 𝓗_ν G(r) r dr = ∫₀^∞ 𝓗_ν f(k) G(k) k dk`. (ii) For `f ∈ L²((0,∞), r dr)` the
  truncations `∫₀^N f(r)J_ν(kr) r dr` converge in `L²((0,∞), k dk)`; the limit `𝓗_ν f` is a
  unitary involution of `L²((0,∞), r dr)` and agrees a.e. with the integral of 10.1 when also
  `r^{1/2} f ∈ L¹`. (iii) Consequently, for `f, g ∈ L²((0,∞), r dr)`,
  `∫ f g r dr = ∫ 𝓗_ν f 𝓗_ν g k dk` (the synopsis's second sentence of 10.3 needs this `L²`
  hypothesis; see the corrections file).
  *Lean shape.*
  ```lean
  theorem SFIT.integral_mul_hankelTransform_comm {ν : ℝ} (hν : -1 / 2 ≤ ν) {f G : ℝ → ℂ}
      (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0))
      (hG : IntegrableOn (fun k => Real.sqrt k * G k) (Ioi 0)) :
      ∫ r in Ioi 0, f r * hankelTransform ν G r * r =
        ∫ k in Ioi 0, hankelTransform ν f k * G k * k := by sorry

  theorem SFIT.isometry_hankelTransformL2 {ν : ℝ} (hν : -1 / 2 ≤ ν) :
      Isometry (hankelTransformL2 ν) := by sorry

  theorem SFIT.hankelTransformL2_hankelTransformL2 {ν : ℝ} (hν : -1 / 2 ≤ ν)
      (f : Lp ℂ 2 radialMeasure) : hankelTransformL2 ν (hankelTransformL2 ν f) = f := by sorry

  theorem SFIT.hankelTransformL2_ae_eq {ν : ℝ} (hν : -1 / 2 ≤ ν)
      (f : Lp ℂ 2 radialMeasure) (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) :
      hankelTransformL2 ν f =ᵐ[radialMeasure] hankelTransform ν f := by sorry

  theorem SFIT.tendsto_eLpNorm_hankelTransform_indicator_sub {ν : ℝ} (hν : -1 / 2 ≤ ν)
      (f : Lp ℂ 2 radialMeasure) :
      Tendsto (fun N : ℝ => eLpNorm (fun k => hankelTransform ν ((Ioc 0 N).indicator f) k -
          hankelTransformL2 ν f k) 2 radialMeasure) atTop (𝓝 0) := by sorry
  ```
  The truncated functions `(Ioc 0 N).indicator f` satisfy `r^{1/2} f ∈ L¹` by Cauchy–Schwarz,
  so their transforms are the integrals of 10.1.
  *Present.* lean-SFVK admits Plancherel on `C_c^∞(0,∞)` (`lintegral_hankelTransform`) and
  proves the Laguerre eigenrelation `hankelTransform_laguerre` for `ν > -1`; through the radial
  formula 10.7 Mathlib's `MeasureTheory.Lp.norm_fourier_eq`, `inner_fourier_eq` give the orders
  `ν = n/2 - 1`.
  *Route.* (i) is Fubini with the 10.1 bound, S. For (ii) the cleanest route is spectral: the
  functions `r^ν e^{-r²/2} L_k^{(ν)}(r²)` are an orthogonal basis of `L²(r dr)` (substitute
  `t = r²` and use completeness of the Laguerre system in `L²(t^ν e^{-t} dt)`), and
  `hankelTransform_laguerre` shows they are eigenfunctions with eigenvalues `(-1)^k`; define the
  unitary on the basis and identify it with the integral on a dense class by (i). Completeness
  of the Laguerre system is the hard step (not in Mathlib; check lean-DLMF
  `OrthogonalPolynomials`). The alternative route via 10.2 needs an approximate-identity
  argument for the inversion in `L²`. This route works for `ν > -1`, which is worth stating.
  *Size.* L: completeness of Laguerre functions and an extension-by-density construction.

* **10.5. Elementary operational rules.** [Family: 10.5, 10.6] (i) For `a > 0`,
  `𝓗_ν[f(a·)](k) = a^{-2} 𝓗_ν f(k/a)` (no hypotheses: both sides are junk together).
  (ii) If the transforms of orders `ν ± 1` exist, `(2ν/k) 𝓗_ν[r^{-1}f](k) =
  𝓗_{ν-1}f(k) + 𝓗_{ν+1}f(k)` (valid also at `ν = 0`). (iii) For `ν ≠ 0`, `f` differentiable on
  `(0,∞)` with `r f(r) J_ν(kr) → 0` at `0+` and `∞` and the relevant integrals absolutely
  convergent, `𝓗_ν[f'](k) = (k/2ν)[(ν-1)𝓗_{ν+1}f(k) - (ν+1)𝓗_{ν-1}f(k)]`, and
  `𝓗_1[f'](k) = -k 𝓗_0 f(k)`. (iv) (10.6) If `f` is twice differentiable on `(0,∞)`,
  `𝓗_ν f` and `𝓗_ν[Δ_ν f]` converge absolutely with `Δ_ν f = f'' + r^{-1} f' - ν² r^{-2} f`,
  and `r[f'(r)J_ν(kr) - k f(r)J_ν'(kr)] → 0` at `0+` and `∞`, then
  `𝓗_ν[Δ_ν f](k) = -k² 𝓗_ν f(k)`. For `ν = 0`, or `ν ≥ 1` with `f` bounded near `0`, it suffices
  that `r f'(r)` and `r f(r)` tend to `0` at both ends.
  *Lean shape.*
  ```lean
  theorem SFIT.hankelTransform_comp_mul_left (ν : ℂ) (f : ℝ → E) {a : ℝ} (ha : 0 < a)
      (k : ℝ) :
      hankelTransform ν (fun r => f (a * r)) k = (a ^ 2)⁻¹ • hankelTransform ν f (k / a) := by
    sorry

  theorem SFIT.hankelTransform_sub_one_add_hankelTransform_add_one (ν : ℂ) {f : ℝ → E}
      {k : ℝ} (hk : 0 < k)
      (h₁ : IntegrableOn (fun r => ((r : ℂ) * besselJ (ν - 1) (k * r)) • f r) (Ioi 0))
      (h₂ : IntegrableOn (fun r => ((r : ℂ) * besselJ (ν + 1) (k * r)) • f r) (Ioi 0)) :
      hankelTransform (ν - 1) f k + hankelTransform (ν + 1) f k =
        (2 * ν / k) • hankelTransform ν (fun r => (r : ℂ)⁻¹ • f r) k := by sorry

  theorem SFIT.hankelTransform_besselOperator {ν : ℂ} {f f' f'' : ℝ → ℂ} {k : ℝ}
      (hk : 0 < k) (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
      (hf' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' r) r)
      (h₁ : IntegrableOn (fun r => (r : ℂ) * besselJ ν (k * r) * f r) (Ioi 0))
      (h₂ : IntegrableOn (fun r => (r : ℂ) * besselJ ν (k * r) *
        (f'' r + f' r / r - ν ^ 2 / r ^ 2 * f r)) (Ioi 0))
      (h0 : Tendsto (fun r : ℝ => (r : ℂ) * (f' r * besselJ ν (k * r) -
        k * f r * deriv (besselJ ν) (k * r))) (𝓝[>] 0) (𝓝 0))
      (hinf : Tendsto (fun r : ℝ => (r : ℂ) * (f' r * besselJ ν (k * r) -
        k * f r * deriv (besselJ ν) (k * r))) atTop (𝓝 0)) :
      hankelTransform ν (fun r => f'' r + f' r / r - ν ^ 2 / r ^ 2 * f r) k =
        -(k : ℂ) ^ 2 * hankelTransform ν f k := by sorry
  ```
  The derivative rule (iii) has the same shape as `hankelTransform_besselOperator`, with the
  boundary hypothesis on `r f(r) J_ν(kr)`. The two simplified boundary conditions are separate
  corollaries.
  *Present.* Mathlib `Complex.two_mul_self_mul_besselJ` (the kernel identity of (ii));
  lean-DLMF `hasDerivAt_besselJ`, `two_deriv_besselJ`, `besselJ_ode`.
  *Route.* (i) `integral_comp_mul_left_Ioi`; (ii) integrate the recurrence. (iii), (iv):
  integration by parts on `(0,∞)` (`MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul` on
  `(ε, ∞)` and `ε → 0`), using `(x J_ν'(x))' = (ν²/x - x) J_ν(x)` from `besselJ_ode`; the
  simplified conditions use `J_ν(x) = O(x^ν)`, `J_ν'(x) = O(x^{ν-1})` and boundedness at `∞`.
  *Size.* S: integration by parts with lean-DLMF's derivative formula.

* **10.7. Fourier transform of radial functions.** Let `n ≥ 2` and `f(x) = f₀(|x|)` with
  `f ∈ L¹(ℝⁿ)`. Then for `ξ ≠ 0` (`ρ = |ξ|`), with Mathlib's `𝓕`,
  `𝓕f(ξ) = 2π ρ^{1-n/2} ∫₀^∞ f₀(r) J_{n/2-1}(2πrρ) r^{n/2} dr
  = 2π ρ^{1-n/2} 𝓗_{n/2-1}[r^{n/2-1} f₀](2πρ)`. The surface measure `σ` of `S^{n-1}` has
  `σ̂(ξ) = 2π ρ^{1-n/2} J_{n/2-1}(2πρ)`. In the plane, for `m ∈ ℤ` and
  `∫₀^∞ |f(r)| r dr < ∞`, the function `F(re^{iθ}) = e^{imθ} f(r)` has
  `𝓕F(ρe^{iφ}) = 2π(-i)^m e^{imφ} 𝓗_m f(2πρ)`, and `𝓗_{-m} = (-1)^m 𝓗_m`.
  *Lean shape.*
  ```lean
  theorem SFIT.fourier_radial_eq_hankelTransform {n : ℕ} (hn : 2 ≤ n) {f₀ : ℝ → ℂ}
      (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) => f₀ ‖x‖))
      {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
      𝓕 (fun x : EuclideanSpace ℝ (Fin n) => f₀ ‖x‖) ξ =
        (2 * π * ‖ξ‖ ^ (1 - (n : ℝ) / 2) : ℝ) •
          hankelTransform ((n : ℂ) / 2 - 1) (fun r => (r ^ ((n : ℝ) / 2 - 1) : ℂ) * f₀ r)
            (2 * π * ‖ξ‖) := by sorry

  theorem SFIT.fourier_sphere {n : ℕ} (hn : 2 ≤ n) {ξ : EuclideanSpace ℝ (Fin n)}
      (hξ : ξ ≠ 0) :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Complex.exp (-(2 * π * ⟪(u : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ : ℝ) * I)
            ∂(volume.toSphere) =
        (2 * π * ‖ξ‖ ^ (1 - (n : ℝ) / 2) : ℝ) * besselJ ((n : ℂ) / 2 - 1) (2 * π * ‖ξ‖) := by
    sorry

  theorem SFIT.fourier_angularMode (m : ℤ) {f : ℝ → ℂ}
      (hf : IntegrableOn (fun r => f r * r) (Ioi 0)) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
      𝓕 (fun x : EuclideanSpace ℝ (Fin 2) =>
          f ‖x‖ * ((x 0 + x 1 * I) / ‖x‖) ^ m)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![ρ * Real.cos φ, ρ * Real.sin φ]) =
        2 * π * (-I) ^ m * Complex.exp (m * φ * I) * hankelTransform m f (2 * π * ρ) := by
    sorry
  ```
  The surface measure of the statement is `volume.toSphere` (Mathlib's `Measure.toSphere`,
  unnormalized), as in lean-DLMF.
  *Present.* Proved in lean-SFVK as `SFVK.MotionGroups.fourier_radial` and
  `fourier_angularMode` (with `𝓕`), and in lean-DLMF as
  `DLMF.SphericalHarmonics.fourierInv_radial_mul_surface_harmonic` and
  `integral_sphere_exp_mul_harmonic` (with `𝓕⁻` and a harmonic factor, `k = 0` giving the
  radial case). The radial integral formula is shared with gap 1.11.
  *Route.* Port or import lean-SFVK's proof (TauCeti polar integration
  `TauCeti.integral_eq_integral_Ioi_integral_toSphere`, Mathlib `Measure.toSphere`, the
  spherical integral from the `₀F₁` series) and rewrite the radial integral as
  `hankelTransform`; `𝓗_{-m} = (-1)^m 𝓗_m` is `Complex.besselJ_neg_int` under the integral.
  *Size.* S: port of proved sibling code plus the rewriting.

* **10.8. Exponential, Gaussian and power kernels.** [Family: 10.8, 10.9, 10.13] With principal
  branches throughout:
  (a) Lipschitz–Hankel. For `Re a > 0`, `Re ν > -1`, `k > 0`:
  `𝓗_ν[r^{-1}e^{-ar}](k) = k^ν (a² + k²)^{-1/2} (a + (a² + k²)^{1/2})^{-ν}` and
  `𝓗_ν[r^ν e^{-ar}](k) = 2^{ν+1} Γ(ν+3/2) a k^ν / (√π (a² + k²)^{ν+3/2})`; for `a > 0` and
  `Re(μ+ν) > -1`, `𝓗_ν[r^{μ-1}e^{-ar}](k) = Γ(μ+ν+1)(a²+k²)^{-(μ+1)/2}
  𝖯_μ^{-ν}(a(a²+k²)^{-1/2})` with the Ferrers function.
  (b) Weber. For `Re a > 0`, `Re(μ+ν) > -1`, `k > 0`:
  `𝓗_ν[r^{μ-1}e^{-ar²}](k) = Γ((μ+ν+1)/2) k^ν / (2^{ν+1} a^{(μ+ν+1)/2})
  ₁F̃₁((μ+ν+1)/2; ν+1; -k²/(4a))` (regularized, so no condition on `ν+1`); the cases
  `𝓗_ν[r^ν e^{-ar²}] = k^ν (2a)^{-ν-1} e^{-k²/(4a)}` (`Re ν > -1`) and, for `μ = 0`,
  `∫₀^∞ e^{-ar²}J_ν(kr) dr = ½ (π/a)^{1/2} e^{-k²/(8a)} I_{ν/2}(k²/(8a))`.
  (c) Mellin. `𝓗_ν[r^{s-2} f](k) = 𝓜[f(r) J_ν(kr)](s)` whenever either side converges; for
  `-1 - Re ν < Re s < 1/2`, `lim_{R→∞} ∫₀^R r^s J_ν(kr) dr = 2^s Γ((s+ν+1)/2) /
  (k^{s+1} Γ((ν-s+1)/2))`, absolutely convergent iff `Re s < -1/2`; and for `Re a > 0`,
  `𝓗_ν[e^{-ar} f](k) = ∫₀^∞ e^{-ar} r f(r) J_ν(kr) dr` (the Laplace transform of
  `r f(r) J_ν(kr)`).
  *Lean shape.*
  ```lean
  theorem SFIT.hankelTransform_inv_mul_exp {ν a : ℂ} (hν : -1 < ν.re) (ha : 0 < a.re)
      {k : ℝ} (hk : 0 < k) :
      hankelTransform ν (fun r => (r : ℂ)⁻¹ * exp (-a * r)) k =
        (k : ℂ) ^ ν /
          ((a ^ 2 + k ^ 2) ^ (1 / 2 : ℂ) * (a + (a ^ 2 + k ^ 2) ^ (1 / 2 : ℂ)) ^ ν) := by
    sorry

  theorem SFIT.hankelTransform_cpow_mul_exp_sq {μ ν a : ℂ} (hμν : -1 < (μ + ν).re)
      (ha : 0 < a.re) {k : ℝ} (hk : 0 < k) :
      hankelTransform ν (fun r => (r : ℂ) ^ (μ - 1) * exp (-a * r ^ 2)) k =
        Gamma ((μ + ν + 1) / 2) * (k : ℂ) ^ ν / (2 ^ (ν + 1) * a ^ ((μ + ν + 1) / 2)) *
          regularizedHGFun {(μ + ν + 1) / 2} {ν + 1} (-(k : ℂ) ^ 2 / (4 * a)) := by sorry

  theorem SFIT.tendsto_integral_cpow_mul_besselJ {ν s : ℂ} (h₀ : -1 < (s + ν).re)
      (h₁ : s.re < 1 / 2) {k : ℝ} (hk : 0 < k) :
      Tendsto (fun R => ∫ r in (0 : ℝ)..R, (r : ℂ) ^ s * besselJ ν (k * r)) atTop
        (𝓝 (2 ^ s * Gamma ((s + ν + 1) / 2) / ((k : ℂ) ^ (s + 1) *
          Gamma ((ν - s + 1) / 2)))) := by sorry
  ```
  plus the second Lipschitz–Hankel formula, the Ferrers-function form (stated with
  `DLMF.Legendre.ferrersP μ (-ν)` or with the Gauss form of lean-DLMF's
  `besselJ_laplace_integral` if Ferrers functions are not imported), the `I_{ν/2}` case with
  `Real.besselI` (TauCeti) for real `a`, `ν`, and the integrability iff for 10.13.
  *Present.* lean-DLMF proves (a) for real `a > 0` (`integrableOn_and_integral_exp_mul_besselJ_mul`)
  and for complex `a` in regularized Gauss form (`besselJ_laplace_integral`,
  `besselJ_complex_laplace_integral`); (b) in full (`besselJ_gaussian_integral_complex`,
  `sonine_integral`); (c) in full (`tendsto_integral_besselJ_mellin`,
  `integrableOn_besselJ_mellin`). The Mellin formula is shared with gap 6.13.
  *Route.* Rewrite the lean-DLMF statements as `hankelTransform` values (shift `μ ↦ μ+1`,
  `s ↦ s+1`). For the closed forms in (a) at complex `a`, evaluate the regularized Gauss
  function at the special parameters (quadratic transformation, or analytic continuation in `a`
  from the real case by the identity theorem on `Re a > 0`); the Ferrers form needs DLMF 15.9/14.3
  identification of `𝖯_μ^{-ν}` with `₂F₁` (lean-DLMF `ferrersP` is defined by it). The `μ = 0`
  Gaussian case is the Kummer `₁F₁ → I_{ν/2}` reduction (DLMF 13.6.9). The "absolutely iff" part
  of (c) needs the lower bound `|J_ν(x)| ≥ c x^{-1/2}|cos(…)|` from 10.7.8.
  *Size.* M: mostly restatement, with the closed-form evaluations at complex `a` and the
  Ferrers form as the real work.

* **10.10. Finite and discontinuous integrals.** [Family: 10.10, 10.11, 10.12]
  (a) Sonine's first finite integral. For `a > 0`, `Re ν > -1`, `Re μ > -1`, `k > 0`:
  `𝓗_ν[r^ν (a² - r²)^μ 1_{(0,a)}](k) = 2^μ Γ(μ+1) a^{ν+μ+1} k^{-μ-1} J_{ν+μ+1}(ak)`; the cases
  `μ = 0` and `μ = -1/2`; with 10.7 the ball and Bochner–Riesz transforms in `ℝⁿ`
  (shared with gap 1.12).
  (b) Sonine's discontinuous integral. For `a, k > 0`, `k ≠ a`, `-1 < Re ν < Re μ`:
  `lim_{R→∞} ∫₀^R r^{ν-μ+1} J_μ(ar) J_ν(kr) dr` equals
  `k^ν (a² - k²)^{μ-ν-1} / (2^{μ-ν-1} Γ(μ-ν) a^μ)` for `k < a` and `0` for `k > a`, absolutely
  convergent iff `Re(μ - ν) > 1`; special cases `𝓗_ν[r^{-1}J_{ν+1}(ar)]`,
  `𝓗_0[r^{-1} sin ar] = (a² - k²)^{-1/2} 1_{(0,a)}`, and
  `𝓗_1[r^{-1} sin ar] = a k^{-1}(k² - a²)^{-1/2} 1_{(a,∞)}` (from (c)).
  (c) Weber–Schafheitlin. For `0 < b < a` and `Re(μ+ν+1) > Re λ > -1`,
  `lim_{R→∞} ∫₀^R J_μ(at) J_ν(bt) t^{-λ} dt = b^ν Γ((μ+ν-λ+1)/2) / (2^λ a^{ν-λ+1}
  Γ((μ-ν+λ+1)/2)) · ₂F̃₁((μ+ν-λ+1)/2, (ν-μ-λ+1)/2; ν+1; b²/a²)` (regularized in `ν+1`), and
  `∫₀^∞ J_ν(ar)J_ν(kr) dr/r = (2ν)^{-1}(min(a,k)/max(a,k))^ν` for `ν > 0`.
  *Lean shape.*
  ```lean
  theorem SFIT.hankelTransform_sonine {ν μ : ℂ} (hν : -1 < ν.re) (hμ : -1 < μ.re) {a k : ℝ}
      (ha : 0 < a) (hk : 0 < k) :
      hankelTransform ν (fun r => (Ioo 0 a).indicator
          (fun r => (r : ℂ) ^ ν * ((a : ℂ) ^ 2 - (r : ℂ) ^ 2) ^ μ) r) k =
        2 ^ μ * Gamma (μ + 1) * (a : ℂ) ^ (ν + μ + 1) * (k : ℂ) ^ (-μ - 1) *
          besselJ (ν + μ + 1) (a * k) := by sorry

  theorem SFIT.tendsto_integral_besselJ_mul_besselJ_cpow {μ ν lam : ℂ} {a b : ℝ}
      (hb : 0 < b) (hba : b < a) (hlam : -1 < lam.re) (hlam' : lam.re < (μ + ν + 1).re) :
      Tendsto (fun R => ∫ t in (0 : ℝ)..R, besselJ μ (a * t) * besselJ ν (b * t) * (t : ℂ) ^ (-lam))
        atTop (𝓝 ((b : ℂ) ^ ν * Gamma ((μ + ν - lam + 1) / 2) /
          (2 ^ lam * (a : ℂ) ^ (ν - lam + 1) * Gamma ((μ - ν + lam + 1) / 2)) *
          DLMF.Hypergeometric.regularizedGaussHypergeometric ((μ + ν - lam + 1) / 2)
            ((ν - μ - lam + 1) / 2) (ν + 1) ((b / a : ℝ) ^ 2))) := by sorry
  ```
  Without lean-DLMF the `₂F̃₁` at `b²/a² < 1` is Mathlib's `Complex.regularizedGaussHGFun`.
  *Present.* lean-DLMF `besselJ_sonine_angular` is (a) after `r = a sin t`;
  `integral_besselJ_mul_besselJ_cpow` is (c) at `a = b` (absolutely convergent range
  `0 < Re λ`); `besselJ_mul_besselJ_sonine_angular` is Sonine's second finite integral. The
  unequal-argument case (c) and (b) are not proved.
  *Route.* (a) substitution in `besselJ_sonine_angular`. (c) Insert the series of
  `J_ν(bt)` and use the Mellin transform of `J_μ(at)` (10.13) termwise; since the termwise
  integrals are only conditionally convergent, either use Abel regularization
  `e^{-εt}` with lean-DLMF's Laplace transforms of `t^{α}J_μ(at)` (`besselJ_laplace_integral`)
  and let `ε → 0`, or the Mellin–Parseval formula (TauCeti
  `TauCeti.integral_mul_comp_mul_eq_mellinInv`) with the Mellin transforms of both factors and
  a Barnes-integral evaluation of `₂F₁`. (b) is (c) at `λ = μ - ν - 1`, where the series
  collapses to `(1 - b²/a²)^{μ-ν-1}`, plus the vanishing for `k > a` by symmetry. Handling
  conditional convergence at infinity is the hard step.
  *Size.* M for (a) and the equal-argument cases; L for (c) with conditional convergence.

* **10.14. Hankel translation and convolution.** Let `ν > -1/2` and set `𝔧_ν(0) = 1`.
  For `z ≠ 0` use `𝔧_ν(z) = Γ(ν+1)(z/2)^{-ν} J_ν(z)` with principal powers. Set
  `dm_ν = r^{2ν+1} dr / (2^ν Γ(ν+1))`, `f̃(k) = ∫ f 𝔧_ν(k·) dm_ν = k^{-ν} 𝓗_ν[r^ν f](k)`. With
  `D_ν(x,y,z) = 2^{3ν-1} Γ(ν+1)² / (Γ(ν+1/2)√π) (xyz)^{-2ν} Δ(x,y,z)^{2ν-1}` for
  `|x-y| < z < x+y` (`Δ` the triangle area) and `0` otherwise: `D_ν ≥ 0` is symmetric,
  `∫ D_ν(x,y,z) dm_ν(z) = 1`, and `∫ 𝔧_ν(zt) D_ν(x,y,z) dm_ν(z) = 𝔧_ν(xt) 𝔧_ν(yt)` for
  `x, y > 0`, `t ∈ ℝ`. The convolution `f # g` satisfies `‖f # g‖₁ ≤ ‖f‖₁ ‖g‖₁`,
  `(f # g)~ = f̃ g̃` for `f, g ∈ L¹(dm_ν)`, and Young's inequality
  `‖f # g‖_r ≤ ‖f‖_p ‖g‖_q`, `1/r = 1/p + 1/q - 1`, `1 ≤ p, q, r ≤ ∞`.
  *Lean shape.*
  ```lean
  theorem SFIT.integral_besselJNormalized_mul_hankelTriangleKernel {ν : ℝ} (hν : -1 / 2 < ν)
      {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
      ∫ z, besselJNormalized ν (z * t) * hankelTriangleKernel ν x y z ∂(hankelMeasure ν) =
        besselJNormalized ν (x * t) * besselJNormalized ν (y * t) := by sorry

  theorem SFIT.eLpNorm_hankelConvolution_le {ν : ℝ} (hν : -1 / 2 < ν) {p q r : ℝ≥0∞}
      (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) {f g : ℝ → ℂ}
      (hf : MemLp f p (hankelMeasure ν)) (hg : MemLp g q (hankelMeasure ν)) :
      eLpNorm (hankelConvolution ν f g) r (hankelMeasure ν) ≤
        eLpNorm f p (hankelMeasure ν) * eLpNorm g q (hankelMeasure ν) := by sorry
  ```
  plus symmetry, nonnegativity, the normalization (the case `t = 0`), the `L¹` bound and the
  multiplicativity of the normalized transform.
  *Present.* Nothing in the siblings beyond Graf's addition theorem for integer order
  (`hasSum_besselJ_graf`) and the product integral
  `besselJ_mul_besselJ_eq_integral`.
  *Route.* The product formula is Gegenbauer's integral
  `𝔧_ν(xt)𝔧_ν(yt) = c_ν ∫₀^π 𝔧_ν(t(x²+y²-2xy cos θ)^{1/2}) sin^{2ν}θ dθ`, proved by expanding
  both sides in powers of `t` (series of `₀F₁` and the Beta integral, as in lean-DLMF's
  `besselJ_sonine_angular`) or from the Poisson integral; the substitution
  `z² = x² + y² - 2xy cos θ` gives `D_ν`. Positivity and Riesz–Thorin-free Young (by the
  Minkowski integral inequality and Hölder, since `D_ν(x,y,·) dm_ν` is a probability measure)
  finish the convolution statements.
  *Size.* L: new hypergroup machinery, though each step is classical.

* **10.15. Finite Hankel transform.** Let `ν > -1/2`, `a > 0`, `0 < j_{ν,1} < j_{ν,2} < …` all
  positive zeros of `J_ν`, `k_i = j_{ν,i}/a`. The functions `J_ν(k_i r)` are orthogonal on
  `(0,a)` for the weight `r`, with `∫₀^a r J_ν(k_i r)² dr = (a²/2) J_{ν+1}(ak_i)²`. If `f` is
  piecewise continuous on `(0,a)`, of bounded variation on every `[r₁,r₂] ⊂ (0,a)`, and
  `∫₀^a r^{1/2}|f| dr < ∞`, then for `0 < r < a` the partial sums of
  `(2/a²) Σ_i 𝓗_{ν,a}f(k_i) J_ν(k_i r) / J_{ν+1}(ak_i)²` converge to `½[f(r+) + f(r-)]`. If
  `ν ≥ 0`, `f ∈ C²(0,a]`, `f` and `r f'` are bounded near `0`, and `𝓗_{ν,a}[Δ_ν f](k_i)`
  converges absolutely, then `𝓗_{ν,a}[Δ_ν f](k_i) = -k_i² 𝓗_{ν,a}f(k_i) + a k_i f(a)J_{ν+1}(ak_i)`.
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_sum_finiteHankelTransform {ν : ℝ} (hν : -1 / 2 < ν) {a : ℝ}
      (ha : 0 < a) {j : ℕ → ℝ} (hj : IsPositiveBesselZeroSequence ν j) {f : ℝ → ℂ}
      (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioo 0 a)) {r : ℝ} (hr : r ∈ Ioo 0 a)
      (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r - δ) (r + δ)))
      {fm fp : ℂ} (hm : Tendsto f (𝓝[<] r) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r) (𝓝 fp)) :
      Tendsto (fun N => ∑ i ∈ Finset.range N, 2 / a ^ 2 *
          finiteHankelTransform ν a f (j i / a) * besselJ ν (j i / a * r) /
            besselJ (ν + 1) (j i) ^ 2) atTop (𝓝 ((fm + fp) / 2)) := by sorry
  ```
  (the synopsis's "piecewise continuous, bounded variation on compact subintervals" is only
  used near `r`, so the local hypothesis above is the natural general form), and
  `finiteHankelTransform_besselOperator` with the boundary term `a k_i f(a) J_{ν+1}(ak_i)`.
  *Present.* lean-DLMF proves orthogonality and the norm (`integral_besselJ_orthogonal`,
  `integral_mul_besselJ_sq`, for `Re ν > -1`), the zero enumeration
  (`exists_strictMono_besselJ_positive_zeros`) and interlacing; it admits the series theorem
  (`tendsto_sum_fourierBesselCoefficient`, same hypotheses on `[0,1]`).
  *Route.* Orthogonality and the operator identity are S (scaling `[0,1] → [0,a]`, integration
  by parts as in 10.6, with `J_ν'(j) = -J_{ν+1}(j)` at a zero). The series theorem is Watson's
  §18.24 argument: the partial-sum kernel `Σ_{i ≤ N} J_ν(k_i r)J_ν(k_i ρ)/J_{ν+1}(ak_i)²` is
  written as a contour integral of a meromorphic function with poles at the `k_i` (a quotient
  with denominator `J_ν(az)`) over a rectangle passing between zeros, and compared with the
  Hankel Dirichlet kernel of 10.2; this needs
  McMahon-type zero asymptotics (lean-DLMF's `ZeroAsymptotics` module is admitted through its
  imports) and bounds for `Y_ν` in the complex plane. Alternatively reduce to 10.2 through the
  equiconvergence theorem.
  *Size.* S for orthogonality and the operator identity; L for the series theorem.

**Not selected.** None; every item of the section is selected, 10.4 within family 10.3, 10.6
within family 10.5, 10.9 and 10.13 within family 10.8, and 10.11 and 10.12 within family 10.10.

## 11. The Kontorovich–Lebedev transform

Neither library defines the Macdonald function, so the section has no kernel; the libraries
supply the Gamma function with reflection and its value on the critical line, the Mellin
transform with inversion and (TauCeti) the Mellin–Parseval formula, Fourier inversion on `ℝ`,
and `Real.arcosh`. lean-DLMF closes the kernel gap almost completely: `DLMF.Bessel.besselK` is
defined for every complex order, the representation `K_ν(x) = ∫₀^∞ e^{-x cosh u}cosh(νu)du`
holds for all `ν` and `Re x > 0`, `K_ν` satisfies the modified Bessel equation, and its Mellin
transform `2^{s-2}Γ((s-ν)/2)Γ((s+ν)/2)` and Hankel's large-argument expansion are proved. Its
closure (`DLMF.Bessel.KMellin`) has 18 local modules, all sorry-free. Nothing about the index
transform itself exists anywhere: no transform, no inversion, no Plancherel, no index integral.
The section first needs a real-valued kernel `K_{iτ}(x)`, the weighted spaces `L_{ν,p}`, and
the transform.

Sources: [mathematical synopsis](SYNOPSIS.md#11-the-kontorovichlebedev-transform); [coverage inventory](STRUCTURE.md#11-the-kontorovichlebedev-transform).

**Definitions needed.**

- `SFIT.besselKIndex (τ x : ℝ) : ℝ := ∫ u in Ioi 0, Real.exp (-(x * Real.cosh u)) *
  Real.cos (τ * u)`, the real function `K_{iτ}(x)`. Junk: for `x ≤ 0` the integrand is not
  integrable and the value is `0`; all statements take `x > 0` or integrate over `Ioi 0`.
  Bridge lemma `(besselKIndex τ x : ℂ) = DLMF.Bessel.besselK (τ * I) x` for `x > 0`, from
  `besselK_eq_integral_cosh` (if lean-DLMF is a dependency or ported); this definition keeps
  the statements of the section free of lean-DLMF's integer-order limit construction.
- `SFIT.powerMeasure (c : ℝ) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  (fun x => ENNReal.ofReal (x ^ c))`; membership in `L_{ν,p}` (`1 ≤ p < ∞`) is
  `MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))`, and `L_{ν,∞}` is
  `MemLp (fun x => x ^ ν * f x) ∞ (volume.restrict (Ioi 0))`. No new space type is needed.
- `SFIT.kontorovichLebedev (f : ℝ → E) (τ : ℝ) : E := ∫ x in Ioi 0, besselKIndex τ x • f x`,
  `[NormedSpace ℝ E]`; junk `0` off integrability (11.2 supplies integrability).
- `SFIT.kontorovichLebedevWeight : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  (fun τ => ENNReal.ofReal (2 / π ^ 2 * τ * Real.sinh (π * τ)))` and
  `SFIT.kontorovichLebedevL2 : Lp ℂ 2 radialMeasure →L[ℂ] Lp ℂ 2 kontorovichLebedevWeight`
  (extension by continuity from `L¹ ∩ L²`-type simple functions; shares `SFIT.radialMeasure`
  with section 10).
- For 11.12: `SFIT.besselKReal (a τ x : ℝ) : ℝ := ∫ v in Ioi 0, Real.exp (-(x * Real.cosh v)) *
  Real.cosh (a * v) * Real.cos (τ * v)` and `SFIT.besselKImag` with `sinh`, `sin`, bridged to
  `(besselK (a + τ * I) x).re` and `.im`.

* **11.1. The kernel.** For `x > 0` and real `τ`, `K_{iτ}(x)` is real and even in `τ`, solves
  `x²y'' + xy' - (x² - τ²)y = 0`, and
  `K_{iτ}(x) = ∫₀^∞ e^{-x cosh u} cos(τu) du = ½ ∫_ℝ e^{-x cosh(u+iδ) + iτ(u+iδ)} du` for
  `0 ≤ δ < π/2`; consequently `|K_{iτ}(x)| ≤ e^{-δ|τ|} K_0(x cos δ)`. Moreover
  `cosh(πτ/2) K_{iτ}(x) = lim_{U→∞} ∫₀^U cos(x sinh u) cos(τu) du` and
  `sinh(πτ/2) K_{iτ}(x) = lim_{U→∞} ∫₀^U sin(x sinh u) sin(τu) du`.
  *Lean shape.*
  ```lean
  theorem SFIT.besselKIndex_eq_besselK {x : ℝ} (hx : 0 < x) (τ : ℝ) :
      (besselKIndex τ x : ℂ) = DLMF.Bessel.besselK (τ * I) x := by sorry

  theorem SFIT.besselKIndex_eq_integral_shift {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ}
      (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) :
      (besselKIndex τ x : ℂ) = 1 / 2 * ∫ u : ℝ,
        exp (-(x * cosh (u + δ * I)) + τ * I * (u + δ * I)) := by sorry

  theorem SFIT.abs_besselKIndex_le {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
      (hδ : δ < π / 2) :
      |besselKIndex τ x| ≤ Real.exp (-(δ * |τ|)) * besselKIndex 0 (x * Real.cos δ) := by sorry

  theorem SFIT.besselKIndex_ode (τ : ℝ) {x : ℝ} (hx : 0 < x) :
      x ^ 2 * iteratedDeriv 2 (besselKIndex τ) x + x * deriv (besselKIndex τ) x -
        (x ^ 2 - τ ^ 2) * besselKIndex τ x = 0 := by sorry

  theorem SFIT.tendsto_integral_cos_sinh_mul_cos {x : ℝ} (hx : 0 < x) (τ : ℝ) :
      Tendsto (fun U => ∫ u in (0 : ℝ)..U, Real.cos (x * Real.sinh u) * Real.cos (τ * u))
        atTop (𝓝 (Real.cosh (π * τ / 2) * besselKIndex τ x)) := by sorry
  ```
  and the sine analogue.
  *Present.* lean-DLMF `besselK_eq_integral_cosh`, `besselK_eq_half_integral` (all orders),
  `besselKMoment_neg_order` (evenness), `besselK_ode` (non-integer order, so `τ ≠ 0`),
  `hasDerivAt_besselKMoment` (differentiation under the integral).
  *Route.* Evenness, realness and the ODE are immediate from the integral (differentiate under
  the integral with lean-DLMF's kernel bounds; the ODE at `τ = 0` comes the same way, avoiding
  the integer-order limit). The contour shift is Cauchy's theorem on the strip
  `0 ≤ Im w ≤ δ` with the decay `|e^{-x cosh w}| = e^{-x cosh u cos(Im w)}` (Mathlib
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` and a limit in the width).
  The conditionally convergent forms (DLMF 10.32.6–7 at `ν = iτ`) need the shift to `δ = π/2`
  as a limit `δ → π/2-` with Abel-type control of the oscillatory tail; this is the hard step.
  *Size.* M: one contour shift and one boundary-limit argument.

* **11.2. Existence, smoothness and decay.** Let `ν < 1`, `1 ≤ p ≤ ∞`, `f ∈ L_{ν,p}`. Then
  `𝓚f(τ)` converges absolutely and uniformly in `τ`, `|𝓚f(τ)| ≤ C‖f‖_{ν,p}`, `𝓚f` is
  `C^∞` on `ℝ` (even) with every derivative bounded by a multiple of `‖f‖_{ν,p}`, and for
  `0 ≤ δ < π/2`, `|𝓚f(τ)| ≤ e^{-δ|τ|} ∫₀^∞ K_0(y cos δ)|f(y)| dy ≤ C_δ e^{-δ|τ|}‖f‖_{ν,p}`; hence
  `𝓚f ∈ L^r(0,∞)` for every `r ≥ 1`. If only `∫₀^∞ |f| K_0 dx < ∞`, `𝓚f` is continuous and
  bounded.
  *Lean shape.*
  ```lean
  theorem SFIT.integrableOn_kontorovichLebedev_integrand {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
      {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) (τ : ℝ) :
      IntegrableOn (fun x => besselKIndex τ x • f x) (Ioi 0) := by sorry

  theorem SFIT.norm_kontorovichLebedev_le {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p) {δ : ℝ}
      (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) :
      ∃ C, ∀ (f : ℝ → E), MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1)) → ∀ τ,
        ‖kontorovichLebedev f τ‖ ≤
          C * Real.exp (-(δ * |τ|)) *
            (eLpNorm f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))).toReal := by sorry

  theorem SFIT.contDiff_kontorovichLebedev {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p) {f : ℝ → E}
      (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) :
      ContDiff ℝ ∞ (kontorovichLebedev f) := by sorry
  ```
  with the `p = ∞` variants, the derivative bounds, and `MemLp (kontorovichLebedev f) r` for
  all `r`.
  *Present.* lean-DLMF `norm_besselK_le` (a cruder `Γ(s)(x/2)^{-s}` bound) and the kernel
  moment bounds `norm_cosh_pow_mul_besselKKernel_le`.
  *Route.* Hölder with the weight split `x^{ν-1/p}·x^{1/p-ν}`; the dual norm
  `‖x^{1/p-ν} K_0(x cos δ)‖_{p'}` is finite exactly because `ν < 1` (log singularity at `0`,
  exponential decay at `∞`); derivatives `∂_τ^k K_{iτ}(x) = ∫ u^k e^{-x cosh u}(±cos/sin) du` are
  bounded by `∫ u^k e^{-x cosh u} du`, which has the same two regimes. Decay from 11.1.
  *Size.* S–M: Hölder and differentiation under the integral, once 11.1 is in place.

* **11.3. Lebedev's inversion theorem.** Let `φ` be piecewise continuous on `(0,∞)`, of bounded
  variation on every compact subinterval, with `∫₀^{1/2}|φ(x)| log(1/x) dx < ∞` and
  `∫_{1/2}^∞ x^{1/2}|φ(x)| dx < ∞`. Then for every `x > 0`,
  `lim_{T→∞} (2/(π² x)) ∫₀^T τ sinh(πτ) K_{iτ}(x) 𝓚φ(τ) dτ = ½[φ(x+) + φ(x-)]`.
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_kontorovichLebedev_inversion {φ : ℝ → ℂ}
      (h₀ : IntegrableOn (fun x => Real.log (1 / x) * φ x) (Ioc 0 (1 / 2)))
      (h₁ : IntegrableOn (fun x => Real.sqrt x * φ x) (Ioi (1 / 2))) {x : ℝ} (hx : 0 < x)
      (hbv : ∃ δ > 0, BoundedVariationOn φ (Icc (x - δ) (x + δ)))
      {φm φp : ℂ} (hm : Tendsto φ (𝓝[<] x) (𝓝 φm)) (hp : Tendsto φ (𝓝[>] x) (𝓝 φp)) :
      Tendsto (fun T => 2 / (π ^ 2 * x) * ∫ τ in (0 : ℝ)..T,
          (τ * Real.sinh (π * τ) * besselKIndex τ x : ℝ) • kontorovichLebedev φ τ)
        atTop (𝓝 ((φm + φp) / 2)) := by sorry
  ```
  (only local bounded variation is used, as in 10.2.)
  *Present.* Nothing beyond the kernel facts of 11.1.
  *Route.* Lebedev's route: Fubini gives `∫ φ(y) Λ_T(x,y) dy` with
  `Λ_T(x,y) = (2/π²x)∫₀^T τ sinh(πτ)K_{iτ}(x)K_{iτ}(y) dτ`; the Macdonald-type closed form of
  the truncated kernel (from the ODE for `K_{iτ}` in `τ`-Wronskian form, the analogue of
  Lommel's integral in the index) reduces `Λ_T` to a Dirichlet-type kernel in `log(y/x)`, and
  the Dirichlet–Jordan theorem (gap 1.10) concludes. Uniform asymptotics of `K_{iτ}(x)` for
  large `τ` (lean-DLMF proves only fixed-order large-argument expansions) are the hard step;
  Yakubovich's alternative proves 11.4 first and derives pointwise convergence.
  *Size.* L: a new localization argument with index asymptotics.

* **11.4. Inversion in `L_{ν,p}` and uniqueness.** For `0 < ε < π` put
  `(I_ε g)(x) = (2/(π² x^{1-ε})) ∫₀^∞ τ sinh((π-ε)τ) K_{iτ}(x) g(τ) dτ`. If `g = 𝓚f`,
  `f ∈ L_{ν,p}`, `ν < 1`, `1 ≤ p ≤ ∞`, then
  `(I_ε g)(x) = (x^ε sin ε/π) ∫₀^∞ K_1(R) R^{-1} y f(y) dy`, `R = (x² + y² - 2xy cos ε)^{1/2}`.
  If `0 < ν < 1` and `1 ≤ p < ∞`, then `I_ε 𝓚f → f` in `L_{ν,p}` and a.e. as `ε → 0+`; hence
  `𝓚f = 0` implies `f = 0` a.e. A function `g` is `𝓚f` for some `f ∈ L_{ν,p}`
  (`0 < ν < 1`, `1 ≤ p < ∞`) iff `g ∈ L^r(0,∞)` for some `r ≥ 1` and `I_ε g` converges in
  `L_{ν,p}` as `ε → 0+`.
  *Lean shape.*
  ```lean
  theorem SFIT.kontorovichLebedevRegularizedInverse_kontorovichLebedev_eq {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
      {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) {ε : ℝ}
      (hε₀ : 0 < ε) (hε : ε < π) {x : ℝ} (hx : 0 < x) :
      2 / (π ^ 2 * x ^ (1 - ε)) * ∫ τ in Ioi 0,
          (τ * Real.sinh ((π - ε) * τ) * besselKIndex τ x : ℝ) • kontorovichLebedev f τ =
        x ^ ε * Real.sin ε / π * ∫ y in Ioi 0,
          (besselKReal 1 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos ε)) /
            Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos ε) * y : ℝ) • f y := by sorry

  theorem SFIT.ae_eq_zero_of_kontorovichLebedev_eq_zero {ν p : ℝ} (hν₀ : 0 < ν)
      (hν : ν < 1) (hp : 1 ≤ p) (hp' : p < ∞) {f : ℝ → ℂ}
      (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1)))
      (h : ∀ τ, kontorovichLebedev f τ = 0) : f =ᵐ[volume.restrict (Ioi 0)] 0 := by sorry
  ```
  plus the `L_{ν,p}` and a.e. convergence statements and the range characterization
  (`besselKReal 1 0 r = ∫₀^∞ e^{-r cosh v} cosh v dv = K_1(r)`, defined for 11.12).
  *Present.* Nothing.
  *Route.* The closed form is Fubini plus 11.6 (second display at `α = π - ε`). The kernel
  `x^ε sin ε/π · K_1(R)/R · y` is an approximate identity for the Mellin convolution structure
  on `(0,∞)` (homogeneous of degree `-1` in `(x,y)` up to the factor `x^ε` and concentrating at
  `y = x`); `L_{ν,p}` convergence follows from the Mellin-convolution form of Minkowski's
  inequality, and a.e. convergence from a maximal inequality. The range characterization is the
  hard step (Yakubovich, *Index transforms*, Ch. 2).
  *Size.* L.

* **11.5. Parseval relation and Plancherel theorem.** For `f ∈ L²((0,∞), x dx)` the truncations
  `∫_{1/N}^N f(x)K_{iτ}(x) dx` converge in `L²((0,∞), (2/π²)τ sinh(πτ) dτ)`; the limit `𝓚f`
  satisfies `∫ x f ḡ dx = (2/π²)∫ τ sinh(πτ) 𝓚f \overline{𝓚g} dτ`, and `𝓚` is a linear isometry
  of `L²(x dx)` onto `L²((2/π²)τ sinh(πτ)dτ)` with inverse the `L²(x dx)`-limit of
  `(2/(π²x))∫₀^N τ sinh(πτ)K_{iτ}(x)𝓚f(τ) dτ`. The Parseval identity holds pointwise, as
  absolutely convergent integrals, when `g ∈ L¹(K_0(x cos δ) dx)` and
  `𝓚f ∈ L¹(τ e^{(π-δ)τ} dτ)` for some `δ ∈ [0, π/2)` (with `f` the absolutely convergent
  inverse transform of `𝓚f`). In Sneddon's measure it reads
  `∫ x^{-1} f ḡ dx = (2/π²)∫ τ sinh(πτ) 𝓚[x^{-1}f] \overline{𝓚[x^{-1}g]} dτ`.
  *Lean shape.*
  ```lean
  theorem SFIT.isometry_kontorovichLebedevL2 : Isometry kontorovichLebedevL2 := by sorry
  theorem SFIT.surjective_kontorovichLebedevL2 :
      Function.Surjective kontorovichLebedevL2 := by sorry
  noncomputable def SFIT.kontorovichLebedevLinearIsometryEquiv :
      Lp ℂ 2 radialMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 kontorovichLebedevWeight := …
  theorem SFIT.kontorovichLebedevL2_ae_eq {f : Lp ℂ 2 radialMeasure}
      (hf : IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0)) :
      kontorovichLebedevL2 f =ᵐ[kontorovichLebedevWeight] kontorovichLebedev f := by sorry
  ```
  plus the truncation limits, the explicit inverse, and the pointwise Parseval identity.
  *Present.* Nothing.
  *Route.* The cleanest route is Mellin: by 11.8, `𝓚` is a Mellin multiplier
  `𝓜[x f](s) ↦ 2^{-1-s}Γ((1-s+iτ)/2)Γ((1-s-iτ)/2)` on the critical line `Re s = 1/2` of
  `L²(x dx)`, and the Mellin–Plancherel theorem (gap 6.10) with Barnes's first lemma
  (giving `|…|²` integrals) yields the isometry; surjectivity from the inversion formula on a
  dense class (11.3 or 11.4). Alternatively Lebedev's original route through 11.6.
  *Size.* L.

* **11.6. Index integrals of Macdonald type.** For `x, y > 0` and `|α| < π`,
  `∫₀^∞ K_{iτ}(x)K_{iτ}(y) cosh(ατ) dτ = (π/2) K_0((x² + y² + 2xy cos α)^{1/2})`, and
  `∫₀^∞ τ sinh(ατ) K_{iτ}(x)K_{iτ}(y) dτ = (π xy sin α/2) K_1(R)/R`,
  `R = (x² + y² + 2xy cos α)^{1/2}`; at `α = 0`, `∫ K_{iτ}(x)K_{iτ}(y) dτ = (π/2)K_0(x+y)`; and
  `K_{iτ}(x)K_{iτ}(y) = ∫₀^∞ K_0((x² + y² + 2xy cosh ξ)^{1/2}) cos(ξτ) dξ`.
  *Lean shape.*
  ```lean
  theorem SFIT.integral_besselKIndex_mul_besselKIndex_mul_cosh {x y α : ℝ} (hx : 0 < x)
      (hy : 0 < y) (hα : |α| < π) :
      IntegrableOn (fun τ => besselKIndex τ x * besselKIndex τ y * Real.cosh (α * τ)) (Ioi 0) ∧
      ∫ τ in Ioi 0, besselKIndex τ x * besselKIndex τ y * Real.cosh (α * τ) =
        π / 2 * besselKIndex 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) := by
    sorry

  theorem SFIT.besselKIndex_mul_besselKIndex_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (τ : ℝ) :
      besselKIndex τ x * besselKIndex τ y = ∫ ξ in Ioi 0,
        besselKIndex 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh ξ)) *
          Real.cos (ξ * τ) := by sorry
  ```
  and the `τ sinh(ατ)` form with `K_1`.
  *Present.* lean-DLMF Graf-type addition exists only for `J` at integer order; nothing for
  `K` products.
  *Route.* Prove the last display first: insert the cosh representation for both factors,
  change variables `(u,v) ↦ (u+v, u-v)` and use `cosh u + cosh v = 2 cosh((u+v)/2)cosh((u-v)/2)`
  together with the representation of `K_0` (this is the Macdonald product formula
  `K_ν(x)K_ν(y) = ½∫ exp(-½[t + (x²+y²)/t] ) K_ν(xy/t) dt/t` in disguise; the Schläfli form
  `besselK_ofReal_eq_integral_schlafli` of lean-DLMF is the convenient input). Then Fourier
  cosine inversion (gap 2.12, Mathlib `Integrable.fourierInv_fourier_eq`) gives the first
  display at `α = iξ` and analytic continuation in `α` (both sides holomorphic in the strip
  `|Re α| < π`, identity theorem) the general one; differentiate in `α` for the second.
  *Size.* M.

* **11.7. Exponential and trigonometric pairs.** [Family: 11.7, 11.9, 11.10]
  (a) For `f ∈ L_{ν,p}`, `ν < 1`, `p ≥ 1`: `𝓚f(τ) = ∫₀^∞ cos(τu) (𝓛f)(cosh u) du`, all
  integrals absolutely convergent.
  (b) For `0 < |θ| < π`, `∫₀^∞ e^{-x cos θ} K_{iτ}(x) dx = π sinh(θτ)/(sin θ sinh(πτ))` (with
  value `πτ/sinh(πτ)` at `θ = 0`), and for `α > 0`,
  `∫₀^∞ e^{-x cosh α} K_{iτ}(x) dx = π sin(ατ)/(sinh α sinh(πτ))`; equivalently
  `𝓛[π^{-1} sinh(πτ) K_{iτ}](p) = sin(τ arcosh p)/(p² - 1)^{1/2}` for `p > 1`.
  (c) Lebedev's expansion `x e^{-x cos θ} = (2/(π sin θ))∫₀^∞ τ sinh(θτ) K_{iτ}(x) dτ` for
  `x > 0`, `0 < |θ| < π/2` (corrected range; see the corrections file), and the plane wave
  `e^{-x cos φ} = (2/π)∫₀^∞ cosh(φτ) K_{iτ}(x) dτ` for `|φ| < π/2`.
  (d) For `x > 0`, real `a` and `|b| < π/2`:
  `∫₀^∞ cos(aτ) K_{iτ}(x) dτ = (π/2) e^{-x cosh a}`,
  `∫₀^∞ τ sin(aτ) K_{iτ}(x) dτ = (π/2) x sinh a e^{-x cosh a}`,
  `∫₀^∞ sin(aτ) sinh(bτ) K_{iτ}(x) dτ = (π/2) e^{-x cos b cosh a} sin(x sin b sinh a)`,
  `∫₀^∞ cos(aτ) cosh(bτ) K_{iτ}(x) dτ = (π/2) e^{-x cos b cosh a} cos(x sin b sinh a)`, and the
  improper limit `b → π/2`.
  *Lean shape.*
  ```lean
  theorem SFIT.integral_exp_neg_mul_cos_mul_besselKIndex {θ : ℝ} (hθ₀ : θ ≠ 0)
      (hθ : |θ| < π) (τ : ℝ) (hτ : τ ≠ 0) :
      ∫ x in Ioi 0, Real.exp (-(x * Real.cos θ)) * besselKIndex τ x =
        π * Real.sinh (θ * τ) / (Real.sin θ * Real.sinh (π * τ)) := by sorry

  theorem SFIT.integral_cos_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) :
      ∫ τ in Ioi 0, Real.cos (a * τ) * besselKIndex τ x = π / 2 * Real.exp (-(x * Real.cosh a)) :=
    by sorry

  theorem SFIT.integral_mul_sinh_mul_besselKIndex {x θ : ℝ} (hx : 0 < x) (hθ₀ : θ ≠ 0)
      (hθ : |θ| < π / 2) :
      ∫ τ in Ioi 0, τ * Real.sinh (θ * τ) * besselKIndex τ x =
        π * Real.sin θ / 2 * x * Real.exp (-(x * Real.cos θ)) := by sorry
  ```
  (the `τ = 0` value of (b) is `πτ/sinh(πτ)`'s limit; state it at `τ = 0` separately as
  `θ/sin θ`; integrability statements accompany each identity).
  *Present.* lean-DLMF `besselK_eq_integral_cosh`; its Fourier table
  `fourierTransform_sinh_div_sinh` (DLMF Table 1.14.1, real parameter) gives the elementary
  integral `∫₀^∞ cos(τu)/(cosh u + cos θ) du` after Fourier inversion.
  *Route.* (a), (b): Fubini with the cosh representation gives `∫₀^∞ cos(τu)/(cos θ + cosh u) du`,
  evaluated by the sinh-ratio Fourier pair and Fourier inversion (for `cosh α` replace `θ` by
  `iα` through the identity theorem). (d): Fourier cosine inversion of 11.1 (gap 2.12), then
  `a ↦ a + ib` by analytic continuation and differentiation in `a`. (c): differentiate the plane
  wave in `φ`; absolute convergence needs the large-`τ` decay `K_{iτ}(x) = O(τ^{-1/2}e^{-πτ/2})`
  (uniform in compact `x`-sets), which is the one nontrivial input (from 11.1 with
  `δ → π/2-`, or a steepest-descent estimate).
  *Size.* M: elementary evaluations plus one index-asymptotic bound.

* **11.8. Mellin transform structure.** For `Re s > 0`,
  `∫₀^∞ K_{iτ}(x) x^{s-1} dx = 2^{s-2} Γ((s+iτ)/2) Γ((s-iτ)/2)`, absolutely convergent. For
  `f ∈ L_{ν,p}`, `1 ≤ p ≤ 2`, `ν < 1`:
  `𝓚f(τ) = (2πi)^{-1} ∫_{ν-i∞}^{ν+i∞} 2^{-1-s} Γ((1-s+iτ)/2) Γ((1-s-iτ)/2) 𝓜f(s) ds`, both
  integrals absolutely convergent (for `p > 1`, `𝓜f` is the `L^{p'}` Mellin transform on the
  line).
  *Lean shape.*
  ```lean
  theorem SFIT.mellin_besselKIndex (τ : ℝ) {s : ℂ} (hs : 0 < s.re) :
      MellinConvergent (fun x => (besselKIndex τ x : ℂ)) s ∧
      mellin (fun x => (besselKIndex τ x : ℂ)) s =
        2 ^ (s - 2) * Gamma ((s + τ * I) / 2) * Gamma ((s - τ * I) / 2) := by sorry

  theorem SFIT.kontorovichLebedev_eq_mellinInv {ν : ℝ} (hν : ν < 1) {f : ℝ → ℂ}
      (hf : MellinConvergent f ν) (hMf : VerticalIntegrable (mellin f) ν) (τ : ℝ) :
      kontorovichLebedev f τ = 1 / (2 * π) * ∫ t : ℝ,
        2 ^ (-1 - (ν + t * I)) * Gamma ((1 - (ν + t * I) + τ * I) / 2) *
          Gamma ((1 - (ν + t * I) - τ * I) / 2) * mellin f (ν + t * I) := by sorry
  ```
  The `p = 1` case is the shape above (`f ∈ L_{ν,1}` is exactly `MellinConvergent f ν`); the
  `1 < p ≤ 2` case needs the `L^p` Mellin transform (gap 6.10 and Hausdorff–Young, gap 2.3).
  *Present.* lean-DLMF `mellin_besselK` (`|Re ν| < Re s`, here `0 < Re s`) and
  `verticalIntegrable_mellin_besselK`; TauCeti `TauCeti.integral_mul_comp_mul_eq_mellinInv`
  (Mellin–Parseval). The Mellin formula is shared with gap 6.13.
  *Route.* First display: `besselKIndex_eq_besselK` and `mellin_besselK`. Second: TauCeti's
  Parseval formula at `x = 1` with `h = K_{iτ}`, the vertical integrability of the Gamma
  product from Stirling (TauCeti's vertical Gamma bounds, as used in `KMellin`).
  *Size.* S for `p = 1`; M for `1 < p ≤ 2`.

* **11.11. Transform of the modified Bessel operator.** Let `f` be twice differentiable on
  `(0,∞)`, `A f = x² f'' + x f' - x² f`, let `𝓚[x^{-1}f]` and `𝓚[x^{-1}Af]` converge absolutely,
  and let `x[f'(x)K_{iτ}(x) - f(x)∂_xK_{iτ}(x)] → 0` as `x → 0+` and `x → ∞`. Then
  `𝓚[x^{-1}Af](τ) = -τ² 𝓚[x^{-1}f](τ)`.
  *Lean shape.*
  ```lean
  theorem SFIT.kontorovichLebedev_modifiedBesselOperator {f f' f'' : ℝ → ℂ} {τ : ℝ}
      (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
      (hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' x) x)
      (h₁ : IntegrableOn (fun x => besselKIndex τ x * f x / x) (Ioi 0))
      (h₂ : IntegrableOn (fun x => besselKIndex τ x * (x * f'' x + f' x - x * f x)) (Ioi 0))
      (h0 : Tendsto (fun x => x * (f' x * besselKIndex τ x -
        f x * deriv (besselKIndex τ) x)) (𝓝[>] 0) (𝓝 0))
      (hinf : Tendsto (fun x => x * (f' x * besselKIndex τ x -
        f x * deriv (besselKIndex τ) x)) atTop (𝓝 0)) :
      kontorovichLebedev (fun x => x * f'' x + f' x - x * f x) τ =
        -(τ : ℂ) ^ 2 * kontorovichLebedev (fun x => f x / x) τ := by sorry
  ```
  *Present.* lean-DLMF `besselK_ode` (non-integer order).
  *Route.* Integration by parts twice on `(ε, R)` with the ODE of 11.1 in the form
  `(xK')' = (x - τ²/x)K`.
  *Size.* S.

* **11.12. The Lebedev–Skalskaya transforms.** For real `a`, `x > 0` and real `τ`,
  `Re K_{a+iτ}(x) = ∫₀^∞ e^{-x cosh v} cosh(av) cos(τv) dv` and
  `Im K_{a+iτ}(x) = ∫₀^∞ e^{-x cosh v} sinh(av) sin(τv) dv`, both bounded by `K_a(x)` in absolute
  value. The transforms `𝓚^{Re} f(τ) = ∫₀^∞ Re K_{1/2+iτ}(x) f(x) dx` and `𝓚^{Im}` converge
  absolutely for `f ∈ L_{ν,p}`, `1 ≤ p < ∞`, `-1 < ν < 1/2`, and
  `f(x) = (4/π²)∫₀^∞ cosh(πτ) Re K_{1/2+iτ}(x) 𝓚^{Re}f(τ) dτ` (and the same with `Im`), the
  outer integrals as limits of regularized integrals; `f ↦ 𝓚^{Re}f`, defined on `L²(0,∞)` as a
  limit in mean, is an isometry of `L²(0,∞)` onto `L²((0,∞), (4/π²)cosh(πτ) dτ)`.
  *Lean shape.*
  ```lean
  theorem SFIT.besselKReal_eq_re_besselK (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
      besselKReal a τ x = (DLMF.Bessel.besselK (a + τ * I) x).re := by sorry

  theorem SFIT.abs_besselKReal_le (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
      |besselKReal a τ x| ≤ besselKReal a 0 x := by sorry

  theorem SFIT.isometry_lebedevSkalskayaReL2 :
      Isometry lebedevSkalskayaReL2 := by sorry
  ```
  with `lebedevSkalskayaReL2 : Lp ℂ 2 (volume.restrict (Ioi 0)) →L[ℂ]
  Lp ℂ 2 lebedevSkalskayaWeight` defined like `kontorovichLebedevL2`, its surjectivity, and the
  pointwise inversion formulas under a stated regularization (Yakubovich's `ε`-regularization,
  analogous to 11.4).
  *Present.* lean-DLMF `besselK_eq_integral_cosh` gives the kernel representations at complex
  order; Mathlib `Complex.Gamma_mul_Gamma_one_sub` and TauCeti
  `Complex.norm_Gamma_sq_of_re_eq_one_half` give the weight `|Γ(1/2 + iτ)|² = π/cosh(πτ)`.
  *Route.* Kernel facts: S. The `L²` theory by the Mellin route of 11.5: the Mellin transform of
  `Re K_{1/2+iτ}` is a sum of two Gamma products, and the multiplier has modulus fixed by the
  critical-line identity; inversion from the same multiplier.
  *Size.* S for the kernel facts; L for the transforms.

**Not selected.** None; every item of the section is selected, 11.9 and 11.10 within family
11.7.

## 12. The Mehler–Fock and other index transforms

The libraries have no Legendre function of non-integer degree, no Ferrers, conical, Jacobi or
Whittaker function. Mathlib's Gauss series stops at `|z| < 1`; TauCeti's
`Complex.eulerIntegral` is defined and analytic on the cut plane and, at the parameters of the
conical and Olevskii kernels (`0 < Re b < Re c`), already *is* the kernel for all `x > -1` and
`y ≥ 0`, but nothing about it is proved beyond analyticity and trivial values. lean-DLMF has the
whole Legendre apparatus: the continued `₂F₁`, `legendreP`, `associatedP`, `olverQ`, Ferrers
functions, and among proved results Laplace's integral for `P_ν(x)`, `x ≥ 1`, DLMF 14.12.4
(`∫₀^∞ cosh((ν+½)t)(x + cosh t)^{-μ-½} dt`), the fractional-integral representation 14.12.5,
Mehler's form of `Q_ν` on `(1,∞)`, the conical connection 14.20.6, the conical Stieltjes and
product integrals 14.20.13–14, and the half-order values. It defines the generalized
Mehler–Fock pair but proves nothing about it. The section first needs the conical function
`P_{-1/2+iτ}(x)` on `[1,∞)` (and the Ferrers conical function on `(-1,1)`), its order-`m`
companions, and the transform.

Sources: [mathematical synopsis](SYNOPSIS.md#12-the-mehlerfock-and-other-index-transforms); [coverage inventory](STRUCTURE.md#12-the-mehlerfock-and-other-index-transforms).

**Definitions needed.**

- `SFIT.conicalP (τ x : ℝ) : ℂ := Complex.eulerIntegral (1 / 2 - τ * I) (1 / 2 + τ * I) 1
  ((1 - x) / 2)`, which is `P_{-1/2+iτ}(x)` for `x > 1` and the Ferrers conical function
  `𝖯_{-1/2+iτ}(x)` for `-1 < x < 1` (same `₂F₁` formula; `1 - z = (1+x)/2 > 0`). Library-only
  (TauCeti). Junk: for `x ≤ -1` the Euler integrand `(1 - zt)^{-a}` crosses the branch cut and
  the value is meaningless but finite; nothing uses it. Bridges:
  `conicalP τ x = DLMF.Legendre.legendreP (-1/2 + τ * I) x` (`x > 1`, through
  `regularizedGaussHypergeometricIntegral_eq_eulerIntegral` and the agreement of lean-DLMF's
  shifted continuation with the Euler integral when `0 < Re b < Re c`) and
  `= DLMF.Legendre.conicalP τ 0 x` (`-1 < x < 1`). Also prove `(conicalP τ x).im = 0` for
  `x > -1`, so that a real-valued `SFIT.conicalPReal` can be used where convenient.
- `SFIT.conicalPOrder (m : ℕ) (τ x : ℝ) : ℂ`, the function `P^{-m}_{-1/2+iτ}(x)` for `x > 1`,
  defined by the Mehler form of 12.1 (an integral over `(0, arcosh x)`, junk `0` for `x ≤ 1`)
  and bridged to `DLMF.Legendre.associatedP (-1/2 + τ * I) (-m) x`.
- `SFIT.mehlerFock (f : ℝ → E) (τ : ℝ) : E := ∫ x in Ioi 1, conicalP τ x • f x`, and
  `SFIT.mehlerFockOrder m f τ` with `conicalPOrder m`; junk `0` off integrability. Note that
  lean-DLMF's `mehlerFockTransform μ g τ` is the *inverse* direction with the generalized weight
  and an improper integral; record the bridge, do not reuse the name.
- `SFIT.mehlerFockWeight : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
  (fun τ => ENNReal.ofReal (τ * Real.tanh (π * τ)))` and `SFIT.mehlerFockL2 :
  Lp ℂ 2 (volume.restrict (Ioi 1)) →L[ℂ] Lp ℂ 2 mehlerFockWeight`.
- `SFIT.olevskiiKernel (a τ y : ℝ) : ℂ := Gamma (2 * a) * Complex.eulerIntegral (a + τ * I)
  (a - τ * I) (2 * a) (-y)` (library-only; correct for `a > 0`, `y ≥ 0`) and
  `SFIT.olevskii a f τ` as the integral over `(0,∞)`; the `L²` version as above with weight
  `τ sinh(2πτ) |Γ(a+iτ)|⁴`.

* **12.1. Conical functions.** [Family: 12.1, 12.4] (a) For `α ≥ 0` and real `τ`,
  `P_{-1/2+iτ}(cosh α)` is real and even in `τ`, and
  `P_{-1/2+iτ}(cosh α) = (√2/π)∫₀^α cos(τt)(cosh α - cosh t)^{-1/2} dt
  = (√2/π) coth(πτ) ∫_α^∞ sin(τt)(cosh t - cosh α)^{-1/2} dt` (the second for `τ ≠ 0`, as an
  absolutely convergent integral). Hence `|P_{-1/2+iτ}(x)| ≤ P_{-1/2}(x)` for `x ≥ 1`, and
  `∫₀^∞ P_{-1/2+iτ}(cosh α) cos(τt) dτ = 1_{(0,α)}(t)[2(cosh α - cosh t)]^{-1/2}` for `t ≠ α`
  (improper in `τ`). For `m ∈ ℕ`, `P^{-m}_{-1/2+iτ}(cosh α) = (2/π)^{1/2}(sinh α)^{-m}
  Γ(m+½)^{-1} ∫₀^α cos(τt)(cosh α - cosh t)^{m-1/2} dt`. (b) (12.4) With
  `(Af)(y) = ∫_y^∞ f(x)(x-y)^{-1/2} dx`, if
  `∫₀^∞ ∫_{cosh t}^∞ |f(x)|(x - cosh t)^{-1/2} dx dt < ∞`, then
  `𝓟f(τ) = (√2/π)∫₀^∞ cos(τt)(Af)(cosh t) dt`.
  *Lean shape.*
  ```lean
  theorem SFIT.conicalP_cosh_eq_integral (τ : ℝ) {α : ℝ} (hα : 0 < α) :
      conicalP τ (Real.cosh α) = Real.sqrt 2 / π * ∫ t in (0 : ℝ)..α,
        (Real.cos (τ * t) / Real.sqrt (Real.cosh α - Real.cosh t) : ℝ) := by sorry

  theorem SFIT.conicalP_cosh_eq_integral_sin {τ : ℝ} (hτ : τ ≠ 0) {α : ℝ} (hα : 0 < α) :
      conicalP τ (Real.cosh α) = Real.sqrt 2 / π * (Real.cosh (π * τ) / Real.sinh (π * τ)) *
        ∫ t in Ioi α, (Real.sin (τ * t) / Real.sqrt (Real.cosh t - Real.cosh α) : ℝ) := by sorry

  theorem SFIT.norm_conicalP_le (τ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
      ‖conicalP τ x‖ ≤ ‖conicalP 0 x‖ := by sorry

  theorem SFIT.mehlerFock_eq_integral_cos {f : ℝ → ℂ}
      (hf : Integrable (Function.uncurry fun t x =>
        (Ioi (Real.cosh t)).indicator (fun x => f x / Real.sqrt (x - Real.cosh t)) x)
        ((volume.restrict (Ioi 0)).prod volume)) (τ : ℝ) :
      mehlerFock f τ = Real.sqrt 2 / π * ∫ t in Ioi 0,
        Real.cos (τ * t) * ∫ x in Ioi (Real.cosh t), f x / Real.sqrt (x - Real.cosh t) := by
    sorry
  ```
  plus realness, evenness, the cosine-inversion formula and the order-`m` Mehler form.
  *Present.* lean-DLMF `legendreP_laplace` (Laplace's integral, `x ≥ 1`), `associatedP_zero_order`,
  `mehlerRepresentation_ofReal` (Mehler form of `Q_ν`, `Re ν > -1`),
  `conical_associated_connection` (`P_{-1/2+iτ}` through `Q_{-1/2±iτ}`, `τ > 0`),
  `associatedP_fractional_integral` (DLMF 14.12.5), and on `(-1,1)` `conical_mehler_integral`,
  `ferrersP_mehler_dirichlet`.
  *Route.* First display: Laplace's integral
  `P_ν(cosh α) = π^{-1}∫₀^π (cosh α + sinh α cos φ)^ν dφ` with the substitution
  `e^t = cosh α + sinh α cos φ` (the classical derivation of Mehler's formula from Laplace's),
  then `cos`-symmetrize in `t ∈ (-α, α)`. Second display: the connection
  `P_{-1/2+iτ} = (i coth(πτ)/π)(Q_{-1/2+iτ} - Q_{-1/2-iτ})` (from
  `conical_associated_connection` at `μ = 0`) and Mehler's form of `Q`. The bound is immediate
  from the first display; the inversion is Fourier cosine inversion (gap 2.12) of a function
  of bounded variation away from `t = α`. Order `m`: 14.12.5 (`associatedP_fractional_integral`)
  with the first display and Fubini, or induction via `(x²-1)^{m/2}d^m/dx^m`. (b) is Fubini
  with the first display. If `conicalP` is defined by `Complex.eulerIntegral`, the first task
  is the bridge to `legendreP` or a direct substitution from Euler's integral to Mehler's form.
  *Size.* M: two substitutions and one connection formula, plus the bridge.

* **12.2. Mehler–Fock inversion theorem.** Let `f` be piecewise continuous on `(1,∞)`, of
  bounded variation on every compact subinterval, with
  `∫₁^a |f(x)|(x - 1)^{-3/4} dx < ∞` and `∫_a^∞ |f(x)| x^{-1/2} log x dx < ∞` for every `a > 1`.
  Then at every `x > 1`, `lim_{T→∞} ∫₀^T τ tanh(πτ) P_{-1/2+iτ}(x) 𝓟f(τ) dτ =
  ½[f(x+) + f(x-)]`. The same holds if `∫₁^∞ |f(x)|(x+1)^{-1/2} dx < ∞` and `f` has bounded
  variation near `x`. In the variable `x = cosh α` the pair reads
  `F(τ) = ∫₀^∞ f(cosh α) P_{-1/2+iτ}(cosh α) sinh α dα`,
  `f(cosh α) = ∫₀^∞ τ tanh(πτ) F(τ) P_{-1/2+iτ}(cosh α) dτ`.
  *Lean shape.*
  ```lean
  theorem SFIT.tendsto_mehlerFock_inversion {f : ℝ → ℂ}
      (h₁ : ∀ a > 1, IntegrableOn (fun x => (x - 1) ^ (-(3 / 4 : ℝ)) * f x) (Ioc 1 a))
      (h₂ : ∀ a > 1, IntegrableOn (fun x => x ^ (-(1 / 2 : ℝ)) * Real.log x * f x) (Ioi a))
      {x : ℝ} (hx : 1 < x) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (x - δ) (x + δ)))
      {fm fp : ℂ} (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
      Tendsto (fun T => ∫ τ in (0 : ℝ)..T,
          τ * Real.tanh (π * τ) * conicalP τ x * mehlerFock f τ) atTop
        (𝓝 ((fm + fp) / 2)) := by sorry
  ```
  and the variant under `∫₁^∞ |f|(x+1)^{-1/2} < ∞`.
  *Present.* Nothing (lean-DLMF's `mehlerFockTransform`, `mehlerFockInverse` are bare
  definitions).
  *Route.* Through the factorization 12.1(b): `𝓟 = (√2/π) 𝓕_c ∘ (A f)(cosh ·)`. Fourier cosine
  inversion with the Dirichlet–Jordan theorem (gaps 1.10, 2.12) recovers `(Af)(cosh t)`, and
  Abel's inversion (gap 13.6, the order-½ Weyl integral in the variable `cosh t`) recovers `f`;
  the work is to commute the truncation `∫₀^T` with the Abel inversion and to localize the
  bounded-variation hypothesis through `A`. Lebedev's direct route uses the Mehler–Dirichlet
  kernel `∫₀^T τ tanh(πτ)P(x)P(y) dτ` and conical asymptotics (admitted in lean-DLMF's
  `ConicalAsymptotics`).
  *Size.* L.

* **12.3. Parseval relation and Plancherel theorem.** For `g ∈ L¹((1,∞), P_{-1/2}(x) dx)` and
  `𝓟f ∈ L¹((0,∞), τ e^{(π-δ)τ} dτ)` for some `δ ∈ [0,π)` (with `f` the absolutely convergent
  inverse transform), `∫₁^∞ f g dx = ∫₀^∞ τ tanh(πτ) 𝓟f 𝓟g dτ`. The transform, defined on
  `L²(1,∞)` as the limit in mean of `∫₁^N f P_{-1/2+iτ} dx`, is an isometry of `L²(1,∞)` onto
  `L²((0,∞), τ tanh(πτ) dτ)`, with inverse the limit in mean of
  `∫₀^N τ tanh(πτ) P_{-1/2+iτ}(x) 𝓟f(τ) dτ`.
  *Lean shape.*
  ```lean
  theorem SFIT.isometry_mehlerFockL2 : Isometry mehlerFockL2 := by sorry
  theorem SFIT.surjective_mehlerFockL2 : Function.Surjective mehlerFockL2 := by sorry
  theorem SFIT.mehlerFockL2_ae_eq {f : Lp ℂ 2 (volume.restrict (Ioi 1))}
      (hf : IntegrableOn (fun x => ‖conicalP 0 x‖ * ‖f x‖) (Ioi 1)) :
      mehlerFockL2 f =ᵐ[mehlerFockWeight] mehlerFock f := by sorry
  theorem SFIT.integral_mul_eq_integral_mehlerFock_mul {f g : ℝ → ℂ} {δ : ℝ}
      (hδ₀ : 0 ≤ δ) (hδ : δ < π)
      (hg : IntegrableOn (fun x => ‖conicalP 0 x‖ * ‖g x‖) (Ioi 1))
      (hF : IntegrableOn (fun τ => τ * Real.exp ((π - δ) * τ) * ‖mehlerFock f τ‖) (Ioi 0))
      (hf : ∀ x ∈ Ioi (1 : ℝ), f x = ∫ τ in Ioi 0,
        τ * Real.tanh (π * τ) * conicalP τ x * mehlerFock f τ) :
      ∫ x in Ioi 1, f x * g x =
        ∫ τ in Ioi 0, τ * Real.tanh (π * τ) * mehlerFock f τ * mehlerFock g τ := by sorry
  ```
  (bilinear, since the kernel is real; the sesquilinear form conjugates `g` and `𝓟g`). The
  hypothesis `hf` says that `f` is the absolutely convergent inverse transform of `𝓟f`.
  *Present.* lean-DLMF `conical_product_transform` (DLMF 14.20.14) is an instance of the
  Parseval identity for `f, g` Stieltjes kernels.
  *Route.* Via 12.1(b): `𝓟` is the composite of a Fourier cosine transform (unitary on
  `L²(0,∞)` — gap 2.13) with the map `f ↦ (√2/π)(Af)(cosh t)`, whose `L²` isometry with the
  weight `τ tanh(πτ)` is checked on the dense class of 12.6-type pairs or by the Mellin
  structure; alternatively the spectral theorem for the Legendre operator on `(1,∞)`
  (Weyl–Titchmarsh), which is much heavier.
  *Size.* L.

* **12.5. Composition with the Kontorovich–Lebedev and Hankel transforms.**
  [Family: 12.5, 12.10] (a) For `x ≥ 0` and real `τ`,
  `P_{-1/2+iτ/2}(2x² + 1) = (2 cosh(πτ/2)/π)∫₀^∞ J_0(xy) K_{iτ}(y) dy`. (b) For `x > 0` and
  `Re(α + μ) > 0`, `∫₀^∞ y^{α-1} J_μ(xy) K_{iτ}(y) dy = 2^{α-2} x^μ Γ((α+μ+iτ)/2)
  Γ((α+μ-iτ)/2) ₂F̃₁((α+μ+iτ)/2, (α+μ-iτ)/2; μ+1; -x²)` (regularized). (c) With
  `ψ(y) = f(2y² + 1)`, whenever the double integral converges absolutely,
  `𝓟f(τ/2) = (8 cosh(πτ/2)/π) 𝓚[𝓗_0 ψ](τ)`. (d) (12.10) For `Re(α+μ) > 0`, `μ > -1/2`,
  `k_τ(x) = ∫₀^∞ y^{α-1}J_μ(xy)K_{iτ}(y) dy` and `𝓞f(τ) = ∫₀^∞ f(x) k_τ(x) dx`, whenever the
  double integral converges absolutely, `𝓞f = 𝓚[y^{α-1} 𝓗_μ[x^{-1}f](y)]`; the case `μ = 0`,
  `α = 1` is (c) after `x ↦ 2x² + 1`.
  *Lean shape.*
  ```lean
  theorem SFIT.conicalP_eq_integral_besselJ_mul_besselKIndex {x : ℝ} (hx : 0 ≤ x) (τ : ℝ) :
      conicalP (τ / 2) (2 * x ^ 2 + 1) = 2 * Real.cosh (π * τ / 2) / π *
        ∫ y in Ioi 0, besselJ 0 (x * y) * besselKIndex τ y := by sorry

  theorem SFIT.integral_cpow_mul_besselJ_mul_besselKIndex {α μ : ℂ} (hαμ : 0 < (α + μ).re)
      {x : ℝ} (hx : 0 < x) (τ : ℝ) :
      ∫ y in Ioi 0, (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y =
        2 ^ (α - 2) * (x : ℂ) ^ μ * Gamma ((α + μ + τ * I) / 2) * Gamma ((α + μ - τ * I) / 2) *
          DLMF.Hypergeometric.regularizedGaussHypergeometric ((α + μ + τ * I) / 2)
            ((α + μ - τ * I) / 2) (μ + 1) (-(x : ℂ) ^ 2) := by sorry

  theorem SFIT.mehlerFock_eq_kontorovichLebedev_hankelTransform {f : ℝ → ℂ}
      (hf : Integrable (Function.uncurry fun y u =>
        f (2 * u ^ 2 + 1) * u * besselJ 0 (y * u) * besselKIndex τ y)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) (τ : ℝ) :
      mehlerFock f (τ / 2) = 8 * Real.cosh (π * τ / 2) / π *
        kontorovichLebedev (hankelTransform 0 (fun u => f (2 * u ^ 2 + 1))) τ := by sorry
  ```
  *Present.* lean-DLMF `integrableOn_and_integral_exp_mul_besselJ_mul` (`∫ e^{-st}J_0(wt) dt =
  (s² + w²)^{-1/2}`), `besselK_eq_integral_cosh`, `associatedP_cosh_integral` (DLMF 14.12.4),
  `besselJ_laplace_integral` (Laplace transforms of `t^{α-1}J_μ`, regularized Gauss form).
  *Route.* (a): insert the cosh representation of `K_{iτ}`, integrate in `y` first
  (Lipschitz–Hankel), and recognize `∫₀^∞ cos(τu)(x² + cosh²u)^{-1/2} du` as DLMF 14.12.4 at
  `μ = 0`, `ν = -1/2 + iτ/2`, `cosh α = 2x² + 1` after `v = 2u` (the Gamma factor is
  `Γ(½ ± iτ/2) = π/cosh(πτ/2)`, Mathlib's reflection). (b): same with the Laplace transform of
  `y^{α-1}J_μ(xy)` at `s = cosh u` and an Euler-integral evaluation in `u`, or Mellin–Parseval
  with `mellin_besselK` and the Mellin transform of `J_μ` (Barnes integral for `₂F₁`). (c), (d):
  Fubini. The `₂F₁` beyond the unit disc requires lean-DLMF's continuation or TauCeti's Euler
  integral (valid when `Re(α + μ) < 2(μ + 1)`); the explicit weighted-space inversion of 12.10
  is not selected (see below).
  *Size.* S for (a), (c), (d); M for (b).

* **12.6. Transform pairs and index integrals.** [Family: 12.6, 12.7] (a) For `Re a > 0`,
  `∫₁^∞ e^{-ax} P_{-1/2+iτ}(x) dx = (2/(πa))^{1/2} K_{iτ}(a)`. (b) For `-1 < t < 1`,
  `∫₁^∞ (x + t)^{-1} P_{-1/2+iτ}(x) dx = π sech(πτ) 𝖯_{-1/2+iτ}(t)`. (c) For `-π < β < π`,
  `x > 1`, `(x + cos β)^{-1/2} = √2 ∫₀^∞ cosh(βτ) sech(πτ) P_{-1/2+iτ}(x) dτ` (absolutely
  convergent; the forward integral of `(x + cos β)^{-1/2}` diverges). (d) For `t > 0`,
  `∫₁^{cosh t} (cosh t - x)^{-1/2} P_{-1/2+iτ}(x) dx = √2 τ^{-1} sin(tτ)` (value `√2 t` at
  `τ = 0`). (e) (12.7) For `x > 1`, `-1 < t < 1`,
  `π ∫₀^∞ τ sinh(πτ) cosh^{-2}(πτ) P_{-1/2+iτ}(x) 𝖯_{-1/2+iτ}(t) dτ = (x + t)^{-1}`, and for
  `-1 < s, t < 1`, `s ≠ t`, `∫₀^∞ τ sinh(πτ) cosh^{-3}(πτ) 𝖯(s) 𝖯(t) dτ =
  (π²(t - s))^{-1} log((1+t)/(1+s))`, with value `(π²(1+s))^{-1}` at `s = t`.
  *Lean shape.*
  ```lean
  theorem SFIT.integral_exp_mul_conicalP {a : ℂ} (ha : 0 < a.re) (τ : ℝ) :
      ∫ x in Ioi 1, exp (-a * x) * conicalP τ x =
        (2 / (π * a)) ^ (1 / 2 : ℂ) * DLMF.Bessel.besselK (τ * I) a := by sorry

  theorem SFIT.integral_inv_add_mul_conicalP {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (τ : ℝ) :
      ∫ x in Ioi 1, conicalP τ x / (x + t) = π / Real.cosh (π * τ) * conicalP τ t := by sorry

  theorem SFIT.inv_sqrt_add_cos_eq_integral {β x : ℝ} (hβ : |β| < π) (hx : 1 < x) :
      ((Real.sqrt (x + Real.cos β))⁻¹ : ℂ) = Real.sqrt 2 * ∫ τ in Ioi 0,
        Real.cosh (β * τ) / Real.cosh (π * τ) * conicalP τ x := by sorry

  theorem SFIT.integral_mul_sinh_div_cosh_sq_mul_conicalP {x t : ℝ} (hx : 1 < x)
      (ht : t ∈ Ioo (-1 : ℝ) 1) :
      π * ∫ τ in Ioi 0, τ * Real.sinh (π * τ) / Real.cosh (π * τ) ^ 2 *
        conicalP τ x * conicalP τ t = 1 / (x + t) := by sorry
  ```
  plus (d), the second display of (e), and integrability claims; for real `a` an SFIT real
  `besselKIndex τ a` replaces `besselK`.
  *Present.* lean-DLMF `conical_stieltjes_integral` (the analogue of (b) with `x > 1` on both
  sides, DLMF 14.20.13), `conical_product_transform` (the analogue of (e) with both arguments
  `> 1`, DLMF 14.20.14), `associatedP_cosh_integral` (for (c)), `associatedP_fractional_integral`
  and `associatedP_half_order_16` (for (d)).
  *Route.* (a): Fubini with 12.1(a) (`(Af)(y) = (π/a)^{1/2}e^{-ay}` for `f = e^{-ax}`) and
  `besselK_eq_integral_cosh`. (d): `associatedP_fractional_integral` at `μ = ½` and
  `associatedP_half_order_16` give it at once (`ν = -½ + iτ`). (c): DLMF 14.12.4 at `μ = 0` is
  the Fourier cosine transform `∫₀^∞ cos(τt)(x + cosh t)^{-1/2} dt = π sech(πτ) P(x)/√2`;
  invert in `τ` and continue `cosh t ↦ cos β` analytically. (b): the boundary values of
  `conical_stieltjes_integral` across the cut `(-1,1)` (lean-DLMF has `Legendre/Continuation`
  boundary-value machinery, partly admitted), or directly by Mehler's form and an elementary
  integral. (e): the inversion 12.2 applied to (b), and Parseval 12.3 applied to two instances of
  (b); both need the convergence hypotheses of 12.2/12.3 checked for `(x + t)^{-1}`.
  *Size.* S for (a), (d); M for (b), (c), (e) (given 12.2, 12.3).

* **12.8. Mehler–Fock transform of order `m`.** For `m ∈ ℕ` and `x > 1`,
  `P^m_{-1/2+iτ}(x) = (-1)^m w_m(τ) P^{-m}_{-1/2+iτ}(x)` with
  `w_m(τ) = ∏_{k=1}^m (τ² + (k - ½)²)`, and
  `π^{-1}τ sinh(πτ) Γ(½ + m + iτ) Γ(½ + m - iτ) = τ tanh(πτ) w_m(τ)`. With
  `𝓟_m f(τ) = ∫₁^∞ f(x) P^{-m}_{-1/2+iτ}(x) dx`: for `f ∈ C_c^∞(1,∞)` (a class proposed here,
  since the synopsis leaves it open),
  `f(x) = ∫₀^∞ τ tanh(πτ) w_m(τ) P^{-m}_{-1/2+iτ}(x) 𝓟_m f(τ) dτ` and
  `∫₁^∞ f g dx = ∫₀^∞ τ tanh(πτ) w_m(τ) 𝓟_m f 𝓟_m g dτ`.
  *Lean shape.*
  ```lean
  theorem SFIT.associatedP_natCast_conical (m : ℕ) (τ : ℝ) {x : ℝ} (hx : 1 < x) :
      DLMF.Legendre.associatedP (-1 / 2 + τ * I) m x =
        (-1) ^ m * (∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)) *
          conicalPOrder m τ x := by sorry

  theorem SFIT.mul_sinh_mul_Gamma_mul_Gamma (m : ℕ) (τ : ℝ) :
      τ / π * Real.sinh (π * τ) * Gamma (1 / 2 + m + τ * I) * Gamma (1 / 2 + m - τ * I) =
        τ * Real.tanh (π * τ) * ∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2) := by
    sorry

  theorem SFIT.mehlerFockOrder_inversion (m : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 1) {x : ℝ} (hx : 1 < x) :
      ∫ τ in Ioi 0, (τ * Real.tanh (π * τ) : ℂ) *
        (∏ k ∈ Finset.range m, ((τ : ℂ) ^ 2 + ((k : ℂ) + 1 / 2) ^ 2)) *
          conicalPOrder m τ x * mehlerFockOrder m f τ = f x := by sorry
  ```
  *Present.* Mathlib `Complex.Gamma_mul_Gamma_one_sub`, `Complex.Gamma_add_one`; TauCeti
  `Complex.norm_Gamma_sq_of_re_eq_one_half`; lean-DLMF associated-Legendre connection formulas
  (`DLMF/Legendre/Associated/*`, proved) for the `P^{±m}` relation.
  *Route.* The two identities are S (Gamma recurrence and reflection; DLMF 14.9.3 at integer
  order). Inversion for `C_c^∞` reduces to the `m = 0` case: `P^{-m}_ν(x) = (x² - 1)^{-m/2}
  I^m[P_ν]` (14.12.5, iterated) and the adjoint `m`-fold differentiation move `𝓟_m` to `𝓟_0`
  of a `C_c^∞` function, after which 12.2 applies.
  *Size.* S for the identities; M for inversion given 12.2.

* **12.9. Olevskii transform.** Let `a > 0`. The transform
  `g(τ) = lim_{M,N→∞} ∫_{1/M}^N ₂F₁(a+iτ, a-iτ; 2a; -y) f(y) dy` (limit in mean) is a linear
  isometry (after the normalization below) of `L²((0,∞), y^{1-2a} dy)` onto
  `L²((0,∞), τ sinh(2πτ)|Γ(a+iτ)|⁴ dτ)`, with inverse
  `f(x) = x^{2a-1}(π² Γ(2a)²)^{-1} ∫₀^∞ ₂F₁(a+iτ, a-iτ; 2a; -x) τ sinh(2πτ) |Γ(a+iτ)|⁴ g(τ) dτ`
  and Parseval identity
  `∫₀^∞ y^{1-2a}|f|² dy = (π² Γ(2a)²)^{-1} ∫₀^∞ τ sinh(2πτ) |Γ(a+iτ)² g(τ)|² dτ`. With
  `y = sinh² t` the kernel is the Jacobi function `φ^{(2a-1,0)}_{2τ}(t)`; at `a = ½` it is
  `P_{-1/2+iτ}(1 + 2y)` and the theorem is 12.3 under `x = 1 + 2y`.
  *Lean shape.*
  ```lean
  /-- `(π² Γ(2a)²)⁻¹ τ sinh(2πτ) |Γ(a+iτ)|⁴ dτ` on `(0,∞)`. -/
  noncomputable def SFIT.olevskiiWeight (a : ℝ) : Measure ℝ := …

  theorem SFIT.isometry_olevskiiL2 {a : ℝ} (ha : 0 < a) : Isometry (olevskiiL2 a) := by sorry
  theorem SFIT.surjective_olevskiiL2 {a : ℝ} (ha : 0 < a) :
      Function.Surjective (olevskiiL2 a) := by sorry
  theorem SFIT.olevskiiKernel_half (τ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
      olevskiiKernel (1 / 2) τ y = conicalP τ (1 + 2 * y) := by sorry
  ```
  with `olevskiiL2 a : Lp ℂ 2 (powerMeasure (1 - 2 * a)) →L[ℂ] Lp ℂ 2 (olevskiiWeight a)`
  extended from the truncated integrals, and the explicit inverse.
  *Present.* TauCeti `Complex.eulerIntegral` defines the kernel; nothing else.
  *Route.* Koornwinder's Jacobi-function transform theory: the Jacobi operator on `(0,∞)` with
  Harish-Chandra function `c(λ) = 2^{α+1-iλ}Γ(α+1)Γ(iλ)/Γ((α+1+iλ)/2)²` (`β = 0`), and
  the Plancherel measure `|c(λ)|^{-2}dλ`; the `a = ½` case reduces to 12.3 by substitution (S
  once 12.3 is proved). General `a` is a Weyl–Titchmarsh–Kodaira argument or a Paley–Wiener
  route; both are substantial.
  *Size.* S for `a = ½`; L in general.

**Not selected.** 12.10's explicit inversion formula in weighted spaces `L_{ν,p}` (the
kernel factorization of 12.10 is selected in family 12.5; the inversion is a research-level
construction of Yakubovich that composes 11.4 and 10.2, beyond the graduate core);
12.11 (beyond scope: stated formally, with the function spaces and parameter restrictions of
Yakubovich–Luchko left unspecified, and it needs Whittaker index-transform theory with no
library or sibling support beyond lean-DLMF's definition of `whittakerW`).

## 13. Abel integral equations and fractional integrals

Neither library defines a fractional integral, a fractional derivative, the Weyl or
Erdélyi–Kober operators or the Abel transform. The libraries do supply all the ingredients:
complex Beta and Gamma integrals, the half-line convolution, absolute continuity with its
fundamental theorem of calculus (real-valued functions only), Lebesgue differentiation, the
Mellin transform with TauCeti's multiplicative convolution theorem, and polar coordinates.
The one proved statement is the Weyl power example of 13.4, multiplied by $\Gamma(\alpha)$
(TauCeti's `Complex.integral_cpow_mul_add_cpow`). Two sibling projects contain substantial
proved material. lean-DLMF has the complex-order Riemann–Liouville integral from a lower
limit $a$, its right-sided companion, the power rule, the almost-everywhere semigroup law for
$L^1$ data, the duality between left and right integrals, and the Riemann–Liouville derivative
with its power rule. lean-CKMA has the $L^1(0,T)$ bound, the semigroup law, and Abel's range
characterization and inversion for real orders in $(0,1)$. The section first needs one set of
operator definitions on $E$-valued functions: $I^\alpha_{a+}$, $I^\alpha_{b-}$, the Weyl
integral, $D^\alpha_{a+}$, the Erdélyi–Kober operators and the Abel transform. Each needs bridge
lemmas to the sibling definitions so that the sibling proofs can be ported rather than redone.

Sources: [mathematical synopsis](SYNOPSIS.md#13-abel-integral-equations-and-fractional-integrals);
[coverage inventory](STRUCTURE.md#13-abel-integral-equations-and-fractional-integrals).

**Definitions needed.**

- `SFIT.riemannLiouvilleIntegral (α : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) : E`
  $:=\Gamma(\alpha)^{-1}\int_a^x(x-y)^{\alpha-1}f(y)\,dy$, with `E` a complete normed
  `ℂ`-space and the principal power of the real `x - y`. It is an interval integral, so for
  `x < a` the value is a reversed-orientation junk value; every theorem restricts to
  `x ∈ Ioo a b` or `x > a`. The Bochner integral is `0` off integrability, and at
  $\alpha\in\{0,-1,\dots\}$ Mathlib's `Complex.Gamma` vanishes, so $\Gamma(\alpha)^{-1}=0$; all
  statements assume `0 < α.re`. Bridge lemma: equal to
  `DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralFrom a α f x` for `E = ℂ` (that definition
  multiplies where we use `•`), and to `CKMA.fractionalIntegral α u t` for `a = 0`, real `α`
  and real `u`, after coercion.
- `SFIT.riemannLiouvilleIntegralRight (α : ℂ) (b : ℝ) (f : ℝ → E) (x : ℝ) : E`
  $:=\Gamma(\alpha)^{-1}\int_x^b(y-x)^{\alpha-1}f(y)\,dy$, with the same conventions. It
  bridges to `DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralUpper`.
- `SFIT.weylIntegral (α : ℂ) (f : ℝ → E) (x : ℝ) : E`
  $:=\Gamma(\alpha)^{-1}\int_0^\infty t^{\alpha-1}f(x+t)\,dt$, taken as a set integral over
  `Ioi 0`. Non-integrability gives `0`, so the finiteness and divergence statements of 13.4
  are phrased with `IntegrableOn` and with `∫⁻`.
- `SFIT.riemannLiouvilleDeriv (α : ℂ) (a : ℝ) (f : ℝ → E) : ℝ → E`
  `:= iteratedDeriv (⌊α.re⌋₊ + 1) (riemannLiouvilleIntegral (↑(⌊α.re⌋₊ + 1) - α) a f)`.
  This is the choice $n=m+1$ of 13.2 and coincides with DLMF's `fractionalDerivative` at
  `a = 0`. `iteratedDeriv` is the junk `0` where the function is not differentiable, which is
  harmless because the conclusions are almost-everywhere statements on `Ioo a b`.
- `SFIT.erdelyiKoberIntegral (α η : ℂ) (f : ℝ → E) (t : ℝ) : E` ($I^\alpha_\eta$),
  `SFIT.erdelyiKoberIntegralRight (α η : ℂ) (f : ℝ → E) (t : ℝ) : E` ($K^\alpha_\eta$), and
  `SFIT.riemannLiouvilleIntegralSq`, `SFIT.weylIntegralSq` for $I^\alpha_{\pm,2}$. These are
  set integrals with the formulas of 13.9, for `t > 0`. The continuation to all
  $\alpha\in\mathbb C$ is a separate definition for compactly supported smooth `f` (see 13.9).
- `SFIT.abelTransform (f : ℝ → E) (x : ℝ) : E`
  $:=2\int_x^\infty f(r)\,r\,(r^2-x^2)^{-1/2}dr$ over `Ioi x`, with `E` a real normed space.
  For `x ≤ 0` it is a meaningless but harmless value; all statements take `x > 0`.

Mathlib's `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` is stated for `f : ℝ → ℝ`.
Statements that differentiate an absolutely continuous function (13.6, 13.10) are therefore
given for `ℂ`-valued data, through real and imaginary parts. An `E`-valued version would need
the Radon–Nikodym property of `E`.

* **13.1. Riemann–Liouville fractional integrals.** Let $-\infty<a<b<\infty$,
  $\mathrm{Re}\,\alpha>0$ and $f\in L^1(a,b)$ with values in a complex Banach space. Then
  (i) $I^\alpha_{a+}f(x)$ converges absolutely for almost every $x\in(a,b)$. (ii) For
  $1\le p\le\infty$ and $f\in L^p(a,b)$,
  $\|I^\alpha_{a+}f\|_{L^p(a,b)}\le\frac{(b-a)^{\mathrm{Re}\,\alpha}}
  {\mathrm{Re}\,\alpha\,|\Gamma(\alpha)|}\|f\|_{L^p(a,b)}$, and likewise for $I^\alpha_{b-}$.
  (iii) With $Af(x)=f(a+b-x)$, $I^\alpha_{a+}f=A\,I^\alpha_{b-}Af$ on $(a,b)$. (iv)
  $I^1_{a+}f(x)=\int_a^xf$, and for each integer $n\ge1$,
  $I^{n+1}_{a+}f(x)=\int_a^xI^n_{a+}f(y)\,dy$ for every $x\in(a,b)$. (v) For
  $\mathrm{Re}\,\beta>0$ and $x>a$,
  $I^\alpha_{a+}[(y-a)^{\beta-1}](x)$
  $=\frac{\Gamma(\beta)}{\Gamma(\alpha+\beta)}(x-a)^{\alpha+\beta-1}$.
  (vi) If $f$ is integrable on $(0,X)$ for every $X>0$, then $I^\alpha_{0+}f(x)$ converges
  absolutely for almost every $x>0$. Local integrability on the open half-line does not suffice
  (see the corrections file).
  *Lean shape.*
  ```lean
  theorem eLpNorm_riemannLiouvilleIntegral_le {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
      {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo a b))) :
      eLpNorm (riemannLiouvilleIntegral α a f) p (volume.restrict (Ioo a b)) ≤
        ENNReal.ofReal ((b - a) ^ α.re / (α.re * ‖Complex.Gamma α‖)) *
          eLpNorm f p (volume.restrict (Ioo a b)) := by sorry

  theorem riemannLiouvilleIntegral_eq_reflect (α : ℂ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
      riemannLiouvilleIntegral α a f x =
        riemannLiouvilleIntegralRight α b (fun y ↦ f (a + b - y)) (a + b - x) := by sorry

  theorem riemannLiouvilleIntegral_natCast_add_one {a : ℝ} {f : ℝ → E} {n : ℕ} (hn : 1 ≤ n)
      {x : ℝ} (hax : a ≤ x) (hf : IntervalIntegrable f volume a x) :
      riemannLiouvilleIntegral ((n : ℂ) + 1) a f x =
        ∫ y in a..x, riemannLiouvilleIntegral n a f y := by sorry

  theorem riemannLiouvilleIntegral_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
      {a x : ℝ} (hx : a < x) :
      riemannLiouvilleIntegral α a (fun y ↦ ((y - a : ℝ) : ℂ) ^ (β - 1)) x =
        Complex.Gamma β / Complex.Gamma (α + β) * ((x - a : ℝ) : ℂ) ^ (α + β - 1) := by sorry
  ```
  *Present.* Only ingredients are in the libraries: `Complex.betaIntegral_scaled`,
  `Complex.Gamma_mul_Gamma_eq_betaIntegral`, and Young's inequality
  `MeasureTheory.eLpNorm_convolution_le` (TauCeti). lean-DLMF proves the power rule at
  `a = 0` (`DLMF.AlgebraicAnalytic.fractionalIntegral_cpow`, for `-1 < μ.re`). lean-CKMA proves
  the $L^1(0,T)$ bound (`CKMA.integrableOn_fractionalIntegral`), and order 1 is ordinary
  integration (`CKMA.fractionalIntegral_one`). All are proved; the axiom check shows only the
  standard axioms.
  *Route.* (v) is DLMF's proof after the shift $y\mapsto y-a$. For (ii), extend $f$ by $0$ and
  write $I^\alpha_{a+}f=k*f$ on $\mathbb R$ with the kernel
  $k(t)=\Gamma(\alpha)^{-1}t^{\alpha-1}\mathbf 1_{(0,b-a)}(t)$. TauCeti's `eLpNorm_convolution_le`
  with $\|k\|_1=(b-a)^{\mathrm{Re}\,\alpha}/(\mathrm{Re}\,\alpha|\Gamma(\alpha)|)$ then gives the
  bound, and also (i) and (vi). (iii) is the substitution $y\mapsto a+b-y$. (iv) is the
  everywhere case of the semigroup law 13.2, since $\mathrm{Re}(\alpha+\beta)\ge1$ makes the
  triangle integrand integrable at every $x$.
  *Size.* M: the $L^p$ bound by convolution is the only real argument; the rest is porting.

* **13.2. Semigroup property and fractional derivatives.** Let $f\in L^1(a,b)$ and
  $\mathrm{Re}\,\alpha,\mathrm{Re}\,\beta>0$. (i)
  $I^\alpha_{a+}I^\beta_{a+}f=I^{\alpha+\beta}_{a+}f$
  almost everywhere on $(a,b)$, and everywhere on $(a,b)$ if $\mathrm{Re}(\alpha+\beta)\ge1$.
  The same holds for $I_{b-}$. (ii) With $m=\lfloor\mathrm{Re}\,\alpha\rfloor$ and
  $D^\alpha_{a+}\varphi=(d/dx)^{m+1}I^{m+1-\alpha}_{a+}\varphi$, $D^\alpha_{a+}I^\alpha_{a+}f=f$
  almost everywhere on $(a,b)$. (iii) For $\mathrm{Re}\,\beta>-1$ and $x>a$,
  $D^\alpha_{a+}[(y-a)^\beta](x)$
  $=\frac{\Gamma(\beta+1)}{\Gamma(\beta+1-\alpha)}(x-a)^{\beta-\alpha}$.
  The right-hand side is $0$ when $\alpha=\beta+k+1$, $k\in\mathbb N$; Lean's
  $1/\Gamma(-k)=0$ reproduces this case, and the docstring should say so.
  *Lean shape.*
  ```lean
  theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae {α β : ℂ} (hα : 0 < α.re)
      (hβ : 0 < β.re) {a b : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
      riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f)
        =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegral (α + β) a f := by sorry

  theorem riemannLiouvilleDeriv_riemannLiouvilleIntegral {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
      {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
      riemannLiouvilleDeriv α a (riemannLiouvilleIntegral α a f)
        =ᵐ[volume.restrict (Ioo a b)] f := by sorry

  theorem riemannLiouvilleDeriv_sub_cpow {α β : ℂ} (hβ : -1 < β.re) {a x : ℝ}
      (hx : a < x) :
      riemannLiouvilleDeriv α a (fun y ↦ ((y - a : ℝ) : ℂ) ^ β) x =
        Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - α) * ((x - a : ℝ) : ℂ) ^ (β - α) := by
    sorry
  ```
  *Present.* The libraries have Lebesgue differentiation
  (`IntervalIntegrable.ae_hasDerivAt_integral`)
  and the Beta integrals. lean-DLMF proves (i) for `E = ℂ` and complex orders
  (`DLMF.AlgebraicAnalytic.ae_riemannLiouvilleIntegralFrom_riemannLiouvilleIntegralFrom`, on
  `Icc a b`), the everywhere version for continuous data (`fractionalIntegral_fractionalIntegral`),
  and the power rule (iii) at `a = 0`. That last lemma, `fractionalDerivative_cpow`, is
  **private** in `DLMF/AlgebraicAnalytic/Summability/Fractional.lean`. lean-CKMA proves the
  real case of (i) (`CKMA.fractionalIntegral_add`). All are proved.
  *Route.* Port DLMF's Fubini proof of (i), replacing `*` by `•`. For (ii), (i) gives
  $I^{m+1-\alpha}I^\alpha f=I^{m+1}f$ at every point. By 13.1(iv), $I^{m+1}f$ is $m$ times
  continuously differentiable with $(d/dx)^mI^{m+1}f=I^1f$, and
  `IntervalIntegrable.ae_hasDerivAt_integral` finishes. Care is needed because `iteratedDeriv`
  is a global derivative; prove equality with `iteratedDerivWithin` on `Ioo a b` first. For
  (iii), port DLMF's private lemma and shift.
  *Size.* M: porting plus the derivative bookkeeping on an open interval.

* **13.3. Laplace transform of a fractional integral.** Let $f:[0,\infty)\to E$ and
  $\sigma\ge0$ with $\int_0^\infty\|f(t)\|e^{-\sigma t}dt<\infty$ (this forces local
  integrability on $[0,\infty)$), and let $\mathrm{Re}\,\alpha>0$, $\mathrm{Re}\,s>\sigma$. Then
  $t\mapsto e^{-st}I^\alpha_{0+}f(t)$ is integrable on $(0,\infty)$ and
  $\int_0^\infty e^{-st}I^\alpha_{0+}f(t)\,dt=s^{-\alpha}\int_0^\infty e^{-st}f(t)\,dt$ with the
  principal branch. The example
  $I^\alpha_{0+}[t^\beta]=\Gamma(\beta+1)t^{\alpha+\beta}/\Gamma(\alpha+\beta+1)$
  is 13.1(v).
  *Lean shape.*
  ```lean
  theorem integrableOn_exp_mul_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re)
      (hs0 : 0 < s.re) {σ : ℝ} (hs : σ < s.re) {f : ℝ → E}
      (hf : IntegrableOn (fun t ↦ Real.exp (-(σ * t)) • f t) (Ioi 0)) :
      IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) • riemannLiouvilleIntegral α 0 f t) (Ioi 0)

  theorem integral_exp_mul_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re) (hs0 : 0 < s.re)
      {σ : ℝ} (hs : σ < s.re) {f : ℝ → E}
      (hf : IntegrableOn (fun t ↦ Real.exp (-(σ * t)) • f t) (Ioi 0)) :
      ∫ t in Ioi 0, cexp (-(s * t)) • riemannLiouvilleIntegral α 0 f t =
        s ^ (-α) • ∫ t in Ioi 0, cexp (-(s * t)) • f t
  ```
  When section 4 introduces `SFIT.laplaceTransform`, restate the conclusion through it.
  *Present.* `MeasureTheory.posConvolution` and `MeasureTheory.integral_posConvolution`
  (Mathlib), and the complex-rate Gamma integral
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` (TauCeti). Nothing in the siblings.
  *Route.* On `Ioi 0`, $I^\alpha_{0+}f$ is `posConvolution` of $f$ with
  $t^{\alpha-1}/\Gamma(\alpha)$. Apply `integral_posConvolution` to $e^{-st}f$ and
  $e^{-st}t^{\alpha-1}$, using $e^{-sx}=e^{-st}e^{-s(x-t)}$, and evaluate the kernel factor by the
  complex-rate Gamma integral. Integrability comes from the same Fubini argument with norms.
  *Size.* S: assembly of two upstream lemmas.

* **13.4. Weyl fractional integral.** Let $f:(0,\infty)\to E$. (i) Let $\alpha>0$ and $a>0$. If
  $\int_a^\infty\|f(y)\|y^{\alpha-1}dy<\infty$, then $\int_0^\infty t^{\alpha-1}\|f(x+t)\|dt<\infty$
  for almost every $x>a$. If $f\ge0$ is locally integrable on $[a,\infty)$ and
  $\int_a^\infty f(y)y^{\alpha-1}dy=\infty$, then $\int_0^\infty t^{\alpha-1}f(x+t)\,dt=\infty$ for
  every $x\ge a$. (ii) For $\mathrm{Re}\,\alpha,\mathrm{Re}\,\beta>0$ and $x>0$, if
  $\int_0^\infty t^{\mathrm{Re}(\alpha+\beta)-1}\|f(x+t)\|dt<\infty$, then
  $I^\alpha_-I^\beta_-f(x)=I^{\alpha+\beta}_-f(x)$. (iii) With $f_1(y)=y^{-\alpha-1}f(1/y)$,
  $I^\alpha_-f(x)=x^{\alpha-1}I^\alpha_{0+}f_1(1/x)$ for $x>0$, both sides as Bochner integrals
  (both converge or both are the junk value). (iv) If the triangle integrand
  $\|f(x)\|\,|x-y|^{\mathrm{Re}\,\alpha-1}\|\varphi(y)\|$ is integrable on $\{0<y<x\}$, then
  $\int_0^\infty f\,I^\alpha_{0+}\varphi=\int_0^\infty\varphi\,I^\alpha_-f$. (v) For
  $\mathrm{Re}\,a>0$, $I^\alpha_-[e^{-ay}](x)=a^{-\alpha}e^{-ax}$. For
  $0<\mathrm{Re}\,\alpha<\mathrm{Re}\,\mu$ and $x>0$,
  $I^\alpha_-[y^{-\mu}](x)=\Gamma(\mu-\alpha)x^{\alpha-\mu}/\Gamma(\mu)$.
  *Lean shape.*
  ```lean
  theorem ae_integrableOn_weylIntegral {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {f : ℝ → E}
      (hf : IntegrableOn (fun y ↦ y ^ (α - 1) • f y) (Ioi a)) :
      ∀ᵐ x ∂volume.restrict (Ioi a),
        IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) • f (x + t)) (Ioi 0) := by sorry

  theorem lintegral_weyl_eq_top {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {f : ℝ → ℝ≥0∞}
      (hf : AEMeasurable f) (hloc : ∀ X, ∫⁻ y in Ioc a X, f y < ⊤)
      (hdiv : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1)) * f y = ⊤) {x : ℝ} (hx : a ≤ x) :
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) = ⊤ := by sorry

  theorem weylIntegral_eq_riemannLiouvilleIntegral_inv (α : ℂ) (f : ℝ → E) {x : ℝ}
      (hx : 0 < x) :
      weylIntegral α f x = (x : ℂ) ^ (α - 1) •
        riemannLiouvilleIntegral α 0 (fun y ↦ (y : ℂ) ^ (-α - 1) • f y⁻¹) x⁻¹ := by sorry

  theorem weylIntegral_exp {α a : ℂ} (hα : 0 < α.re) (ha : 0 < a.re) (x : ℝ) :
      weylIntegral α (fun y ↦ cexp (-(a * y))) x = a ^ (-α) * cexp (-(a * x)) := by sorry
  ```
  The semigroup law, the duality and the power example take the same form, with `IntegrableOn`
  hypotheses for the absolute triangle integrands.
  *Present.* The power example, multiplied by $\Gamma(\alpha)$, is TauCeti's
  `Complex.integral_cpow_mul_add_cpow`. The exponential example for real $a$ is Mathlib's
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi` and for complex $a$ TauCeti's complex-rate
  integral. lean-DLMF's `integral_riemannLiouvilleIntegralFrom_mul_eq` is the finite-interval
  duality between $I_{a+}$ and $I_{b-}$ (proved), which is the model for (iv).
  *Route.* (i): split $\int_x^\infty$ at $2x$. Away from the diagonal,
  $(y-x)^{\alpha-1}\le C_\alpha y^{\alpha-1}$. Near it, Tonelli in $(x,y)$ over $a<x<y<X$ gives
  finiteness for almost every $x$. Divergence uses $(y-x)^{\alpha-1}\ge c\,y^{\alpha-1}$ for
  $y\ge2x$. (iii) is the substitution $y\mapsto1/y$ (`integral_comp_inv_Ioi`-type lemmas).
  (ii) and (iv) are Fubini on a triangle with the Beta integral, ported from DLMF's
  `riemannLiouvilleIntegralFrom_comp_of_integrable`.
  *Size.* M: several Fubini arguments on unbounded triangles.

* **13.5. Mellin transforms of fractional integrals.** Let $s\in\mathbb C$,
  $\mathrm{Re}\,\alpha>0$ and $f:(0,\infty)\to\mathbb C$ with
  $\int_0^\infty|f(t)|t^{\mathrm{Re}(s+\alpha)-1}dt<\infty$. If
  $\mathrm{Re}\,s+\mathrm{Re}\,\alpha<1$, then $I^\alpha_{0+}f$ has Mellin transform
  $\frac{\Gamma(1-\alpha-s)}{\Gamma(1-s)}\mathcal Mf(s+\alpha)$ at $s$, absolutely convergent. If
  $\mathrm{Re}\,s>0$, then $I^\alpha_-f$ has Mellin transform
  $\frac{\Gamma(s)}{\Gamma(s+\alpha)}\mathcal Mf(s+\alpha)$ at $s$, absolutely convergent.
  *Lean shape.*
  ```lean
  theorem hasMellin_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re)
      (hs : s.re + α.re < 1) {f : ℝ → ℂ} (hf : MellinConvergent f (s + α)) :
      HasMellin (riemannLiouvilleIntegral α 0 f) s
        (Complex.Gamma (1 - α - s) / Complex.Gamma (1 - s) * mellin f (s + α)) := by sorry

  theorem hasMellin_weylIntegral {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {f : ℝ → ℂ}
      (hf : MellinConvergent f (s + α)) :
      HasMellin (weylIntegral α f) s
        (Complex.Gamma s / Complex.Gamma (s + α) * mellin f (s + α)) := by sorry
  ```
  *Present.* `mellin`, `MellinConvergent` and `HasMellin` (Mathlib). TauCeti has
  `TauCeti.hasMellin_integral_mul_div`, which proves
  $\mathcal M[\int_0^\infty f(y)g(x/y)dy/y]=\mathcal Mf\,\mathcal Mg$ under absolute convergence of
  both, together with Beta integrals. Nothing in the siblings.
  *Route.* $I^\alpha_{0+}f(x)=\int_0^\infty F(y)\,k_+(x/y)\,dy/y$ with $F(y)=y^\alpha f(y)$ and
  $k_+(u)=(u-1)_+^{\alpha-1}/\Gamma(\alpha)$. Similarly $I^\alpha_-f$ uses
  $k_-(u)=(1-u)_+^{\alpha-1}/\Gamma(\alpha)$. Compute $\mathcal Mk_\pm$ by `Complex.betaIntegral`
  and `Complex.Gamma_mul_Gamma_eq_betaIntegral`, then apply `hasMellin_integral_mul_div`.
  Finally $\mathcal MF(s)=\mathcal Mf(s+\alpha)$.
  *Size.* S: two Beta–Mellin pairs and one convolution theorem.

* **13.6. Abel integral equation: uniqueness and inversion.** [Family: 13.6, 13.7] Let
  $a<b$ and $0<\mathrm{Re}\,\alpha<1$ (the synopsis has real $\alpha$; the proofs hold verbatim
  for complex $\alpha$). Let $\varphi,f:(a,b)\to\mathbb C$ be integrable.
  (i) Uniqueness: if $I^\alpha_{a+}f=\varphi$ a.e., then $f=D^\alpha_{a+}\varphi$ a.e.
  (ii) Composition: if $g$ is absolutely continuous on $[a,b]$ and
  $g=I^{1-\alpha}_{a+}\varphi$ a.e. on $(a,b)$, then
  $I^\alpha_{a+}D^\alpha_{a+}\varphi(x)=\varphi(x)-g(a)(x-a)^{\alpha-1}/\Gamma(\alpha)$ for almost
  every $x$, where $D^\alpha_{a+}\varphi=g'$ a.e.
  (iii) Solvability: the equation $I^\alpha_{a+}f=\varphi$ has an integrable solution if and only
  if $I^{1-\alpha}_{a+}\varphi$ agrees a.e. with an absolutely continuous $g$ with $g(a)=0$.
  (iv) Explicit solution: if $\varphi$ is absolutely continuous on $[a,b]$, then
  $f(x)=\Gamma(1-\alpha)^{-1}\bigl[\varphi(a)(x-a)^{-\alpha}$
  $+\int_a^x\varphi'(y)(x-y)^{-\alpha}dy\bigr]$
  is integrable and solves the equation a.e.
  (v) Marchaud form: if $\varphi\in C^1[a,b]$, then for $x\in(a,b)$,
  $D^\alpha_{a+}\varphi(x)=\frac{\varphi(x)}{\Gamma(1-\alpha)(x-a)^\alpha}$
  $+\frac{\alpha}{\Gamma(1-\alpha)}
  \int_a^x\frac{\varphi(x)-\varphi(y)}{(x-y)^{1+\alpha}}dy$, with an absolutely convergent integral.
  *Lean shape.*
  ```lean
  theorem exists_riemannLiouvilleIntegral_eq_iff {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
      {a b : ℝ} {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo a b)) :
      (∃ f, IntegrableOn f (Ioo a b) ∧
          riemannLiouvilleIntegral α a f =ᵐ[volume.restrict (Ioo a b)] φ) ↔
        ∃ g : ℝ → ℂ, AbsolutelyContinuousOnInterval g a b ∧ g a = 0 ∧
          g =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegral (1 - α) a φ := by sorry

  -- abelSolution α a φ x = (Γ(1 - α))⁻¹ *
  --   ((x - a) ^ (-α) * φ a + ∫ y in a..x, (x - y) ^ (-α) * deriv φ y)
  theorem integrableOn_abelSolution {α : ℂ} (hα1 : α.re < 1) {a b : ℝ}
      {φ : ℝ → ℂ} (hφ : AbsolutelyContinuousOnInterval φ a b) :
      IntegrableOn (abelSolution α a φ) (Ioo a b)

  theorem riemannLiouvilleIntegral_abelSolution {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
      {a b : ℝ} {φ : ℝ → ℂ} (hφ : AbsolutelyContinuousOnInterval φ a b) :
      riemannLiouvilleIntegral α a (abelSolution α a φ) =ᵐ[volume.restrict (Ioo a b)] φ
  ```
  Uniqueness, the composition formula and the Marchaud form are stated in the same vocabulary.
  *Present.* Mathlib has `AbsolutelyContinuousOnInterval`,
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` (real-valued) and
  `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`. lean-CKMA proves (iii)
  and the inversion half of (ii)–(iii) for `a = 0`, real $\alpha\in(0,1)$ and real-valued data:
  `CKMA.mem_range_fractionalIntegral_iff` and `CKMA.fractionalIntegral_deriv_inverse` (proved).
  lean-DLMF proves the half-order case of differentiating $I^{1/2}I^{1/2}f$
  (`ae_hasDerivAt_fractionalIntegral_half_twice`).
  *Route.* Port CKMA's proof to complex $\alpha$, a general lower limit and complex values
  (split into real and imaginary parts for the AC calculus). Its engine is the semigroup law
  13.2 together with injectivity of $I^{1-\alpha}$ on $L^1$. (ii) follows from the identity
  $I^1(g')=g-g(a)$ and the semigroup law, after writing
  $(x-a)^{\alpha-1}/\Gamma(\alpha)=D^{1-\alpha}[1]$. (iv) follows from
  $I^{1-\alpha}\varphi=\varphi(a)\frac{(x-a)^{1-\alpha}}{\Gamma(2-\alpha)}+I^{2-\alpha}\varphi'$
  (integration by parts against an AC function) and (ii). (v) is an integration by parts in (iv)
  for $C^1$ data, with the boundary term at $y=x$ vanishing because
  $|\varphi(x)-\varphi(y)|\le C|x-y|$.
  *Size.* M: one integration by parts with a singular kernel, plus porting.

* **13.9. Erdélyi–Kober operators.** Let $\eta\in\mathbb C$ (the synopsis has
  $\eta\ge-\frac12$) and let $f\in C_c^\infty(0,\infty)$. (i) For $\mathrm{Re}\,\alpha>0$ and
  $t>0$, $\alpha\mapsto I^\alpha_\eta f(t)$ extends to an entire function
  $\mathcal I^\alpha_\eta f(t)$
  with $\mathcal I^0_\eta f=f$. (ii) $I^\beta_{\eta+\alpha}I^\alpha_\eta f=I^{\alpha+\beta}_\eta f$
  for $\mathrm{Re}\,\alpha,\mathrm{Re}\,\beta>0$, and in continued form for all
  $\alpha,\beta\in\mathbb C$, so $\mathcal I^{-\alpha}_{\eta+\alpha}\mathcal I^\alpha_\eta f=f$.
  The power formula
  $I^\alpha_\eta[r^\lambda](t)$
  $=\frac{\Gamma(\eta+\lambda/2+1)}{\Gamma(\eta+\lambda/2+1+\alpha)}t^\lambda$
  holds for $\mathrm{Re}(\eta+\lambda/2)>-1$. (iii) For $\mathrm{Re}\,\alpha>0$,
  $I^\alpha_{\pm,2}f(t)=(I^\alpha_\pm(f\circ\sqrt\cdot))(t^2)$. If the right-hand side exists in the
  Lebesgue sense, $I^\alpha_{\pm,2}I^\beta_{\pm,2}f=I^{\alpha+\beta}_{\pm,2}f$. The right-sided
  $K^\alpha_\eta$ satisfies the analogous statements.
  *Lean shape.*
  ```lean
  theorem erdelyiKoberIntegral_erdelyiKoberIntegral {α β η : ℂ} (hα : 0 < α.re)
      (hβ : 0 < β.re) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (hs : tsupport f ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) :
      erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
        erdelyiKoberIntegral (α + β) η f t := by sorry

  theorem exists_differentiable_erdelyiKoberIntegral (η : ℂ) {f : ℝ → ℂ}
      (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) {t : ℝ}
      (ht : 0 < t) :
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = f t ∧
        ∀ α, 0 < α.re → F α = erdelyiKoberIntegral α η f t := by sorry
  ```
  It is better to define the continuation `SFIT.erdelyiKoberIntegralCont α η f t` explicitly by
  the recursion $I^\alpha_\eta f=(\eta+\alpha+1)I^{\alpha+1}_\eta f+\frac12I^{\alpha+1}_\eta(tf')$,
  iterated $\lceil-\mathrm{Re}\,\alpha\rceil$ times, and to state the inverse law for it.
  *Present.* TauCeti's real Beta integrals (`TauCeti.integral_rpow_mul_one_sub_rpow`) and
  Mathlib's complex Beta integral give the power formula. Nothing on the operators, in the
  libraries or in the siblings. lean-DLMF's `JacobiFractionalTransforms` contains Bateman-type
  fractional integrals of Jacobi polynomials (its module closure has unrelated admissions).
  *Route.* The substitution $r=t\sqrt u$ turns $I^\alpha_\eta$ into a Beta-type average
  $\Gamma(\alpha)^{-1}\int_0^1(1-u)^{\alpha-1}u^\eta f(t\sqrt u)\,du$. The semigroup law is then
  Fubini with the Beta integral. The recursion comes from integrating by parts in $u$, and the
  entire continuation follows by induction with `Differentiable` integrals (dominated
  differentiation in the parameter). $\mathcal I^0=f$ is the boundary term. (iii) is a change of
  variables plus 13.2 and 13.4(ii).
  *Size.* M: the continuation in $\alpha$ is a genuine argument; the rest is Beta calculus.

* **13.10. Abel transform of a radial function.** Let $f:(0,\infty)\to\mathbb C$ with
  $\int_a^\infty|f(r)|dr<\infty$ for every $a>0$. (i) $\mathcal Af(x)$ converges absolutely for
  almost every $x>0$, and $\mathcal Af=\sqrt\pi\,I^{1/2}_{-,2}f$. (ii) If
  $\int_0^\infty|f(r)|r\,dr<\infty$, then for almost every $r>0$
  $f(r)=-\frac1{\pi r}\frac{d}{dr}\int_r^\infty\mathcal Af(x)\,x(x^2-r^2)^{-1/2}dx$, the
  integral being absolutely convergent and locally absolutely continuous in $r$. (iii) If
  moreover $\mathcal Af$ is locally absolutely continuous on $(0,\infty)$ and tends to $0$ at
  infinity, and $(\mathcal Af)'(x)(x^2-r^2)^{-1/2}$ is integrable on $(r,\infty)$, then
  $f(r)=-\pi^{-1}\int_r^\infty(\mathcal Af)'(x)(x^2-r^2)^{-1/2}dx$ for almost every $r$.
  (iv) $\mathcal A[e^{-\pi r^2}](x)=e^{-\pi x^2}$;
  $\mathcal A[\mathbf 1_{[0,a)}](x)=2\sqrt{a^2-x^2}$ for $0<x<a$ and $0$ for $x\ge a$; and
  $\mathcal A[(a^2+r^2)^{-1}](x)=\pi(a^2+x^2)^{-1/2}$ for $a>0$, all for $x>0$.
  *Lean shape.*
  ```lean
  theorem ae_hasDerivAt_abelTransform_inversion {f : ℝ → ℂ}
      (hf : IntegrableOn (fun r ↦ r • f r) (Ioi 0)) :
      ∀ᵐ r ∂volume.restrict (Ioi 0),
        HasDerivAt (fun r ↦ ∫ x in Ioi r, (x / Real.sqrt (x ^ 2 - r ^ 2)) • abelTransform f x)
          (-(π * r) • f r) r := by sorry

  theorem abelTransform_gaussian {x : ℝ} (hx : 0 < x) :
      abelTransform (fun r ↦ Real.exp (-(π * r ^ 2))) x = Real.exp (-(π * x ^ 2)) := by sorry
  ```
  *Present.* Gaussian integrals (`integral_gaussian`) and the Beta integrals
  `TauCeti.integral_rpow_mul_one_add_sq_rpow`, `Complex.integral_cpow_mul_add_cpow`. SFVK has an
  Abel transform, but on hyperbolic space (`SFVK.RankOne.abelTransform`); it does not apply.
  *Route.* (i) is 13.4(i) at $\alpha=\frac12$ after the substitution $u=r^2$. For (ii), apply
  13.9(iii) and 13.4(ii) to get
  $I^{1/2}_{-,2}\mathcal Af=\sqrt\pi\,I^1_{-,2}f=2\sqrt\pi\int_r^\infty f(s)s\,ds$,
  then use Lebesgue differentiation. (iii) is an integration by parts in (ii). The examples
  follow from $u=r^2-x^2$ and the Gamma, indicator and Beta integrals.
  *Size.* M: assembly of 13.4 and 13.9 with one differentiation step.

* **13.11. Abel transform as a Radon transform.** Let $E$ be a real inner product space of
  dimension $n\ge2$, and $f(x)=f_0(|x|)$ with $\int_{|x|>a}|f(x)||x|^{-1}dx<\infty$ for every
  $a>0$. For every unit $\theta$ and almost every $p\neq0$,
  $Rf(\theta,p)=F_0(|p|)$ with
  $F_0(p)=|S^{n-2}|\int_p^\infty f_0(r)(r^2-p^2)^{(n-3)/2}r\,dr$
  $=\pi^{(n-1)/2}I^{(n-1)/2}_{-,2}f_0(p)$
  and $|S^{n-2}|=2\pi^{(n-1)/2}/\Gamma(\frac{n-1}2)$; for $n=2$, $F_0=\mathcal Af_0$. If $f\ge0$
  and the integral diverges at infinity, $Rf\equiv\infty$ in the `∫⁻` sense. Inversion, with
  $D=(2r)^{-1}d/dr$: for odd $n$ and $f_0$ such that $F_0$ is $\frac{n-1}2$ times
  differentiable, $f_0=\pi^{(1-n)/2}(-D)^{(n-1)/2}F_0$ a.e.; for even $n$ and $f\in L^1(E)$,
  $f_0(r)=2\pi^{-n/2}(-D)^{n/2}\int_r^\infty F_0(s)(s^2-r^2)^{-1/2}s\,ds$ a.e.
  *Lean shape.*
  ```lean
  theorem radonTransform_radial (hn : 2 ≤ finrank ℝ E) {f₀ : ℝ → F}
      (hf : ∀ a > 0, IntegrableOn (fun x : E ↦ ‖x‖⁻¹ • f₀ ‖x‖) {x | a < ‖x‖})
      {θ : E} (hθ : ‖θ‖ = 1) :
      ∀ᵐ p : ℝ, radonTransform (fun x ↦ f₀ ‖x‖) θ p =
        (2 * π ^ (((finrank ℝ E : ℝ) - 1) / 2) / Real.Gamma (((finrank ℝ E : ℝ) - 1) / 2)) •
          ∫ r in Ioi |p|, ((r ^ 2 - p ^ 2) ^ (((finrank ℝ E : ℝ) - 3) / 2) * r) • f₀ r := by
    sorry
  ```
  *Present.* Polar coordinates `TauCeti.integral_eq_integral_Ioi_integral_toSphere`, the
  sphere measure `TauCeti.toSphere_volume_apply_univ`, Mathlib's `integral_fun_norm_addHaar`,
  and slicing (`TauCeti.measurePreserving_orthogonalLineEquiv`).
  *Route.* Slice with 14.1, write $|p\theta+y|^2=p^2+|y|^2$, use radial integration on the
  $(n-1)$-dimensional $\theta^\perp$ (`integral_fun_norm_addHaar` there), then $r^2=p^2+\rho^2$.
  The inversions follow from $(-D)I^{k}_{-,2}=I^{k-1}_{-,2}$ (differentiation under the integral,
  for $k>1$) and the semigroup law of 13.9(iii).
  *Size.* M: depends on 14.1 and 13.9; the dimension bookkeeping on $\theta^\perp$ is the work.

**Not selected.** 13.7 (in family 13.6); 13.8 (routine corollary of 13.6: the classical form is
$\Gamma(1-\alpha)I^{1-\alpha}_{0+}$, and the constant is `Complex.Gamma_mul_Gamma_one_sub`);
13.12 (routine corollary of 13.11 with $n=2$, the projection-slice theorem 14.2 and the radial
Fourier formula of 1.11, which lean-SFVK proves as `SFVK.MotionGroups.fourier_radial`, proved,
its own proof free of `sorry` and its axioms standard although its module closure contains
unrelated admitted modules).

## 14. The Radon transform

The libraries have the measure-theoretic and Fourier-analytic frame but no Radon transform.
Present are Mathlib's Euclidean Hausdorff measure and the Cavalieri identity along a direction,
TauCeti's volume-preserving orthogonal line coordinates $(y,t)\mapsto y+t\theta$ with Tonelli
along them, polar coordinates for integrable functions, $|S^{n-1}|$, the Fourier transform
$\int e^{-2\pi i\langle x,\xi\rangle}f$ with inversion, convolution theorem and Plancherel,
Schwartz space and tempered distributions, $L^2$ Fourier multipliers, the Laplacian symbol, the
$L^2$ Hilbert transform and an unnormalized Riesz potential. Only $\int Rf\,dp=\int f$ for
indicators (and for nonnegative functions with the line as a submodule) is proved. Missing are
the Radon transform and its dual as functions, all their identities, the inversion and Plancherel
theorems, the range and support theorems, the explicit transforms, the X-ray and Funk transforms,
and the singular value decomposition. No sibling defines a Radon transform. lean-DLMF has the
$n$-dimensional Funk–Hecke formula, Gegenbauer and Jacobi polynomials, harmonic homogeneous
polynomials and the physicists' Hermite polynomials, which serve 14.11, 14.13 and 14.14.

Sources: [mathematical synopsis](SYNOPSIS.md#14-the-radon-transform);
[coverage inventory](STRUCTURE.md#14-the-radon-transform).

**Definitions needed.** Throughout, `E` is a finite-dimensional real inner product space with
`[MeasurableSpace E] [BorelSpace E]`, $n=$ `finrank ℝ E`, and `F` a complete normed `ℂ`-space.

- `SFIT.hyperplaneMeasure (θ : E) : Measure E := (volume : Measure (ℝ ∙ θ)ᗮ).map Subtype.val`,
  the Lebesgue measure of $\theta^\perp$ pushed into `E`. Defining the transform against a
  measure on `E` avoids dependent subtypes: the hyperplane of $-\theta$ is then literally the
  same measure, since `Submodule.span_singleton_neg` gives equal submodules but different
  subtypes. Bridge: for unit $\theta$, it equals $\mu HE[n-1]$ restricted to $\theta^\perp$
  (Mathlib's `MeasureTheory.Measure.euclideanHausdorffMeasure` with
  `InnerProductSpace.euclideanHausdorffMeasure_eq_volume` and isometry invariance).
- `SFIT.radonTransform (f : E → F) (θ : E) (p : ℝ) : F := ∫ y, f (p • θ + y) ∂hyperplaneMeasure θ`.
  Junk: `0` where the slice is not integrable, which is a null set of $p$ for $f\in L^1$. For
  non-unit $\theta$ the value is a different (rescaled) object, and statements assume
  `‖θ‖ = 1`. The extended-valued `SFIT.radonTransformENNReal f θ p := ∫⁻ y, f (p • θ + y) ∂…`
  carries the divergence statements of 13.11.
- `SFIT.backprojection (g : E → ℝ → F) (x : E) : F :=
  ∫ θ : Metric.sphere (0 : E) 1, g θ ⟪x, (θ : E)⟫_ℝ ∂(volume : Measure E).toSphere`, using
  Mathlib's `Measure.toSphere`, whose total mass is $|S^{n-1}|$ by TauCeti's
  `toSphere_volume_apply_univ`.
- `SFIT.radonFilter (β : ℝ) (g : ℝ → ℂ) (p : ℝ) : ℂ := 𝓕⁻ (fun σ ↦ (|σ| ^ β : ℝ) • 𝓕 g σ) p`
  ($\Lambda^\beta$ in $p$). It is used only on Schwartz $g$ and $\beta>-1$, where the integrand is
  integrable. `SFIT.rieszMultiplier (γ : ℝ) (f : E → ℂ) (x : E) : ℂ :=
  𝓕⁻ (fun ξ ↦ (‖ξ‖ ^ (-γ) : ℝ) • 𝓕 f ξ) x` ($I^\gamma$) is used for Schwartz $f$ and $\gamma<n$.
  The junk value of `Real.rpow` at $\xi=0$ sits on a null set. These differ from TauCeti's
  `TauCeti.rieszPotential` (an unnormalized `∫⁻` kernel potential); a bridge lemma
  $I^\gamma f$
  $=\pi^{\gamma-n/2}\frac{\Gamma((n-\gamma)/2)}{\Gamma(\gamma/2)}\int|x-y|^{\gamma-n}f(y)\,dy$
  for $0<\gamma<n$ is part of 14.3.
- `SFIT.xrayTransform (f : E → F) (θ : E) (y : E) : F := ∫ t : ℝ, f (y + t • θ)`, used for
  `y` orthogonal to $\theta$. `SFIT.xrayBackprojection` is defined like `backprojection` with
  the orthogonal projection `(ℝ ∙ θ)ᗮ.starProjection` (or `orthogonalProjection`).
- `SFIT.funkTransform (f : E → ℂ) (θ : E) : ℂ`, the average of `f` over the great sphere
  `Metric.sphere 0 1 ∩ (ℝ ∙ θ)ᗮ`. It is defined through the normalized `toSphere` measure of
  the subspace `(ℝ ∙ θ)ᗮ`, i.e. `(μ univ)⁻¹ • ∫ σ, f σ ∂μ` with
  `μ = (volume : Measure (ℝ ∙ θ)ᗮ).toSphere`.
- For 14.8, a predicate `SFIT.IsSphereSchwartz (g : E → ℝ → ℂ) : Prop`: $g$ is smooth on a
  neighbourhood of $S^{n-1}\times\mathbb R$, and for all $k,m$ the quantity
  $\sup_{\theta\in S^{n-1},p}|p|^k\|D^m g(\theta,p)\|$ is finite. No upstream object exists.

* **14.1. Definition and elementary properties.** Let $f\in L^1(E)$ and $|\theta|=1$.
  (i) For almost every $p$, $y\mapsto f(p\theta+y)$ is integrable on $\theta^\perp$;
  $Rf(\theta,\cdot)\in L^1(\mathbb R)$, $\int|Rf(\theta,p)|dp\le\|f\|_1$, and
  $\int Rf(\theta,p)\,dp=\int_Ef$. (ii) $Rf(-\theta,-p)=Rf(\theta,p)$. (iii)
  $R[f(\cdot+t)](\theta,p)=Rf(\theta,p+\langle t,\theta\rangle)$ for all $t\in E$. (iv) For
  $f\in\mathcal S(E)$ and $v\in E$,
  $R(\partial_vf)(\theta,\cdot)=\langle v,\theta\rangle\,\partial_pRf(\theta,\cdot)$
  and $R(\Delta f)=\partial_p^2Rf$. (v) If $g:\mathbb R\to\mathbb C$ is measurable and
  $x\mapsto|f(x)||g(\langle x,\theta\rangle)|$ is integrable, then
  $\int Rf(\theta,p)g(p)\,dp=\int_Ef(x)g(\langle x,\theta\rangle)dx$. (vi) If
  $f\in L^1$ and $|x|^kf\in L^1$, then $\theta\mapsto\int Rf(\theta,p)p^kdp$ is the restriction
  to the sphere of
  a homogeneous polynomial of degree $k$.
  *Lean shape.*
  ```lean
  theorem ae_integrable_slice {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
      ∀ᵐ p : ℝ, Integrable (fun y ↦ f (p • θ + y)) (hyperplaneMeasure θ)
  theorem integrable_radonTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
      Integrable (radonTransform f θ)
  theorem integral_norm_radonTransform_le {f : E → F} (hf : Integrable f) {θ : E}
      (hθ : ‖θ‖ = 1) : ∫ p, ‖radonTransform f θ p‖ ≤ ∫ x, ‖f x‖
  theorem integral_radonTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
      ∫ p, radonTransform f θ p = ∫ x, f x

  theorem radonTransform_neg (f : E → F) (θ : E) (p : ℝ) :
      radonTransform f (-θ) (-p) = radonTransform f θ p := by sorry

  theorem radonTransform_comp_add (f : E → F) {θ : E} (hθ : ‖θ‖ = 1) (t : E) (p : ℝ) :
      radonTransform (fun x ↦ f (x + t)) θ p = radonTransform f θ (p + ⟪t, θ⟫_ℝ) := by sorry

  theorem integral_radonTransform_mul {f : E → ℂ} {g : ℝ → ℂ} {θ : E} (hθ : ‖θ‖ = 1)
      (hfg : Integrable fun x ↦ f x * g ⟪x, θ⟫_ℝ) :
      ∫ p, radonTransform f θ p * g p = ∫ x, f x * g ⟪x, θ⟫_ℝ := by sorry
  ```
  *Present.* (i) for indicators: Mathlib's
  `EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral`
  and TauCeti's `TauCeti.volume_eq_lintegral_volume_hyperplaneSection`,
  `Submodule.lintegral_eq_lintegral_lintegral_add`
  and `TauCeti.measurePreserving_orthogonalLineEquiv`. Nothing in the siblings.
  *Route.* `measurePreserving_orthogonalLineEquiv θ hθ` identifies `volume` on `E` with
  `volume.prod volume` on `(ℝ ∙ θ)ᗮ × ℝ`, so (i) is `integrable_prod_iff` with
  `integral_prod` (after swapping factors and `add_comm`). (ii): the two submodules coincide.
  (iii): split $t=\langle t,\theta\rangle\theta+t^\perp$ and translate on $\theta^\perp$. (iv):
  differentiate under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) with
  Schwartz bounds, and apply the fundamental theorem on $\theta^\perp$ for the transverse
  derivatives. (v)–(vi) follow from (i) applied to $f(x)g(\langle x,\theta\rangle)$, and
  $(x\cdot\theta)^k$ is a homogeneous polynomial.
  *Size.* M: one coordinate change used many times; (iv) needs Schwartz dominations.

* **14.2. Projection-slice theorem.** Let $f\in L^1(E)$ and $|\theta|=1$. (i) For all
  $\sigma\in\mathbb R$, $\mathcal F_p[Rf(\theta,\cdot)](\sigma)=\hat f(\sigma\theta)$. (ii) If
  $\sigma\mapsto\hat f(\sigma\theta)$ is integrable (for $\hat f\in L^1(E)$ this holds for almost
  every $\theta$), then $Rf(\theta,p)=\int\hat f(\sigma\theta)e^{2\pi ip\sigma}d\sigma$ for almost
  every $p$. (iii) For $f,g\in L^1(E)$,
  $R(f*g)(\theta,\cdot)=Rf(\theta,\cdot)*Rg(\theta,\cdot)$ almost everywhere. (iv) If $Rf=0$
  almost everywhere for every unit $\theta$, then $f=0$ almost everywhere.
  *Lean shape.*
  ```lean
  theorem fourier_radonTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1)
      (σ : ℝ) : 𝓕 (radonTransform f θ) σ = 𝓕 f (σ • θ) := by sorry

  theorem radonTransform_convolution {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
      {θ : E} (hθ : ‖θ‖ = 1) :
      radonTransform (f ⋆ g) θ =ᵐ[volume] (radonTransform f θ ⋆ radonTransform g θ) := by sorry

  theorem ae_eq_zero_of_radonTransform {f : E → F} (hf : Integrable f)
      (h : ∀ θ : E, ‖θ‖ = 1 → radonTransform f θ =ᵐ[volume] 0) : f =ᵐ[volume] 0 := by sorry
  ```
  *Present.* `Real.fourier_eq`, `MeasureTheory.Integrable.fourierInv_fourier_eq`,
  `Real.fourier_mul_convolution_eq` (Mathlib); TauCeti's `Continuous.eq_zero_of_fourier_eq_zero`
  (for continuous $f$ only).
  *Route.* (i) is 14.1(v) with $g(p)=e^{-2\pi ip\sigma}$. (ii) is one-dimensional Fourier
  inversion. For "almost every $\theta$", polar coordinates on $\int|\hat f|$ bound
  $\int_1^\infty|\hat f(\sigma\theta)|d\sigma$, and $\hat f$ is bounded. (iii) uses (i) and
  uniqueness of the one-dimensional transform, or Fubini directly. (iv): every $\hat f(\xi)$ is
  $\widehat{Rf}(\xi/|\xi|,|\xi|)=0$, and Fourier uniqueness on $L^1$ (section 1, item 1.9) gives
  $f=0$ a.e. TauCeti's uniqueness lemma is only for continuous functions, so the $L^1$ version
  must come from 1.9.
  *Size.* S: short given 14.1 and $L^1$ Fourier uniqueness.

* **14.3. Backprojection.** Let $n\ge2$. (i) Duality: if
  $(\theta,p)\mapsto|Rf|(\theta,p)|g(\theta,p)|$ or $x\mapsto|f(x)|R^\#|g|(x)$ is integrable,
  then $\int_{S^{n-1}}\int_{\mathbb R}Rf\,g\,dp\,d\theta=\int_Ef\,R^\#g\,dx$. (ii) For
  $f\in L^p(E)$, $1\le p<n/(n-1)$, almost everywhere
  $R^\#Rf=|S^{n-2}|\,|x|^{-1}*f$, and for $f\in\mathcal S(E)$ the Fourier transform of $R^\#Rf$,
  as a tempered distribution, is $2|\xi|^{1-n}\hat f$; equivalently
  $R^\#Rf=2I^{n-1}f$. (iii) For $f\in\mathcal S(E)$ and $g$ Schwartz on $S^{n-1}\times\mathbb R$,
  $(R^\#g)*f=R^\#(g*_pRf)$.
  *Lean shape.*
  ```lean
  theorem integral_radonTransform_mul_eq_integral_mul_backprojection {f : E → ℂ}
      {g : E → ℝ → ℂ}
      (h : Integrable (fun x ↦ ‖f x‖ * ∫ θ : Metric.sphere (0 : E) 1,
        ‖g θ ⟪x, (θ : E)⟫_ℝ‖ ∂(volume : Measure E).toSphere)) :
      ∫ θ : Metric.sphere (0 : E) 1, (∫ p, radonTransform f θ p * g θ p)
          ∂(volume : Measure E).toSphere = ∫ x, f x * backprojection g x := by sorry

  theorem backprojection_radonTransform (hn : 2 ≤ finrank ℝ E) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
      (hp : p < finrank ℝ E / (finrank ℝ E - 1)) {f : E → ℂ} (hf : MemLp f p) :
      backprojection (fun θ ↦ radonTransform f θ) =ᵐ[volume] fun x ↦
        (2 * π ^ (((finrank ℝ E : ℝ) - 1) / 2) / Real.Gamma (((finrank ℝ E : ℝ) - 1) / 2) : ℝ) •
          ∫ y, ‖x - y‖⁻¹ • f y := by sorry
  ```
  *Present.* Polar coordinates, `LinearIsometryEquiv.map_toSphere` (rotation invariance),
  `TauCeti.toSphere_volume_apply_univ`, and TauCeti's `TauCeti.rieszPotential` with the
  Hardy–Littlewood–Sobolev bound (which gives the convergence in (ii)).
  *Route.* (i) is Fubini on $S^{n-1}\times E$ through 14.1. (ii): $R^\#Rf(x)=\int_{S^{n-1}}
  \int_{\theta^\perp}f(x+y)\,dy\,d\theta$. Polar coordinates in each $\theta^\perp$ followed by the
  rotation-invariant double integral $\int_{S^{n-1}}\int_{S^{n-1}\cap\theta^\perp}$ reduce this to
  $|S^{n-2}|\int f(x+z)|z|^{-1}dz$. The hard step is the "sphere of great subspheres"
  disintegration
  $\int_{S^{n-1}}\int_{S\cap\theta^\perp}h\,d\omega\,d\theta=|S^{n-2}|\int_{S^{n-1}}h$.
  Proving it via Gaussian test functions avoids building the measure on the flag manifold. The
  Riesz form needs the Fourier transform of $|x|^{-1}$ (the Riesz family of section 3).
  *Size.* M: the double-sphere identity and the $L^p$ convergence.

* **14.4. Inversion through Riesz potentials.** [Family: 14.4, 14.5, 14.6] Let $n\ge2$ and
  $f\in\mathcal S(E)$. (i) For $\gamma<n$ and all $x$,
  $R^\#\Lambda^{n-1-\gamma}Rf(x)=2\int|\xi|^{-\gamma}\hat f(\xi)e^{2\pi i\langle x,\xi\rangle}d\xi$
  (so $f=\frac12I^{-\gamma}R^\#\Lambda^{n-1-\gamma}Rf$), in particular
  $f=\frac12R^\#\Lambda^{n-1}Rf$.
  The same holds for smooth $f$ with $f(x)=O(|x|^{-N})$ for some $N>n-1$ together with its
  derivatives. (ii) For odd $n$,
  $f(x)=\frac12(2\pi)^{1-n}(-1)^{(n-1)/2}\cdot$
  $\int_{S^{n-1}}\partial_p^{n-1}Rf(\theta,\langle x,\theta\rangle)d\theta
  =\frac12(-4\pi^2)^{(1-n)/2}\Delta^{(n-1)/2}R^\#Rf(x)$, and $f(x)$ depends only on $Rf$ near the
  hyperplanes through $x$. (iii) For even $n$,
  $f(x)=\frac12(2\pi)^{1-n}(-1)^{(n-2)/2}\cdot$
  $\int_{S^{n-1}}(H\partial_p^{n-1}Rf)(\theta,\langle x,\theta\rangle)d\theta$,
  with $H$ the principal-value Hilbert transform in $p$; for $n=2$ this is
  $f(x)=\frac1{4\pi^2}\int_{S^1}\mathrm{p.v.}\!\int$
  $\frac{\partial_pRf(\theta,q)}{\langle x,\theta\rangle-q}dq\,d\theta$.
  *Lean shape.*
  ```lean
  theorem backprojection_radonFilter_radonTransform (f : 𝓢(E, ℂ)) {γ : ℝ}
      (hγ : γ < finrank ℝ E) (x : E) :
      backprojection (fun θ ↦ radonFilter (finrank ℝ E - 1 - γ) (radonTransform f θ)) x =
        2 * 𝓕⁻ (fun ξ ↦ (‖ξ‖ ^ (-γ) : ℝ) • 𝓕 f ξ) x := by sorry

  theorem eq_backprojection_iteratedDeriv_radonTransform (f : 𝓢(E, ℂ))
      (hodd : Odd (finrank ℝ E)) (x : E) :
      f x = (1 / 2 * (2 * π) ^ (1 - (finrank ℝ E : ℤ)) *
          (-1) ^ ((finrank ℝ E - 1) / 2) : ℂ) *
        ∫ θ : Metric.sphere (0 : E) 1,
          iteratedDeriv (finrank ℝ E - 1) (radonTransform f θ) ⟪x, (θ : E)⟫_ℝ
            ∂(volume : Measure E).toSphere := by sorry
  ```
  The even case is stated with the principal value as a limit along `𝓝[>] 0` of
  `∫ q in {q | ε < |⟪x, θ⟫ - q|}, …`, or through section 8's `SFIT` Hilbert transform once it
  exists.
  *Present.* Fourier inversion `Continuous.fourierInv_fourier_eq`, Schwartz Fourier calculus
  `Real.fourier_deriv`, `Real.fourier_iteratedFDeriv` (Mathlib); TauCeti's `laplacianSymbol`,
  `sqrtNegLaplacianSymbol` and the $L^2$ Hilbert transform `rieszTransform`.
  *Route.* (i): write
  $\Lambda^\beta Rf(\theta,p)=\int|\sigma|^\beta\hat f(\sigma\theta)e^{2\pi ip\sigma}d\sigma$
  by 14.2. Backprojecting, the polar formula
  $\int_{S^{n-1}}\int_{\mathbb R}|\sigma|^{n-1}h(\sigma\theta)\,d\sigma\,d\theta=2\int_Eh$
  (TauCeti polar coordinates, used twice for $\pm\sigma$) gives the right-hand side. (ii): for odd
  $n$, $|\sigma|^{n-1}=\sigma^{n-1}$, so $\Lambda^{n-1}=(2\pi)^{1-n}(-1)^{(n-1)/2}\partial_p^{n-1}$
  (`Real.fourier_deriv`); Laplacian form by `iteratedFDeriv` under $R^\#$. Locality is read off
  the formula. (iii): $|\sigma|^{n-1}=-i\,\mathrm{sgn}\,\sigma\cdot(i\sigma)^{n-1}\cdot c$, and
  identifying the multiplier $-i\,\mathrm{sgn}\,\sigma$ on Schwartz functions with the p.v.
  integral is section 8's item 8.3. The decay extension in (i) is a density argument and the
  hardest part.
  *Size.* M: (i)–(ii) are a page of Fourier calculus; (iii) waits for 8.3, and the decay
  extension adds work.

* **14.7. Plancherel formula.** For $f,g\in\mathcal S(E)$,
  $\int f\bar g=\frac12\int_{S^{n-1}}\int\Lambda^{n-1}Rf\,\overline{Rg}\,dp\,d\theta$ and
  $\|f\|_2^2=\frac12\|\Lambda^{(n-1)/2}Rf\|^2_{L^2(S^{n-1}\times\mathbb R)}$. The map
  $f\mapsto\Lambda^{(n-1)/2}Rf$ extends to a linear isometry of $L^2(E)$ onto the closed subspace
  of even functions ($h(-\theta,-p)=h(\theta,p)$) in
  $L^2(S^{n-1}\times\mathbb R,\frac12d\theta\,dp)$.
  *Lean shape.*
  ```lean
  theorem exists_radonIsometry (hn : 2 ≤ finrank ℝ E) :
      ∃ U : Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ]
          Lp ℂ 2 ((2⁻¹ : ℝ≥0∞) • ((volume : Measure E).toSphere.prod volume)),
        (∀ f : 𝓢(E, ℂ), (U (f.toLp 2) : _ → ℂ) =ᵐ[_]
          fun q ↦ radonFilter ((finrank ℝ E - 1) / 2) (radonTransform f q.1) q.2) ∧
        LinearMap.range U.toLinearMap = SFIT.evenSubmodule := by sorry
  ```
  Here `SFIT.evenSubmodule` is the closed subspace of classes with $h(-\theta,-p)=h(\theta,p)$
  a.e.; it is one more small definition.
  *Present.* Plancherel `MeasureTheory.Lp.fourierTransformₗᵢ`, `MeasureTheory.Lp.inner_fourier_eq`,
  `SchwartzMap.toLp_fourier_eq` and density of Schwartz functions in $L^2$ (Mathlib).
  *Route.* The identity follows from 14.4(i) with $\gamma=0$ and 14.3(i), or directly by
  Plancherel in $p$ and the polar formula. The isometry is extension by density
  (`DenseRange.extend`-type API, or `LinearIsometry.extend`). Surjectivity onto even functions:
  given even $h$, define $\hat f(\sigma\theta)=|\sigma|^{-(n-1)/2}\hat h(\theta,\sigma)$; evenness
  makes this well defined, and the polar formula puts it in $L^2$.
  *Size.* M: the $L^2$ extension and the range computation on $S^{n-1}\times\mathbb R$.

* **14.8. Range on $\mathcal S$ and on $C_c^\infty$ (Helgason–Ludwig).** Let $\mathcal S_H$ be
  the set of even $g$ with `IsSphereSchwartz g` such that for every $k$ the moment
  $\theta\mapsto\int g(\theta,p)p^kdp$ is the restriction of a homogeneous polynomial of degree
  $k$. Then $R$ is a linear bijection of $\mathcal S(E)$ onto $\mathcal S_H$, and of $C_c^\infty(E)$
  onto the compactly supported elements of $\mathcal S_H$. For $g\in\mathcal S_H$ and $A>0$,
  $g(\theta,p)=0$ for $|p|>A$ if and only if $R^{-1}g$ vanishes for $|x|>A$.
  *Lean shape.*
  ```lean
  theorem radonTransform_bijOn_schwartz (hn : 2 ≤ finrank ℝ E) :
      Set.BijOn (fun f : 𝓢(E, ℂ) ↦ fun (θ : E) (p : ℝ) ↦ radonTransform f θ p) Set.univ
        {g | IsSphereSchwartz g ∧ (∀ θ p, g (-θ) (-p) = g θ p) ∧
          ∀ k : ℕ, ∃ P : MvPolynomial (Fin (finrank ℝ E)) ℂ, P.IsHomogeneous k ∧
            ∀ θ : E, ‖θ‖ = 1 → ∫ p, g θ p * p ^ k = eval θ P} := by sorry
  ```
  (with `eval θ P` meaning evaluation in an orthonormal basis, e.g. through `EuclideanSpace`).
  *Present.* Schwartz space and Fourier transform on `𝓢(E, ℂ)` (Mathlib); harmonic and
  homogeneous polynomials (`MvPolynomial.harmonicSubmodule`, TauCeti). No Paley–Wiener theorem
  (section 2, item 2.8) in either library.
  *Route.* Injectivity is 14.2(iv). For surjectivity, define
  $F(\sigma\theta)=\hat g(\theta,\sigma)$.
  The moment condition makes every $\partial_\sigma^kF$ at $\sigma=0$ a homogeneous polynomial
  restricted to the sphere, which is exactly smoothness of $F$ at the origin (Taylor expansion
  in polar coordinates; this is the hard step). $F$ is rapidly decreasing with all derivatives,
  so $F=\hat f$ with $f\in\mathcal S$. The $C_c^\infty$ part and the support equivalence need the
  support theorem 14.9 and Paley–Wiener.
  *Size.* L: the smoothness-at-the-origin lemma and the Schwartz space on $S^{n-1}\times\mathbb R$
  are new theory.

* **14.9. Support theorem.** Let $f\in C(E)$ with $|x|^kf(x)$ bounded for every $k$, and $A>0$.
  If $Rf(\theta,p)=0$ for all unit $\theta$ and $|p|>A$, then $f(x)=0$ for $|x|>A$. More
  generally, if $Rf$ vanishes on every hyperplane disjoint from a compact convex $C$, then
  $f=0$ outside $C$. The decay hypothesis cannot be dropped: in $\mathbb R^2=\mathbb C$ there is
  a smooth $f$, equal to $z^{-5}$ for $|z|\ge\frac12$, whose integral over every line not
  meeting the closed unit disc vanishes.
  *Lean shape.*
  ```lean
  theorem eq_zero_of_radonTransform_eq_zero {f : E → ℂ} (hf : Continuous f)
      (hdec : ∀ k : ℕ, ∃ C, ∀ x, ‖x‖ ^ k * ‖f x‖ ≤ C) {A : ℝ} (hA : 0 < A)
      (h : ∀ θ : E, ‖θ‖ = 1 → ∀ p, A < |p| → radonTransform f θ p = 0) {x : E}
      (hx : A < ‖x‖) : f x = 0 := by sorry

  theorem exists_counterexample_support :
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ (∀ z, 1 / 2 ≤ ‖z‖ → f z = z ^ (-5 : ℤ)) ∧
        ∀ θ : ℂ, ‖θ‖ = 1 → ∀ p : ℝ, 1 < |p| → ∫ t : ℝ, f (p * θ + t * I * θ) = 0 := by sorry
  ```
  *Present.* Nothing beyond 14.1–14.2 ingredients.
  *Route.* Helgason's proof: reduce to radial $f$ by averaging over rotations (convolution with
  an approximate identity on $SO(n)$, or, more simply, integrating $f$ against spherical
  harmonics). For radial $f$, 13.11 turns the hypothesis into $I^{(n-1)/2}_{-,2}f_0=0$ on
  $(A,\infty)$, and an Abel-equation uniqueness argument with moments shows $f_0=0$ there. The
  non-radial case uses spherical-harmonic components and Gegenbauer polynomials (from lean-DLMF's
  `ultrasphericalPolynomial`). The counterexample is the residue computation
  $\int_{\text{line}}z^{-5}dz=0$ on lines missing $0$, plus a bump function.
  *Size.* L: the rotation-averaging and harmonic-component reduction is substantial.

* **14.10. Injectivity and its limits.** (i) If $f\in C_c(E)$ and $Rf(\theta,p)=0$ for all $p$
  and all $\theta$ in a nonempty open subset of $S^{n-1}$, then $f\equiv0$. (ii) The Radon
  transform of a compactly supported distribution $S$, defined by duality with $R^\#$, is
  injective; $S=c\,R^\#\Lambda RS$ with $c\ne0$, $\Lambda=\partial_p^{n-1}$ ($n$ odd) or
  $H\partial_p^{n-1}$ ($n$ even). The entire-function counterexample of the synopsis is beyond
  scope (see Not selected).
  *Lean shape.*
  ```lean
  theorem eq_zero_of_radonTransform_eq_zero_on_open {f : E → ℂ} (hf : Continuous f)
      (hc : HasCompactSupport f) {U : Set E} (hU : IsOpen U)
      (hne : (U ∩ Metric.sphere 0 1).Nonempty)
      (h : ∀ θ ∈ U ∩ Metric.sphere 0 1, ∀ p, radonTransform f θ p = 0) : f = 0 := by sorry
  ```
  *Present.* Tempered distributions (`TemperedDistribution`, Mathlib) for (ii); the identity
  theorem for analytic functions (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).
  *Route.* (i): by 14.2, $\hat f$ vanishes on the open cone over the given $\theta$. $\hat f$ is
  real-analytic because $f$ has compact support: expand $e^{-2\pi i\langle x,\xi\rangle}$ as a
  power series and integrate termwise (not in Mathlib in this form; S-sized). The identity
  theorem then gives $\hat f=0$. (ii) needs $R$ and $R^\#$ on distributions, with 14.4 by
  duality.
  *Size.* M for (i); (ii) is L because of the distributional set-up on $S^{n-1}\times\mathbb R$.

* **14.11. Radon transforms of explicit functions.** For unit $\theta$ and $p\in\mathbb R$:
  $R[e^{-a|x|^2}](\theta,p)=(\pi/a)^{(n-1)/2}e^{-ap^2}$ for $\mathrm{Re}\,a>0$ (the synopsis
  has $a>0$);
  $R\mathbf 1_{B_a}(\theta,p)=\frac{\pi^{(n-1)/2}}{\Gamma(\frac{n+1}2)}(a^2-p^2)_+^{(n-1)/2}$;
  for $\mathrm{Re}\,\lambda>0$ and $|p|<a$,
  $R[(a^2-|x|^2)_+^{\lambda/2-1}]=c_\lambda(a^2-p^2)^{(\lambda+n-3)/2}$ (and $0$ for
  $|p|\ge a$); for $u>0$, $R[(u+|x|^2)^{-(\lambda+n-1)/2}]=c_\lambda(u+p^2)^{-\lambda/2}$, with
  $c_\lambda=\pi^{(n-1)/2}\Gamma(\lambda/2)/\Gamma(\frac{\lambda+n-1}2)$; and for $n=2$,
  $\theta=(\cos\phi,\sin\phi)$, $l,k\ge0$, $c>0$,
  $R[H_l(cx_1)H_k(cx_2)e^{-c^2|x|^2}](\theta,p)$
  $=\frac{\sqrt\pi}c\cos^l\phi\sin^k\phi\,H_{l+k}(cp)e^{-c^2p^2}$
  with physicists' Hermite polynomials.
  *Lean shape.*
  ```lean
  theorem radonTransform_gaussian {a : ℂ} (ha : 0 < a.re) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
      radonTransform (fun x : E ↦ cexp (-a * ‖x‖ ^ 2)) θ p =
        (π / a) ^ (((finrank ℝ E : ℂ) - 1) / 2) * cexp (-a * p ^ 2) := by sorry

  theorem radonTransform_indicator_ball {a : ℝ} (ha : 0 < a) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
      radonTransform ((Metric.ball (0 : E) a).indicator 1) θ p =
        π ^ (((finrank ℝ E : ℝ) - 1) / 2) / Real.Gamma ((finrank ℝ E + 1) / 2) *
          (max (a ^ 2 - p ^ 2) 0) ^ (((finrank ℝ E : ℝ) - 1) / 2) := by sorry
  ```
  *Present.* `GaussianFourier.integral_cexp_neg_mul_sq_norm`, `InnerProductSpace.volume_ball`,
  `integral_fun_norm_addHaar` (Mathlib); `TauCeti.integral_rpow_mul_one_add_sq_rpow` and the
  real Beta integrals (TauCeti). Physicists' Hermite polynomials:
  `DLMF.OrthogonalPolynomials.hermitePolynomialH` in lean-DLMF (a definition; Mathlib has only
  the probabilists' `Polynomial.hermite`).
  *Route.* Each case is 14.1's slicing followed by a radial integral on $\theta^\perp$: the
  Gaussian integral, the ball volume, and two Beta integrals after $\rho^2=b^2u$. The Hermite
  case: write $H_l(cx_1)H_k(cx_2)$ in rotated coordinates $(p,s)$ and use the generating function
  $e^{2tz-t^2}$ to reduce to the Gaussian case with a complex shift (13.11-free).
  *Size.* S per formula (M for the Hermite case).

* **14.12. X-ray transform.** Let $f\in L^1(E)$, $|\theta|=1$. Then
  $\int_{\theta^\perp}|Pf(\theta,y)|dy\le\|f\|_1$. The Fourier transform of $P_\theta f$ on
  $\theta^\perp$ satisfies $\widehat{P_\theta f}(\eta)=\hat f(\eta)$ for $\eta\in\theta^\perp$. For
  $f\in\mathcal S(E)$, $P^\#Pf=2|x|^{1-n}*f$. For $n=2$,
  $Pf(\theta,y)=Rf(\theta^\perp,\langle y,\theta^\perp\rangle)$,
  $\theta^\perp$ being $\theta$ rotated by $\pi/2$.
  *Lean shape.*
  ```lean
  theorem fourier_xrayTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1)
      (η : (ℝ ∙ θ)ᗮ) :
      𝓕 (fun y : (ℝ ∙ θ)ᗮ ↦ xrayTransform f θ y) η = 𝓕 f (η : E) := by sorry

  theorem xrayBackprojection_xrayTransform (f : 𝓢(E, ℂ)) (x : E) :
      xrayBackprojection (fun θ y ↦ xrayTransform f θ y) x =
        2 * ∫ y, ‖x - y‖ ^ (1 - (finrank ℝ E : ℝ)) * f y := by sorry
  ```
  *Present.* TauCeti's `TauCeti.lintegral_eq_lintegral_lintegral_line` (Tonelli along lines) and
  `TauCeti.integral_mul_integral_line_eq`; Fourier transform on the subspace (Mathlib).
  *Route.* Fubini in the line coordinates; the Fourier statement is (i) with
  $\langle y+t\theta,\eta\rangle=\langle y,\eta\rangle$.
  $P^\#P$: shift $t$ by $\langle x,\theta\rangle$, fold $t\mapsto-t$, and use polar coordinates
  centred at $x$.
  *Size.* S: follows the pattern of 14.1–14.3 with an easier geometry.

* **14.13. Funk transform.** Let $n\ge3$. $\mathcal F$ is bounded on $L^p(S^{n-1})$,
  $1\le p\le\infty$, and on $C(S^{n-1})$, with norm $1$. For a harmonic homogeneous polynomial
  $Y$ of degree $m$, $\mathcal F(Y|_{S^{n-1}})=f_mY|_{S^{n-1}}$, with $f_m=0$ for odd $m$ and
  $f_m=(-1)^{m/2}\frac{\Gamma(\frac{n-1}2)\Gamma(\frac{m+1}2)}{\sqrt\pi\,\Gamma(\frac{m+n-1}2)}$ for
  even $m$ (equivalently $f_m=C^{(n-2)/2}_m(0)/C^{(n-2)/2}_m(1)$). Hence $\mathcal F$ annihilates
  odd functions and is injective on even functions in $L^1(S^{n-1})$.
  *Lean shape.*
  ```lean
  theorem funkTransform_harmonic (hn : 3 ≤ finrank ℝ E) {m : ℕ}
      {P : MvPolynomial (Fin (finrank ℝ E)) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule m)
      (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) {θ : E} (hθ : ‖θ‖ = 1) :
      funkTransform (fun x ↦ (eval (b.repr x) P : ℂ)) θ =
        (if Even m then (-1) ^ (m / 2) * Complex.Gamma ((finrank ℝ E - 1) / 2) *
          Complex.Gamma ((m + 1) / 2) / (√π * Complex.Gamma ((m + finrank ℝ E - 1) / 2))
         else 0) * (eval (b.repr θ) P : ℂ) := by sorry
  ```
  *Present.* TauCeti's `MvPolynomial.harmonicSubmodule` with the Fischer decomposition. lean-DLMF
  proves the $n$-dimensional Funk–Hecke formula `DLMF.SphericalHarmonics.funk_hecke_dimension`
  for continuous kernels (proved, standard axioms; its module closure contains unrelated
  admitted modules), with `DLMF.SphericalHarmonics.IsHarmonicHomogeneous` and
  `DLMF.OrthogonalPolynomials.ultrasphericalPolynomial`.
  *Route.* Funk–Hecke applies to continuous $f(\langle x,\theta\rangle)$. Apply it to an
  approximate identity $\phi_\varepsilon(t)$ concentrating at $t=0$ with the normalizing weight
  $(1-t^2)^{(n-3)/2}$. The left side converges to $|S^{n-2}|\,\mathcal FY(\theta)$ by the
  coarea/slice formula on the sphere (a sphere analogue of 14.1, the hard step). The right side
  converges to $|S^{n-2}|\,C_m(0)/C_m(1)\,Y(\theta)$. Boundedness is rotation averaging. Injectivity
  on even $L^1$ follows from density of harmonic polynomials (Stone–Weierstrass on the sphere)
  and $f_m\ne0$ for even $m$.
  *Size.* M: port of DLMF's Funk–Hecke plus one slicing lemma on the sphere.

* **14.14. Singular value decomposition on the ball.** With the notation of the synopsis
  ($\lambda>n/2-1$, weights $W$, $w$, functions $\eta_\nu$ built from Jacobi polynomials and
  harmonic polynomials, $\zeta_\nu$ built from Gegenbauer polynomials, constants
  $c_\nu,d_\nu,s_\nu$): $R:L^2(B;W)\to L^2_{\mathrm{even}}(S^{n-1}\times(-1,1);w)$ is bounded,
  $\{\eta_\nu\}$ and $\{\zeta_\nu\}$ are orthonormal bases, $R\eta_\nu=s_\nu\zeta_\nu$, and the two
  expansions converge in norm.
  *Lean shape.*
  ```lean
  theorem radonTransform_svdBall (hn : 2 ≤ finrank ℝ E) {lam : ℝ}
      (hlam : (finrank ℝ E : ℝ) / 2 - 1 < lam) (ν : SFIT.BallSVDIndex E) :
      (fun θ t ↦ radonTransform (radonSVDInput lam ν) θ t) =
        fun θ t ↦ radonSVDValue lam ν * radonSVDOutput lam ν θ t := by sorry
  ```
  with `SFIT.radonSVDInput`, `SFIT.radonSVDOutput`, `SFIT.radonSVDValue` the functions and
  constants of the synopsis, plus `HilbertBasis` statements for both families.
  *Present.* lean-DLMF: `DLMF.OrthogonalPolynomials.jacobiPolynomialP`,
  `ultrasphericalPolynomial`, `jacobiMeasure`, Jacobi orthogonality, and fractional Jacobi
  transforms (`JacobiFractionalTransforms`, Bateman-type; module closure has unrelated
  admissions). Nothing in the libraries (no Jacobi or Gegenbauer polynomials).
  *Route.* Compute $R\eta_\nu$ by writing $Y(x/|x|)|x|^m$ times a radial function and using a
  Funk–Hecke-type reduction to a one-dimensional Erdélyi–Kober integral (13.9) of a Jacobi
  polynomial, which is a Gegenbauer polynomial by a Bateman-type identity (lean-DLMF has the
  related fractional Jacobi transforms). Orthonormality of $\eta_\nu,\zeta_\nu$ is Jacobi and
  Gegenbauer orthogonality with the spherical-harmonic one. Completeness needs density of
  polynomials in weighted $L^2$.
  *Size.* L: needs 13.9, 14.13-type reductions, and a spherical-harmonic Hilbert basis.

**Not selected.** 14.5 and 14.6 (in family 14.4); the entire-function counterexample of 14.10
(Armitage's construction, research-level and beyond scope; the rest of 14.10 is selected).

## 15. The continuous wavelet transform

The libraries define no wavelet, admissibility constant, wavelet family or wavelet transform,
and no Hankel transform. They provide the $L^1$ and $L^2$ Fourier analysis on $\mathbb R$:
continuity and the sup bound of $\hat\psi$, Plancherel on $L^2$, TauCeti's translation and
dilation rules, Gaussian transforms and Gaussian–Hermite moments, and TauCeti's Haar system on
$[0,1]$. Proved are only the continuity of $\hat\psi$ for $\psi\in L^1$ (15.1) and the Morlet value
$\hat\psi(0)$ (15.9). No sibling treats wavelets. The Bessel wavelet transform of 15.11–15.12
rests on the Hankel Plancherel theorem and translation of section 10 (items 10.4 and 10.14),
which no library proves. lean-SFVK states Hankel inversion and Plancherel but leaves them
admitted (`SFVK.MotionGroups.hankelTransform_hankelTransform`,
`SFVK.MotionGroups.lintegral_hankelTransform`, both `sorry`), and so does lean-DLMF
(`DLMF.AlgebraicAnalytic.tendsto_hankel_kernel`, `tendsto_bessel_kernel`, `sorry`).

Sources: [mathematical synopsis](SYNOPSIS.md#15-the-continuous-wavelet-transform);
[coverage inventory](STRUCTURE.md#15-the-continuous-wavelet-transform).

**Definitions needed.**

- `SFIT.waveletDilate (ψ : ℝ → ℂ) (a b t : ℝ) : ℂ :=`
  `((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ ((t - b) / a)`
  ($\psi_{a,b}$). At $a=0$, `Real.rpow` gives $0^{-1/2}=0$, so $\psi_{0,b}=0$; this is harmless
  because $\{a=0\}$ is null and every statement assumes `a ≠ 0` or integrates over it. An
  `Lp ℂ 2` version, `SFIT.waveletDilateLp ψ a b`, is obtained from the composition of `ψ` with a
  measure-preserving map up to scaling (`MeasureTheory.Lp.compMeasurePreserving` together with a
  scalar).
- `SFIT.waveletTransform (ψ f : ℝ → ℂ) (a b : ℝ) : ℂ := ∫ t, conj (waveletDilate ψ a b t) * f t`.
  For $\psi,f\in L^2$ the integrand is integrable, so no junk arises. It equals
  `⟪waveletDilateLp ψ a b, f⟫_ℂ` (Mathlib's inner product is conjugate-linear in the first
  argument, matching $\langle f,\psi_{a,b}\rangle$ of the synopsis).
- `SFIT.waveletAdmissibility (ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ := ∫⁻ ξ, ‖𝓕 ψ ξ‖ₑ ^ 2 / ‖ξ‖ₑ`,
  using the $L^2$ Fourier transform (Mathlib's `FourierTransform` instance on `Lp` via
  `MeasureTheory.Lp.fourierTransformₗᵢ`). The function-level `𝓕` would be a junk value for
  $\psi\notin L^1$. Extended-valued, so $C_\psi=\infty$ is a value, not a junk `0`.
  `SFIT.IsWavelet ψ : Prop := waveletAdmissibility ψ < ⊤`.
- For 15.11: `SFIT.hankelSymmetric (μ : ℝ) (g : ℝ → ℂ) (k : ℝ) : ℂ := ∫ r in Ioi 0,
  ((Real.sqrt (k * r) : ℂ) * Complex.besselJ μ (k * r)) * g r` ($h_\mu$; bridge to section 10's
  `SFIT.hankelTransform` via $h_\nu g(k)=k^{1/2}\mathcal H_\nu[r^{-1/2}g](k)$), its $L^2$ extension
  from 10.4, `SFIT.besselWaveletAdmissibility μ ψ := ∫⁻ x in Ioi 0, ‖h_μ ψ x‖ₑ ^ 2 / x ^ (2μ+2)`,
  and `SFIT.besselWaveletTransform μ ψ f b a`.

* **15.1. Admissible wavelets.** Let $\psi\in L^2(\mathbb R)$. (i) If also $\psi\in L^1$ and
  $C_\psi<\infty$, then $\int\psi=\hat\psi(0)=0$. (ii) If $\psi\in L^1\cap L^2$,
  $\int|t\psi(t)|dt<\infty$ and $\int\psi=0$, then $C_\psi<\infty$. (iii) If $C_\psi<\infty$ and
  $\phi\in L^1$, then $C_{\psi*\phi}\le\|\phi\|_1^2C_\psi<\infty$; the synopsis also assumes $\phi$
  bounded, which is not needed.
  *Lean shape.*
  ```lean
  theorem integral_eq_zero_of_waveletAdmissibility_lt_top {ψ : ℝ → ℂ} (h1 : Integrable ψ)
      (h2 : MemLp ψ 2) (hC : waveletAdmissibility (h2.toLp ψ) < ⊤) : ∫ t, ψ t = 0 := by sorry

  theorem waveletAdmissibility_lt_top_of_integral_eq_zero {ψ : ℝ → ℂ} (h1 : Integrable ψ)
      (h2 : MemLp ψ 2) (hmom : Integrable fun t ↦ t * ψ t) (h0 : ∫ t, ψ t = 0) :
      waveletAdmissibility (h2.toLp ψ) < ⊤ := by sorry
  ```
  *Present.* Continuity of $\hat\psi$ for $\psi\in L^1$ (`VectorFourier.fourierIntegral_continuous`;
  TauCeti `MeasureTheory.Integrable.continuous_fourier`); the identification of the $L^2$
  transform with the integral on $L^1\cap L^2$ (TauCeti,
  `MeasureTheory.Integrable.coeFn_fourier_toLp`,
  cited in STRUCTURE's section 2 notes); the moment rule `hasFDerivAt_fourierIntegral`
  (Mathlib).
  *Route.* (i): $\hat\psi$ is continuous, and $\hat\psi(0)\ne0$ makes $|\hat\psi|^2/|\xi|$
  non-integrable near $0$. (ii): the first moment makes $\hat\psi$ $C^1$ with $\hat\psi(0)=0$, so
  $|\hat\psi(\xi)|\le C|\xi|$ near $0$; on $|\xi|\ge1$ use $\psi\in L^2$. (iii):
  $\widehat{\psi*\phi}=\hat\psi\hat\phi$ in $L^2$ (TauCeti's `Real.fourier_convolution_eq` for
  $L^1$ data, extended to $L^2*L^1$ by density) and $|\hat\phi|\le\|\phi\|_1$.
  *Size.* S: short estimates once the $L^1$/$L^2$ identification is available.

* **15.2. Wavelet family and continuous wavelet transform.** [Family: 15.2, 15.3]
  Let $\psi,f\in L^2(\mathbb R)$,
  $a\ne0$, $b\in\mathbb R$. (i) $\|\psi_{a,b}\|_2=\|\psi\|_2$ and
  $\widehat{\psi_{a,b}}(\xi)=|a|^{1/2}e^{-2\pi ib\xi}\hat\psi(a\xi)$ (as $L^2$ functions).
  (ii) $W_\psi f(a,b)=|a|^{1/2}\int\hat f(\xi)\overline{\hat\psi(a\xi)}e^{2\pi ib\xi}d\xi$, an
  absolutely convergent integral. (iii) $W_\psi f$ is linear in $f$, conjugate-linear in $\psi$,
  continuous on $(\mathbb R\setminus\{0\})\times\mathbb R$, and
  $|W_\psi f(a,b)|\le\|f\|_2\|\psi\|_2$.
  (iv) $W_\psi[f(\cdot-c)](a,b)=W_\psi f(a,b-c)$ and
  $W_\psi[s^{-1/2}f(\cdot/s)](a,b)=W_\psi f(a/s,b/s)$
  for $s>0$.
  *Lean shape.*
  ```lean
  theorem waveletTransform_eq_integral_fourier {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2)
      {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
      waveletTransform ψ f a b = ((|a| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ ξ, (𝓕 (hf.toLp f) : ℝ → ℂ) ξ * conj ((𝓕 (hψ.toLp ψ) : ℝ → ℂ) (a * ξ)) *
          cexp (2 * π * I * b * ξ) := by sorry

  theorem continuousOn_waveletTransform {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2) :
      ContinuousOn (fun q : ℝ × ℝ ↦ waveletTransform ψ f q.1 q.2) {q | q.1 ≠ 0} := by sorry
  ```
  *Present.* TauCeti's `TauCeti.fourier_comp_smul` and `TauCeti.fourier_comp_sub_const` (on
  functions); Mathlib's `MeasureTheory.Lp.inner_fourier_eq` (Parseval on $L^2$).
  *Route.* (i): change of variables for the norm; for the transform, apply TauCeti's rules on
  $L^1\cap L^2$ and extend by density, or prove the $L^2$ rule via `inner_fourier_eq`
  against Schwartz test functions. (ii): Parseval `inner_fourier_eq` with (i). (iii):
  Cauchy–Schwarz; continuity because $(a,b)\mapsto\psi_{a,b}$ is continuous into $L^2$ for
  $a\ne0$ (continuity of translation and dilation in $L^2$, via density of $C_c$). (iv):
  changes of variables.
  *Size.* S: standard $L^2$ manipulations; the continuity of dilation in $L^2$ is the only real
  lemma.

* **15.4. Isometry (Parseval formula).** [Family: 15.4, 15.5, 15.6] Let $\psi\in L^2$ with
  $C_\psi<\infty$ and $f,g\in L^2$. (i) $(a,b)\mapsto W_\psi f(a,b)\overline{W_\psi g(a,b)}a^{-2}$
  is integrable on $(\mathbb R\setminus\{0\})\times\mathbb R$ and its integral is
  $C_\psi\langle f,g\rangle$; so $C_\psi^{-1/2}W_\psi$ is a linear isometry
  $L^2(\mathbb R)\to L^2(\mathbb R^2,a^{-2}da\,db)$. If
  $\int_0^\infty|\hat\psi(\xi)|^2\xi^{-1}d\xi=\int_0^\infty|\hat\psi(-\xi)|^2\xi^{-1}d\xi$ (e.g.
  $\psi$ real), the same holds over $a>0$ with $C_\psi/2$. (ii) Weak inversion: for $g\in L^2$,
  $\langle f,g\rangle=C_\psi^{-1}\iint W_\psi f(a,b)\langle\psi_{a,b},g\rangle a^{-2}db\,da$.
  (iii) The range of $W_\psi$ is closed; $F$ in $L^2(a^{-2}da\,db)$ lies in it iff
  $F(a',b')=\iint F(a,b)K(a',b';a,b)a^{-2}db\,da$ with
  $K=C_\psi^{-1}\langle\psi_{a,b},\psi_{a',b'}\rangle$.
  *Lean shape.*
  ```lean
  theorem integral_waveletTransform_mul_conj {ψ f g : ℝ → ℂ} (hψ : MemLp ψ 2)
      (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤) (hf : MemLp f 2) (hg : MemLp g 2) :
      Integrable (fun q : ℝ × ℝ ↦ waveletTransform ψ f q.1 q.2 *
          conj (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2) ∧
        ∫ q : ℝ × ℝ, waveletTransform ψ f q.1 q.2 * conj (waveletTransform ψ g q.1 q.2) /
            (q.1 : ℂ) ^ 2 =
          (waveletAdmissibility (hψ.toLp ψ)).toReal * ∫ t, conj (g t) * f t := by sorry
  ```
  The isometry is then packaged as
  `SFIT.waveletIsometry : Lp ℂ 2 volume →ₗᵢ[ℂ] Lp ℂ 2 (volume.withDensity fun q ↦ ‖q.1‖ₑ⁻¹ ^ 2)`
  (scaled by $C_\psi^{-1/2}$). The range statement uses `LinearIsometry.range` and the orthogonal
  projection `starProjection`. The set $\{a=0\}$ is null, so integrating over all of $\mathbb R^2$
  is the same; `‖0‖ₑ⁻¹ = ⊤` there is harmless.
  *Present.* Plancherel and Parseval on $L^2(\mathbb R)$ (Mathlib). TauCeti's Littlewood–Paley
  theorem is a discrete analogue only.
  *Route.* For fixed $a$, Plancherel in $b$ via 15.3(ii) gives
  $\int W_\psi f\overline{W_\psi g}\,db=|a|\int\hat f\bar{\hat g}|\hat\psi(a\xi)|^2d\xi$. Tonelli
  in $(a,\xi)$ with $\int|\hat\psi(a\xi)|^2|a|^{-1}da=C_\psi$ for $\xi\ne0$ finishes (i).
  Integrability: first for $f=g$ with `∫⁻`, then polarization. (ii) is (i) read as a weak
  integral. (iii): $P=W_\psi W_\psi^*/C_\psi$ is the orthogonal projection onto the range, and
  its kernel is $K$.
  *Size.* M: one Tonelli argument with careful measurability, plus the Hilbert-space packaging.

* **15.7. Haar, Mexican hat and Morlet examples.** [Family: 15.7, 15.8, 15.9] (i) For
  $\psi=\mathbf 1_{[0,1/2)}-\mathbf 1_{[1/2,1)}$: $\int\psi=0$, $\|\psi\|_2=1$,
  $|\hat\psi(\xi)|=\sin^2(\pi\xi/2)/(\pi|\xi|/2)$ for $\xi\ne0$, and $C_\psi=2\log2$. (ii) For
  $\psi(t)=(1-t^2)e^{-t^2/2}$: $\psi=-\frac{d^2}{dt^2}e^{-t^2/2}$, $\int\psi=\int t\psi=0$,
  $\int t^2\psi=-2\sqrt{2\pi}\ne0$, $\hat\psi(\xi)=\sqrt{2\pi}(2\pi\xi)^2e^{-2\pi^2\xi^2}$, and
  $C_\psi=2\pi$. (iii) For $\omega_0\in\mathbb R$ and $\psi(t)=e^{i\omega_0t-t^2/2}$,
  $\hat\psi(0)=\sqrt{2\pi}e^{-\omega_0^2/2}\ne0$, so $C_\psi=\infty$. The corrected
  $\psi(t)=(e^{i\omega_0t}-e^{-\omega_0^2/2})e^{-t^2/2}$ has $\int\psi=0$ and $C_\psi<\infty$; it
  is nonzero exactly when $\omega_0\ne0$.
  *Lean shape.*
  ```lean
  theorem waveletAdmissibility_haar :
      waveletAdmissibility (haarWaveletLp) = ENNReal.ofReal (2 * Real.log 2) := by sorry

  theorem waveletAdmissibility_mexicanHat :
      waveletAdmissibility (mexicanHatLp) = ENNReal.ofReal (2 * π) := by sorry

  theorem waveletAdmissibility_morlet (ω₀ : ℝ) :
      waveletAdmissibility (morletLp ω₀) = ⊤ := by sorry
  ```
  where `haarWaveletLp`, `mexicanHatLp`, `morletLp` are the `MemLp.toLp` of the explicit functions.
  *Present.* `fourierIntegral_gaussian` (Morlet $\hat\psi(0)$, Mathlib); `fourier_gaussian_pi`,
  `Real.fourier_deriv`; TauCeti's Hermite–Gaussian moments
  `TauCeti.integral_pow_mul_cexp_neg_sq_div_two_sub_I_mul` and `TauCeti.unitInterval.haarFun`
  with `integral_haarFun` on $[0,1]$.
  *Route.* Haar: direct integration of $e^{-2\pi it\xi}$ on two intervals, then
  $C_\psi=2\int_0^\infty\sin^4u/u^3\,du=2\log2$. That integral is the one genuinely new real
  integral, obtained by integrating by parts twice to $\int_0^\infty(\cos2u-\cos4u)/u\,du$ and
  Frullani's integral; Frullani is not in Mathlib and needs a short proof. Mexican hat: the
  derivative rule on the Gaussian transform, then $\int_0^\infty\xi^3e^{-4\pi^2\xi^2}d\xi$ by
  `integral_rpow_mul_exp_neg_mul_rpow`-type Gamma integrals. Morlet: 15.1(i) contrapositive.
  *Size.* S: computations, with a small Frullani lemma.

* **15.11. Bessel wavelet transform.** [Family: 15.11, 15.12] Let $\mu\ge-\frac12$, and take the
  Hankel translate $\psi(x,y)$ in its Fourier–Bessel form (second formula of 15.10), which
  is valid for every $\mu\ge-\frac12$; the kernel form needs $\mu>-\frac12$. Let
  $\psi\in L^2(0,\infty)$ be real-valued with
  $C_{\mu,\psi}=\int_0^\infty x^{-2\mu-2}|h_\mu\psi(x)|^2dx<\infty$. For $f\in L^2(0,\infty)$,
  $b\ge0$, $a>0$: (i) $B_\psi f(b,a)=a^{\mu-1/2}\int f(t)\psi(t/a,b/a)dt
  =\int_0^\infty(bx)^{1/2}J_\mu(bx)h_\mu f(x)x^{-\mu-1/2}h_\mu\psi(ax)dx$, with $\psi(x,y)$ the
  Hankel translate of 15.10. (ii) For $f,g\in L^2(0,\infty)$,
  $\int_0^\infty\int_0^\infty B_\psi f\,\overline{B_\psi g}\,a^{-2\mu-2}db\,da$
  $=C_{\mu,\psi}\langle f,g\rangle$,
  and $f=C_{\mu,\psi}^{-1}\iint B_\psi f(b,a)\psi(\cdot/a,b/a)a^{-\mu-5/2}db\,da$ weakly in $L^2$.
  *Lean shape.*
  ```lean
  theorem integral_besselWaveletTransform_mul_conj {μ : ℝ} (hμ : -1 / 2 ≤ μ) {ψ f g : ℝ → ℂ}
      (hψr : ∀ t, (ψ t).im = 0) (hψ : MemLp ψ 2 (volume.restrict (Ioi 0)))
      (hC : besselWaveletAdmissibility μ ψ < ⊤) (hf : MemLp f 2 (volume.restrict (Ioi 0)))
      (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), besselWaveletTransform μ ψ f q.1 q.2 *
          conj (besselWaveletTransform μ ψ g q.1 q.2) / (q.2 : ℂ) ^ (2 * μ + 2) =
        (besselWaveletAdmissibility μ ψ).toReal * ∫ t in Ioi 0, conj (g t) * f t := by sorry
  ```
  *Present.* `Complex.besselJ` (Mathlib). lean-SFVK's `SFVK.MotionGroups.hankelTransform` with
  admitted inversion and Plancherel. lean-DLMF's product integrals
  (`DLMF.Bessel.besselJ_mul_besselJ_sonine_angular`, proved) and Gegenbauer's addition theorem
  `DLMF.Bessel.besselJ_addition` (proved, `0 < ν.re`, standard axioms; module closure has an
  unrelated admission) are routes to the product formula of 10.14.
  *Route.* (i) is Fubini with the Fourier–Bessel form of the Hankel translate (15.10, from 10.14).
  (ii) copies 15.4: Hankel Plancherel (10.4) in $b$, then Tonelli in $(a,x)$ with
  $\int_0^\infty a^{-2\mu-2}|h_\mu\psi(ax)|^2da=x^{2\mu+1}C_{\mu,\psi}$; weak inversion is (ii)
  read weakly.
  *Size.* M given 10.4 and 10.14; L counting those prerequisites.

**Not selected.** 15.3 (in family 15.2, whose (i) is a routine corollary of TauCeti's
`fourier_comp_smul` and `fourier_comp_sub_const`); 15.5 and 15.6 (in family 15.4); 15.8 and
15.9 (in family 15.7); 15.10 (routine corollary of the Hankel Plancherel theorem 10.4 and the
Hankel translation 10.14 of section 10, after the change of normalization
$h_\mu g(k)=k^{1/2}\mathcal H_\mu[r^{-1/2}g](k)$; the kernel $D_\mu$ needs $\mu>-\frac12$, see the
corrections file); 15.12 (in family 15.11).

## 16. The Weinstein transform

Nothing in the section is proved in the libraries. They define $J_\alpha$ through ${}_0\tilde F_1$
(`Complex.besselJ`, `Complex.regularizedHGFun`, entire for $p=0$, value at $0$), and TauCeti
gives the series coefficients; this makes $\mathcal J_\alpha$ an entire function in one line.
The Fourier analysis in $x'$ is complete in Mathlib. The missing pieces are all Bessel-side:
the Poisson integral and bounds for $\mathcal J_\alpha$, the eigenfunction system, the Hankel
inversion and Plancherel theorems (section 10, items 10.2 and 10.4), the Weber integral, and the
product formula behind the generalized translation (10.14). lean-DLMF supplies the Poisson
integral of ${}_0\tilde F_1$ (`DLMF.Bessel.regularized0F1_eq_poisson_cos`), Bessel's equation
(`DLMF.Bessel.besselJ_ode`), Weber's Gaussian integral (`DLMF.Bessel.sonine_integral`), Sonine's
angular integrals and Gegenbauer's addition theorem, all proved with standard axioms. lean-SFVK's
`SFVK.MotionGroups.besselZonal n λ r` is $\mathcal J_{n/2-1}(\lambda r)$ as a `tsum`. The section
needs first one normalized Bessel function, shared with section 10's $\mathfrak j_\nu$ (10.14), the
weighted measure on $E\times(0,\infty)$, and the kernel and transform.

Sources: [mathematical synopsis](SYNOPSIS.md#16-the-weinstein-transform);
[coverage inventory](STRUCTURE.md#16-the-weinstein-transform).

**Definitions needed.** `E` is a finite-dimensional real inner product space (the $x'$ variables,
$d-1=$ `finrank ℝ E` $\ge1$); points of $\mathbb R^d_+$ are `x : E × ℝ` with `0 < x.2`.

- `SFIT.Hankel.besselJNormalized (α z : ℂ) : ℂ := Complex.Gamma (α + 1) *
  Complex.regularizedHGFun 0 {α + 1} (-(z ^ 2 / 4))`. Entire in `z` for every `α`. At
  $\alpha\in\{-1,-2,\dots\}$, `Complex.Gamma` returns its junk value $0$, which is harmless since
  all statements assume `-1/2 < α.re` (or $\alpha>-\frac12$). Use the same declaration for
  section 10's $\mathfrak j_\nu$. Bridges:
  `besselJNormalized α z = Complex.Gamma (α + 1) * (z / 2) ^ (-α) * Complex.besselJ α z` for
  `z ≠ 0` (unfold `Complex.besselJ_def`), and
  `SFVK.MotionGroups.besselZonal n lam r = besselJNormalized (n / 2 - 1) (lam * r)`.
- `SFIT.weinsteinMeasure (α : ℝ) : Measure (E × ℝ) :=`
  `ENNReal.ofReal (((2 * π) ^ ((finrank ℝ E : ℝ) / 2))⁻¹
  / (2 ^ α * Real.Gamma (α + 1))) • (volume : Measure E).prod
  ((volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1)))`
  ($\mu_\alpha$). $L^p_\alpha$ is `Lp ℂ p (weinsteinMeasure α)`.
- `SFIT.weinsteinKernel (α : ℝ) (x : E × ℝ) (ξ : E × ℂ) : ℂ :=
  cexp (-(I * ⟪x.1, ξ.1⟫)) * besselJNormalized α (x.2 * ξ.2)`, with real $\xi'$ and complex
  $\xi_d$. The complex-$\xi'$ case of 16.4 needs the bilinear (not sesquilinear) pairing; use
  `∑ i, x i * ξ i` in coordinates when $\xi'$ is complex.
- `SFIT.weinsteinTransform (α : ℝ) (φ : E × ℝ → ℂ) (ξ : E × ℝ) : ℂ :=
  ∫ x, weinsteinKernel α x (ξ.1, ξ.2) * φ x ∂weinsteinMeasure α`. Junk: `0` off
  integrability; statements assume `Integrable φ (weinsteinMeasure α)` or $\varphi\in\mathcal S_*$.
- `SFIT.weinsteinSchwartz : Submodule ℂ (E × ℝ → ℂ)`: restrictions of Schwartz functions
  `𝓢(E × ℝ, ℂ)` that are even in the last variable (the corrected $\mathcal S_*$; see the
  corrections file).
- `SFIT.weinsteinOperator (α : ℝ) (φ : E × ℝ → ℂ) (x : E × ℝ) : ℂ`: the Laplacian in `x.1`
  (`InnerProductSpace.laplacian` / Mathlib's `Δ` on `E`) plus
  $\partial_{x_d}^2+\frac{2\alpha+1}{x_d}\partial_{x_d}$, via `deriv` along the second factor.
  At $x_d=0$ the value $1/0=0$ gives a junk value on a null set.
- `SFIT.weinsteinTranslation (α : ℝ) (x : E × ℝ) (φ : E × ℝ → ℂ) (y : E × ℝ) : ℂ` (the integral
  over $\vartheta\in(0,\pi)$ of 16.10) and `SFIT.weinsteinConvolution`.

* **16.1. Measure and function spaces.** $\mathcal S_*\subseteq L^p_\alpha$ for $1\le p\le\infty$,
  and
  $\mathcal S_*$ is dense in $L^p_\alpha$ for $1\le p<\infty$, with $\mathcal S_*$ the
  restrictions to
  $\mathbb R^d_+$ of Schwartz functions on $\mathbb R^d$ even in $x_d$ (corrected form).
  *Lean shape.*
  ```lean
  theorem dense_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
      (hp : p ≠ ⊤) :
      Dense {F : Lp ℂ p (weinsteinMeasure (E := E) α) |
        ∃ φ ∈ weinsteinSchwartz (E := E), (F : E × ℝ → ℂ) =ᵐ[weinsteinMeasure α] φ} := by
    sorry
  ```
  *Present.* `MeasureTheory.Lp.dense_hasCompactSupport_contDiff` (Mathlib) for suitable measures
  on finite-dimensional spaces.
  *Route.* A compactly supported smooth function on the open half-space, extended evenly in
  $x_d$, lies in $\mathcal S_*$. The measure $\mu_\alpha$ restricted to the open set
  $E\times(0,\infty)$ has a continuous positive density, so the Mathlib density lemma applies
  after transport (or by a direct mollification on the open set). Membership in $L^p_\alpha$ is
  an integrability check of $(1+|x|^2)^{-q}x_d^{2\alpha+1}$.
  *Size.* S: a transport of an upstream density theorem.

* **16.3. Normalized Bessel function.** Let $\alpha>-\frac12$ (complex $\alpha$ with
  $\mathrm{Re}\,\alpha>-\frac12$ suffices for (i)–(ii)). (i)
  $\mathcal J_\alpha(z)=\Gamma(\alpha+1)\sum_k\frac{(-1)^k(z/2)^{2k}}{k!\Gamma(\alpha+k+1)}$ for
  all $z$,
  $=\Gamma(\alpha+1)(2/z)^\alpha J_\alpha(z)$ for $z$ in the slit plane, and
  $=\frac{2\Gamma(\alpha+1)}{\sqrt\pi\Gamma(\alpha+\frac12)}$
  $\int_0^1(1-t^2)^{\alpha-1/2}\cos(zt)\,dt$.
  (ii) $\mathcal J_\alpha$ is even and entire with $\mathcal J_\alpha(0)=1$. (iii) For real $x$ and
  complex $\zeta$, $|\mathcal J_\alpha(x\zeta)|\le e^{|\mathrm{Im}\,\zeta||x|}$ and
  $|\frac{d^k}{d\zeta^k}\mathcal J_\alpha(x\zeta)|\le|x|^ke^{|\mathrm{Im}\,\zeta||x|}$. (iv)
  $\sup_{x\in\mathbb R}|\mathcal J_\alpha(x\zeta)|\le1$ if and only if $\zeta\in\mathbb R$.
  *Lean shape.*
  ```lean
  theorem besselJNormalized_eq_integral_cos {α : ℂ} (hα : -1 / 2 < α.re) (z : ℂ) :
      besselJNormalized α z = 2 * Complex.Gamma (α + 1) /
        (Real.sqrt π * Complex.Gamma (α + 1 / 2)) *
          ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (α - 1 / 2) * Complex.cos (z * t) := by sorry

  theorem norm_iteratedDeriv_besselJNormalized_le {α : ℝ} (hα : -1 / 2 < α) (k : ℕ) (x : ℝ)
      (ζ : ℂ) :
      ‖iteratedDeriv k (fun w ↦ besselJNormalized α (x * w)) ζ‖ ≤
        |x| ^ k * Real.exp (|ζ.im| * |x|) := by sorry

  theorem forall_norm_besselJNormalized_le_one_iff {α : ℝ} (hα : -1 / 2 < α) (ζ : ℂ) :
      (∀ x : ℝ, ‖besselJNormalized α (x * ζ)‖ ≤ 1) ↔ ζ.im = 0 := by sorry
  ```
  *Present.* `Complex.analyticOnNhd_regularizedHGFun_zero`, `Complex.regularizedHGFun_zero`
  (Mathlib); `Complex.regularizedHGFunCoeff_zero_singleton`, `Complex.hasSum_regularizedHGFun`
  (TauCeti). lean-DLMF: `DLMF.Bessel.regularized0F1_eq_poisson_cos` is exactly the Poisson form
  divided by $\Gamma(\alpha+1)$ (proved, `-1/2 < ν.re`, all complex `z`, standard axioms; module
  closure has unrelated admissions).
  *Route.* (i)–(ii) by unfolding and porting DLMF. (iii): differentiate the Poisson integral
  under the integral sign; $|\cos(w)|\le e^{|\mathrm{Im}\,w|}$, $t^k\le1$, and the weight has
  total mass $1$ (TauCeti's `integral_Ioo_one_sub_sq_rpow`, positivity of
  $(1-t^2)^{\alpha-1/2}$ for real $\alpha$). (iv): the "if" direction is (iii) at $k=0$. For the
  converse, $\mathcal J_\alpha(iy)=\Gamma(\alpha+1)\sum(y/2)^{2k}/(k!\Gamma(\alpha+k+1))\to\infty$
  as
  $y\to\infty$ (termwise positivity); a general non-real $\zeta$ reduces to this by the Poisson
  integral, using
  $\mathrm{Re}\cos(x\zeta t)\ge\cosh(x\,\mathrm{Im}\,\zeta\,t)\cos(x\,\mathrm{Re}\,\zeta\,t)$
  along a subsequence, or by the large-argument asymptotics (lean-DLMF's `isBigO_besselJ_atTop`).
  *Size.* S: (i)–(iii) are short given the DLMF port; (iv) M-ish.

* **16.4. Weinstein kernel.** Let $\alpha>-\frac12$ and $\xi=(\xi',\xi_d)\in\mathbb C^d$. The
  function $u(x)=\Lambda_\alpha(x,\xi)=e^{-ix'\cdot\xi'}\mathcal J_\alpha(x_d\xi_d)$ (bilinear
  $x'\cdot\xi'$), defined for $x'\in\mathbb R^{d-1}$, $x_d\ge0$, is the unique $u$, $C^2$ on
  $\mathbb R^{d-1}\times[0,\infty)$, with $\partial^2_{x_k}u=-\xi_k^2u$ ($k<d$),
  $L_\alpha u=-\xi_d^2u$ on $x_d>0$, $u(0)=1$, $\partial_{x_d}u(0)=0$ and
  $\partial_{x_k}u(0)=-i\xi_k$.
  It satisfies $\Delta_\alpha u=-(\xi_1^2+\dots+\xi_d^2)u$,
  $\Lambda_\alpha(x,\xi)=\Lambda_\alpha(\xi,x)$,
  $\Lambda_\alpha(0,\xi)=1$, and $|\Lambda_\alpha(x,\xi)|\le1$ for real $x,\xi$.
  *Lean shape.*
  ```lean
  theorem SFIT.Hankel.deriv_deriv_besselJNormalized_add (α : ℝ) (lam : ℂ)
      {t : ℝ} (ht : 0 < t) :
      deriv (deriv fun s : ℝ ↦ besselJNormalized α (s * lam)) t +
          (2 * α + 1) / t * deriv (fun s : ℝ ↦ besselJNormalized α (s * lam)) t =
        -lam ^ 2 * besselJNormalized α (t * lam) := by sorry

  theorem eq_besselJNormalized_of_bessel_ode {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
      {u : ℝ → ℂ} (hu : ContDiffOn ℝ 2 u (Ici 0))
      (hode : ∀ t > 0, deriv (deriv u) t + (2 * α + 1) / t * deriv u t = -lam ^ 2 * u t)
      (h0 : u 0 = 1) (h1 : derivWithin u (Ici 0) 0 = 0) :
      ∀ t ≥ 0, u t = besselJNormalized α (t * lam) := by sorry
  ```
  The $d$-variable statement follows by separation of variables in $x'$.
  *Present.* `DLMF.Bessel.besselJ_ode` (proved) and the derivative formula
  `DLMF.Bessel.hasDerivAt_besselJ`; TauCeti's
  `Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re`.
  *Route.* The ODE is termwise on the series (simpler than going through $J_\alpha$ and the slit
  plane). Uniqueness: the difference $v$ solves $(t^{2\alpha+1}v')'=-\lambda^2t^{2\alpha+1}v$ with
  $v(0)=v'(0)=0$. Integrate twice to get a Volterra equation
  $v(t)=-\lambda^2\int_0^tK(t,s)v(s)ds$ with $0\le K(t,s)\le s\cdot C$ (using $2\alpha+1>0$), and
  apply Grönwall (`norm_le_gronwallBound_of_norm_deriv_right_le` or an integral form). The $x'$
  part is the constant-coefficient case, with uniqueness by the same argument.
  *Size.* M: the singular-ODE uniqueness via Volterra/Grönwall.

* **16.5. Weinstein transform.** Let $\alpha>-\frac12$ and $\varphi\in L^1_\alpha$. Then
  $\mathcal F_\alpha\varphi$ is continuous on $\mathbb R^{d-1}\times[0,\infty)$,
  $\|\mathcal F_\alpha\varphi\|_\infty\le\|\varphi\|_{L^1_\alpha}$, and
  $\int\mathcal F_\alpha\varphi\,\psi\,d\mu_\alpha=\int\varphi\,\mathcal F_\alpha\psi\,d\mu_\alpha$
  for
  $\varphi,\psi\in L^1_\alpha$, and $\mathcal F_\alpha\varphi(\xi)\to0$ as $|\xi|\to\infty$.
  *Lean shape.*
  ```lean
  theorem tendsto_weinsteinTransform_cocompact {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
      (hφ : Integrable φ (weinsteinMeasure α)) :
      Tendsto (weinsteinTransform α φ) (cocompact (E × ℝ) ⊓ 𝓟 {ξ | 0 ≤ ξ.2}) (𝓝 0) := by
    sorry
  ```
  *Present.* Riemann–Lebesgue `tendsto_integral_exp_inner_smul_cocompact` in $x'$ (Mathlib) and
  TauCeti's `TauCeti.eLpNorm_fourier_top_le`.
  *Route.* Continuity and the bound by dominated convergence with $|\Lambda_\alpha|\le1$
  (16.3(iii)).
  Multiplication formula by Fubini and the symmetry of the kernel. Riemann–Lebesgue: by density
  (16.1) reduce to $\varphi\in\mathcal S_*$, where 16.9 with $k=1$ gives
  $|\xi|^2|\mathcal F_\alpha\varphi|\le\|\Delta_\alpha\varphi\|_1$.
  *Size.* S: standard once 16.3 and 16.9 exist.

* **16.6. Inversion and Plancherel.** [Family: 16.6, 16.8] Let $\alpha>-\frac12$. (i) If
  $\varphi\in L^1_\alpha$ and $\mathcal F_\alpha\varphi\in L^1_\alpha$, then
  $\varphi(x)=\int\overline{\Lambda_\alpha(x,\xi)}\mathcal F_\alpha\varphi(\xi)d\mu_\alpha(\xi)$ for
  almost every $x$. (ii) $\mathcal F_\alpha$ maps $\mathcal S_*$ bijectively and bicontinuously onto
  itself, with $\mathcal F_\alpha^{-1}\varphi(\xi)=\mathcal F_\alpha\varphi(-\xi',\xi_d)$. (iii) For
  $\varphi,\psi\in\mathcal S_*$, $\int\varphi\bar\psi\,d\mu_\alpha=\int\mathcal F_\alpha\varphi\,
  \overline{\mathcal F_\alpha\psi}\,d\mu_\alpha$, and $\mathcal F_\alpha$ extends to a linear
  isometry equivalence of $L^2_\alpha$.
  *Lean shape.*
  ```lean
  theorem weinsteinTransform_inversion {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
      (hφ : Integrable φ (weinsteinMeasure α))
      (hFφ : Integrable (weinsteinTransform α φ) (weinsteinMeasure α)) :
      ∀ᵐ x ∂weinsteinMeasure α, φ x =
        ∫ ξ, conj (weinsteinKernel α x ((ξ.1, ξ.2) : E × ℂ)) * weinsteinTransform α φ ξ
          ∂weinsteinMeasure α := by sorry

  theorem exists_linearIsometryEquiv_eq_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) :
      ∃ U : Lp ℂ 2 (weinsteinMeasure (E := E) α) ≃ₗᵢ[ℂ] Lp ℂ 2 (weinsteinMeasure α),
        ∀ φ ∈ weinsteinSchwartz (E := E), ∀ hφ : MemLp φ 2 (weinsteinMeasure α),
          (U (hφ.toLp φ) : E × ℝ → ℂ) =ᵐ[weinsteinMeasure α] weinsteinTransform α φ := by
    sorry
  ```
  *Present.* Fourier inversion and Plancherel in $x'$ (Mathlib, after rescaling
  $\xi'\mapsto\xi'/2\pi$).
  No Hankel inversion in any library; the sibling versions are admitted.
  *Route.* Product structure: Fubini reduces (i) to Fourier inversion in $x'$ and normalized
  Hankel inversion in $x_d$ (section 10's 10.2 in the $\mathfrak j_\nu$ normalization of 10.14).
  Alternatively, derive inversion from the Gaussian 16.7 by the standard heat-kernel argument,
  which avoids 10.2 entirely: $\mathcal F_\alpha$ of the Weinstein heat kernel is a Gaussian,
  the approximate identity is built with the translation 16.10, and dominated convergence
  finishes. (ii): $\mathcal S_*$-stability from 16.9 and the even-extension identification of
  the $x_d$ part with a radial Fourier transform when $2\alpha+2$ is an integer; in general,
  from derivative bounds. (iii) follows from (i) and 16.5's multiplication formula, then density
  16.1.
  *Size.* L: the inversion theorem is the analytic core of the section (M given 10.2 and 10.4).

* **16.7. Gaussian.** For $t>0$ (more generally $\mathrm{Re}\,t>0$),
  $\mathcal F_\alpha[e^{-t|x|^2}](\xi)=(2t)^{-(\alpha+(d+1)/2)}e^{-|\xi|^2/(4t)}$.
  *Lean shape.*
  ```lean
  theorem weinsteinTransform_gaussian {α : ℝ} (hα : -1 / 2 < α) {t : ℝ} (ht : 0 < t)
      (ξ : E × ℝ) (hξ : 0 ≤ ξ.2) :
      weinsteinTransform α (fun x ↦ cexp (-(t * (‖x.1‖ ^ 2 + x.2 ^ 2)))) ξ =
        (2 * t) ^ (-(α + ((finrank ℝ E : ℝ) + 2) / 2)) *
          cexp (-((‖ξ.1‖ ^ 2 + ξ.2 ^ 2) / (4 * t))) := by sorry
  ```
  (here $d+1=$ `finrank ℝ E + 2`).
  *Present.* `fourier_gaussian_innerProductSpace` (Mathlib) for the $x'$ factor;
  `DLMF.Bessel.sonine_integral` (lean-DLMF, proved, own module closure free of `sorry`) is
  Weber's integral
  $\int_0^\infty J_\nu(at)e^{-p^2t^2}t^{\nu+1}dt=\frac{(a/2p^2)^\nu}{2p^2}e^{-a^2/4p^2}$.
  *Route.* Fubini over the product measure; the $x'$ factor by Mathlib after rescaling; the $x_d$
  factor by DLMF's Sonine/Weber integral with $\nu=\alpha$, $p=\sqrt t$, $a=\xi_d$ (and directly at
  $\xi_d=0$ by the Gamma integral).
  *Size.* S: one Fubini and two cited integrals.

* **16.9. Operational rule.** For $\varphi\in\mathcal S_*$ and $k\ge0$,
  $\mathcal F_\alpha[\Delta_\alpha^k\varphi](\xi)=(-1)^k|\xi|^{2k}\mathcal F_\alpha\varphi(\xi)$,
  and
  $\Delta_{\alpha,\xi}^k\mathcal F_\alpha\varphi=\mathcal F_\alpha[(-1)^k|x|^{2k}\varphi]$.
  *Lean shape.*
  ```lean
  theorem weinsteinTransform_weinsteinOperator {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
      (hφ : φ ∈ weinsteinSchwartz (E := E)) (ξ : E × ℝ) :
      weinsteinTransform α (weinsteinOperator α φ) ξ =
        -((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) * weinsteinTransform α φ ξ := by sorry
  ```
  *Present.* `SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol` (TauCeti) and the
  derivative rules of the Fourier transform (Mathlib) for the $x'$ part.
  *Route.* $k=1$ and iterate. In $x'$: integrate by parts (Schwartz). In $x_d$: $L_\alpha$ is
  symmetric for $x^{2\alpha+1}dx$; integrate by parts twice on $(0,\infty)$, where the boundary
  terms at $0$ vanish because $x^{2\alpha+1}\varphi'(x)\to0$ (evenness gives $\varphi'(0)=0$) and
  $x^{2\alpha+1}\to0$, and use the eigen-equation 16.4. The second identity: differentiate under
  the integral, using 16.3(iii) for domination.
  *Size.* S–M: two integrations by parts with a weight.

* **16.10. Weinstein translation and convolution.** [Family: 16.10, 16.11] Let $\alpha>-\frac12$,
  $x\in\mathbb R^d_+$. (i) $\tau_x$ is positive, $\tau_x1=1$, and
  $\|\tau_x\varphi\|_{L^p_\alpha}\le\|\varphi\|_{L^p_\alpha}$ for $1\le p\le\infty$. (ii) Product
  formula: $\mathcal J_\alpha(x_d\lambda)\mathcal J_\alpha(y_d\lambda)$
  $=\frac{\Gamma(\alpha+1)}{\sqrt\pi\Gamma(\alpha+\frac12)}
  \int_0^\pi\mathcal
  J_\alpha(\lambda\sqrt{x_d^2+y_d^2+2x_dy_d\cos\vartheta})\sin^{2\alpha}\vartheta\,d\vartheta$,
  hence $\tau_x\Lambda_\alpha(\cdot,\xi)(y)=\Lambda_\alpha(x,\xi)\Lambda_\alpha(y,\xi)$, and for
  $\varphi\in L^1_\alpha$,
  $\mathcal F_\alpha(\tau_x\varphi)(\xi)$
  $=e^{ix'\cdot\xi'}\mathcal J_\alpha(x_d\xi_d)\mathcal F_\alpha\varphi(\xi)$.
  (iii) For $\varphi,\psi\in L^1_\alpha$, $\varphi*_\alpha\psi\in L^1_\alpha$,
  $\mathcal F_\alpha(\varphi*_\alpha\psi)=\mathcal F_\alpha\varphi\,\mathcal F_\alpha\psi$, and
  Young's
  inequality $\|\varphi*_\alpha\psi\|_r\le\|\varphi\|_p\|\psi\|_q$ for $1/p+1/q-1/r=1$.
  *Lean shape.*
  ```lean
  theorem besselJNormalized_mul_besselJNormalized {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
      (s t : ℝ) :
      besselJNormalized α (s * lam) * besselJNormalized α (t * lam) =
        Complex.Gamma (α + 1) / (Real.sqrt π * Complex.Gamma (α + 1 / 2)) *
          ∫ θ in (0 : ℝ)..π, besselJNormalized α
            (Real.sqrt (s ^ 2 + t ^ 2 + 2 * s * t * Real.cos θ) * lam) *
              (Real.sin θ : ℂ) ^ (2 * α) := by sorry

  theorem eLpNorm_weinsteinConvolution_le {α : ℝ} (hα : -1 / 2 < α) {p q r : ℝ≥0∞}
      (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) {φ ψ : E × ℝ → ℂ}
      (hφ : MemLp φ p (weinsteinMeasure α)) (hψ : MemLp ψ q (weinsteinMeasure α)) :
      eLpNorm (weinsteinConvolution α φ ψ) r (weinsteinMeasure α) ≤
        eLpNorm φ p (weinsteinMeasure α) * eLpNorm ψ q (weinsteinMeasure α) := by sorry
  ```
  *Present.* TauCeti's Young inequality for group convolutions
  (`MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq`) is a model only (the $x_d$ part is a
  hypergroup convolution). lean-DLMF: Gegenbauer's addition theorem `DLMF.Bessel.besselJ_addition`
  (proved, for `0 < ν.re`), Sonine's angular integral `DLMF.Bessel.besselJ_sonine_angular`
  (proved), and the product integral `DLMF.Bessel.besselJ_mul_besselJ_eq_integral` (DLMF 10.9.26).
  *Route.* (ii): expand both sides in the ${}_0F_1$ series and integrate termwise in $\vartheta$
  against $\sin^{2\alpha}$ (Beta integrals), as in DLMF's `BesselGegenbauerSeries.hasSum_product`.
  This covers all $\alpha>-\frac12$, where Gegenbauer's theorem needs $\alpha>0$. (i): positivity
  and $\tau_x1=1$ are the Beta normalization (TauCeti's real Beta integrals). The $L^p$ bound
  follows from symmetry
  $\int\tau_x\varphi\,\psi\,d\mu_\alpha=\int\varphi\,\tau_x\psi\,d\mu_\alpha$ (a
  change of variables in $(y_d,\vartheta)$, the hard computation) and Riesz–Thorin or Jensen.
  (iii): Fubini with (i)–(ii), and Young via the standard interpolation-free proof (Hölder with
  three exponents and the symmetry). This is section 10's 10.14 in the $x_d$ variable, so share
  the proof.
  *Size.* M: the symmetry of the translation kernel is the substantial step; shared with 10.14.

**Not selected.** 16.2 (a definition; its content enters 16.4 and 16.9); 16.8 (in family 16.6);
16.11 (in family 16.10).

## Build plan

The build orders below were drawn up section group by section group. They name the foundational
definitions and lemmas, the order in which to build them, the entries each unlocks, and the
recommended first targets of the group.

### Build plan for sections 1–3
Foundations for sections 1–3 (Fourier transform on L¹, Schwartz space, L², Lᵖ,
tempered distributions, Poisson summation). All definitions build on Mathlib's `𝓕`, which
already has the synopsis's normalization; nothing here redefines an upstream object.

#### Build order

1. **L¹ core** (`SFIT/Fourier/L1.lean`): `SFIT.uniformContinuous_fourier`,
   `SFIT.fourierL1ToC0` (codomain restriction of `Real.Lp.fourierTransformCLM`),
   `SFIT.ae_fourierInv_fourier_eq`, `SFIT.ae_eq_zero_of_fourier_eq_zero` (port and generalize
   DLMFMathlib `L1Inversion`, `L1Uniqueness`). Unlocks 1.2, 1.9 and the uniqueness steps of
   1.13(b), 2.7(b), 2.12(c).
2. **Dirichlet–Jordan** (`SFIT/Fourier/DirichletJordan.lean`): port of DLMFMathlib
   `Real.tendsto_integral_mul_sin_div_of_boundedVariationOn`, composed with TauCeti's sinc
   formula. Unlocks 1.10, 1.12(b) ($J_0$ inversion), 2.12(b).
3. **Bessel kernels** (`SFIT/SpecialFunctions/Bessel.lean`): `SFIT.besselI`, `SFIT.besselK`
   ported from `DLMF.Bessel` (complex order, Mathlib `regularizedHGFun`), bridge to TauCeti
   `Real.besselI`; ports of the proved integrals `besselJ_eq_poisson_integral`,
   `besselJ_sonine_angular`, `besselK_ofReal_eq_integral_schlafli`. Unlocks 1.12, 1.14 and the
   later Hankel and Kontorovich–Lebedev sections.
4. **Radial transform** (`SFIT/Fourier/Radial.lean`): port of
   `SFVK.MotionGroups.fourier_radial` (proved), generalized to `V`. With 3, unlocks 1.12(a).
5. **Elementary pairs** (`SFIT/Fourier/Pairs.lean`): `SFIT.poissonKernel`, indicator,
   triangle, sech pairs. Uses 1. Unlocks 1.13, 3.15 (not selected, corollary).
6. **Cosine and sine transforms** (`SFIT/Fourier/CosineSine.lean`): `SFIT.evenExtension`,
   `SFIT.oddExtension`, `SFIT.fourierCos`, `SFIT.fourierSin`, the unconditional bridges
   `fourierCos f = 𝓕 (evenExtension f)`, `fourierSin f = I • 𝓕 (oddExtension f)`, and the
   rescaling bridge to `DLMF.AlgebraicAnalytic.fourierCosTransform`. Uses 1, 2. Unlocks 2.12,
   2.14, 2.15; with 7, 2.13.
7. **L² identities** (`SFIT/Fourier/L2.lean`): truncation limit, $\mathcal F^{-1}f=\hat
   f(-\cdot)$, $\mathcal F^2=$ reflection, $\int f\hat g=\int\hat fg$ on `Lp E 2`. Unlocks 2.1,
   2.13 (`SFIT.fourierCosL2`, `SFIT.fourierSinL2`), 2.9.
8. **Lᵖ transform** (`SFIT/Fourier/Lp.lean`): `SFIT.fourierLp` by `LinearMap.extendOfNorm`.
   Unlocks 2.3(a), 3.1's remaining claim.
9. **Exponential type** (`SFIT/Analysis/ExponentialType.lean`): `SFIT.HasExponentialTypeLE`
   with its iff lemma. Unlocks 2.8, 3.9.
10. **Tempered-distribution toolkit** (`SFIT/Distribution/Operations.lean`):
    `SFIT.TemperedDistribution.translate`, `reflect`, `dilate` (TauCeti `compCLM`),
    `SFIT.SchwartzMap.dilateCLM`, `SFIT.weightedToTemperedDistribution` (by
    `SchwartzMap.mkCLMtoNormedSpace`), `SFIT.TemperedDistribution.convSchwartz` with its
    temperate-growth lemma. Unlocks 3.2, 3.3, then 3.4–3.8, 3.10.
11. **Named distributions** (`SFIT/Distribution/Special.lean`): `SFIT.IsHomogeneous`,
    `SFIT.rieszDistribution`, `SFIT.principalValueInv`, `SFIT.diracComb`. Uses 10. Unlocks
    3.5–3.7, 3.11(c).

#### Recommended first targets

1. **1.10 Dirichlet–Jordan** (S). A port of a proved DLMFMathlib theorem plus one rewriting
   by TauCeti's sinc formula; it closes a classical theorem missing from both libraries and
   feeds 1.12(b) and 2.12.
2. **1.9(a),(b) almost-everywhere inversion and L¹ uniqueness on V** (S). Both are short
   given TauCeti's `MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq` or DLMFMathlib's proved
   lemmas; uniqueness is used by every later pair whose proof goes through a convolution or a
   transform identity. Add (c), the positive-transform criterion, in the same file.
3. **2.12 family: cosine and sine transforms** (S). Definitions with junk values that match
   `𝓕` of the extensions make every L¹ statement a transport from section 1; lean-DLMF's
   proved inversion and pairs (2.15) then port by a rescaling lemma. Unblocks the cosine and
   sine material of later sections.
4. **1.11 radial formula, then 1.12(a) Bochner–Riesz** (S, then M). Port
   `SFVK.MotionGroups.fourier_radial` (axiom-clean) and combine it with lean-DLMF's proved
   Sonine integral `DLMF.Bessel.besselJ_sonine_angular`; this gives the ball and
   Bochner–Riesz transforms in every dimension with complex exponent, and establishes the
   Bessel-function interface the Hankel section will reuse.
5. **3.10 Bernstein smoothness** (S). One convolution argument on top of TauCeti's
   multiplier and Bernstein lemmas; it completes an item that is otherwise fully present.

### Build plan for sections 4–5
Ambient: `namespace SFIT`, `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]`.
Proposed files under `SFIT/Laplace/`. Build in this order; later items depend on earlier ones.

1. **F1. Definitions and basic API** (`SFIT/Laplace/Basic.lean`). `HasLaplace f s F`
   (locally integrable on `Ici 0` and `∫ t in 0..T, cexp (-(s * t)) • f t → F`),
   `LaplaceConvergent`, `laplace` (junk `0` off convergence), `LaplaceIntegrable`
   (`IntegrableOn (fun t ↦ cexp (-(s * t)) • f t) (Ioi 0)`). API: uniqueness of the limit,
   `HasLaplace.laplace_eq`, `laplace_of_not_convergent`, `laplace_congr_ae`, `add`/`smul`/`neg`,
   `LaplaceIntegrable.hasLaplace` and `LaplaceIntegrable.laplace_eq_integral` (Mathlib
   `intervalIntegral_tendsto_integral_Ioi`), `LaplaceIntegrable.of_re_le` with the norm bound.
   Unlocks: everything; alone it already suffices for 4.8 and the pair family 5.11.
2. **F2. Bridges** (`SFIT/Laplace/Bridges.lean`). For real `f ≥ 0`:
   `laplace = ProbabilityTheory.complexMGF (fun t ↦ -t) μ_f`,
   `LaplaceIntegrable f x ↔ x ∈ integrableExpSet (fun t ↦ -t) μ_f`, and
   `laplace (ofReal ∘ f) x = TauCeti.laplaceTransform (μ_f.map Real.toNNReal) x`, with
   `μ_f = (volume.restrict (Ioi 0)).withDensity (ENNReal.ofReal ∘ f)`; `laplace = mellin` of
   `(Ioc 0 1).indicator (f ∘ (-Real.log ·))` under integrability. Porting note (not an import):
   agreement with `DLMF.AlgebraicAnalytic.laplaceTransform` under `LaplaceIntegrable`.
   Unlocks: 4.5 alternative, 5.8 corollaries, Mathlib/TauCeti measure results.
3. **F3. Truncations are entire, with derivatives**: E-valued generalization of TauCeti
   `differentiable_intervalIntegral_mul_cexp_neg_mul`, and
   `iteratedDeriv n (fun s ↦ ∫ t in 0..T, cexp (-(s * t)) • f t) = ∫ t in 0..T, (-t)^n • …`.
   Unlocks: 4.4, 4.5, 4.14, 4.15.
4. **F4. Primitive representation** (the core of 4.1): for `LaplaceConvergent f s₀` and
   `s₀.re < s.re`, `φ t = ∫ τ in 0..t, cexp (-(s₀ * τ)) • f τ` is bounded and continuous and
   `HasLaplace f s ((s - s₀) • laplace φ (s - s₀))`, with `LaplaceIntegrable φ (s - s₀)`; plus the
   locally uniform convergence of truncations on `{s | s₀.re < s.re}` (proved by Fubini on the
   triangle; Mathlib's absolutely-continuous integration by parts is real-valued only).
   Unlocks: 4.1–4.7, 4.9, 4.10(iii), 4.12(iv), 4.15, 5.1, 5.4.
5. **F5. Abscissae** `abscissaOfConv`, `abscissaOfAbsConv : EReal` with the
   order API of TauCeti's `LSeries.abscissaOfConv` (`…_le_of_forall_lt`,
   `LaplaceConvergent.abscissaOfConv_le`, convergence above / divergence below), and
   `expGrowthBound : (ℝ → E) → EReal`. Unlocks: statements of 4.1–4.5, 4.7, 4.14.
6. **F6. Sector filters and the Abelian kernel lemma.** Port `sectorAtTop δ` from lean-DLMF
   (`DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`, proved) as `SFIT.sectorAtTop`, add
   `SFIT.sectorNhdsZero δ`. Kernel lemma: for `φ` bounded measurable on `[0, ∞)` with
   `φ → L` at `0+` (resp. at `∞`), `z • ∫ t in Ioi 0, cexp (-(z * t)) • φ t → L` as `z → ∞`
   (resp. `z → 0`) in the sector. Unlocks: 4.6, 5.1 family, 5.4.
7. **F7. Two-sided transform** `TwoSidedLaplaceConvergent`, `twoSidedLaplace`, and the Fourier
   identity `twoSidedLaplace f (x + 2πξ I) = 𝓕 (e^{-x·} • f) ξ` under integrability.
   Unlocks: 4.11 family (with 4.16), 4.12 family.
8. **F8. Convolution** via Mathlib `posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)`: the
   absolutely convergent product rule from `integral_posConvolution`; bridge to lean-DLMF
   `laplaceConvolution`. Unlocks: 4.10, 5.13 ($J_0*J_0$), 5.15 ($\psi_a*\psi_b$).

Dependency sketch: F1 → (F2, F3, F5) → F4 → (F6, F7, F8). Uniqueness (4.7) should follow F4
early, since 4.10(iv), 4.14 and 5.13–5.15 use it.

#### Recommended first targets

1. **F1 + F4 + F5 with family 4.1 (4.1, 4.2)**, size M. Unblocked; everything else in both
   sections rests on the predicate API and the primitive representation. Fixes the design
   (improper limit with explicit predicates, EReal abscissae) before anything is ported.
2. **4.8 linear substitutions**, size S. Needs only F1; the `iff` forms are used by 4.9, 4.14,
   5.1, 5.10. Lean-DLMF's `laplaceTransform_sub` and `laplaceTransform_heaviside_shift` show the
   Bochner versions; the improper-limit versions are change of variables plus `Tendsto.comp`.
3. **Family 5.11 (5.11, 5.12, 5.16) elementary pairs**, size S–M. Needs only F1's
   `LaplaceIntegrable.hasLaplace`; inputs are TauCeti's complex-rate Gamma integral and the
   proved lean-DLMF `LaplaceTable` (sin/cos/sinh/cosh with the synopsis regions). Logarithmic
   pairs are the one real step (differentiate in $\nu$). Gives immediate test cases for all API.
4. **Family 4.11 (4.11, 4.16) two-sided transform, Fourier form and Parseval**, size S. Needs F1,
   F7; Parseval is TauCeti's `MeasureTheory.Integrable.eLpNorm_fourier_two_eq` on $e^{-xt}f$.
   Opens the inversion family 4.12, whose jump-point case then ports lean-DLMF's proved
   Dirichlet–Jordan theorem.
5. **4.4 holomorphy and $F^{(n)}=\mathcal L[(-t)^nf]$ on $\mathrm{Re}\,s>\sigma_c$**, size M.
   Needs F3, F4; Mathlib's `TendstoLocallyUniformlyOn.differentiableOn` and `.deriv` do the
   analysis once the locally uniform tail estimate is in place. Prerequisite for 4.5, 4.7,
   4.15 and the identity-theorem extensions of the Bessel and heat-kernel pairs. Close
   runner-up: family 5.1 (Watson's lemma), a port of lean-DLMF's proved sector Watson lemma plus
   the tail reduction via F4.

### Build plan for sections 6–7
Proposed names are in namespace `SFIT`. "Port" means copying a proved lean-DLMF,
DLMFMathlib or lean-codes declaration with its proof, pruning imports so that the closure
avoids the admitted modules `DLMF.Hypergeometric.Asymptotics`,
`DLMF.IncompleteGamma.UniformAsymptotics`, `DLMF.IncompleteGamma.UniformCoefficients`,
`DLMF.OrthogonalPolynomials.Topics` and `DLMF.Gamma.Integrals.BarnesSummations`.

#### Build order

1. Weighted spaces (`SFIT/Mellin/Basic.lean`).
   - `mellinWeightedENorm c f`, `mellinConvergent_iff_mellinWeightedENorm_lt_top`.
   - `norm_mellin_le_mellinWeightedENorm` ($|\mathcal Mf(c+i\tau)|\le\|f\|_{X_c}$).
   - `mellinConvergent_of_le_of_le` (convexity: $f\in X_a\cap X_b\Rightarrow f\in X_\sigma$
     for $a\le\sigma\le b$).
   - Logarithmic-coordinate bridge: `integral_norm_exp_smul_eq_mellinWeighted`
     (the isometry $X_c\to L^1(\mathbb R)$, from TauCeti's
     `mellinConvergent_iff_integrable_exp_smul`, `mellin_eq_integral_exp_smul`).
   Unlocks: 6.1, 6.2 (not selected, routine) and every later entry.
2. Strip analysis (`SFIT/Mellin/Analytic.lean`): port `differentiableOn_mellin`;
   `iteratedDeriv_mellin` (log rule); `tendstoUniformlyOn_mellin_vertical`; sectorial decay.
   Unlocks: 6.3, 6.6 (v), 7.10, 7.12.
3. Inversion and uniqueness (`SFIT/Mellin/Inversion.lean`): a.e. Fourier inversion for
   $g,\hat g\in L^1(\mathbb R)$ (new; Gaussian approximate identity); port
   `ae_eq_zero_of_mellin_vertical_eq_zero`, `tendsto_mellin_inversion_pv`, lean-codes
   `integral_vertical_eq_of_tendstoUniformlyOn` and `mellin_mellinInv_eq`;
   `hasMellin_mellinInv` (transform-side theorem). Unlocks: 6.6, 6.8, 7.10, 7.13.
4. Convolution and Parseval (`SFIT/Mellin/Convolution.lean`): `mellinConvolution` with bridges
   to TauCeti's `hasMellin_integral_mul_div`; port `integral_mul_eq_mellin_parseval`,
   `integral_mul_comp_mul_eq_mellin`. Unlocks: 6.8, 6.11, 7.10, 7.15.
5. Operational calculus (`SFIT/Mellin/Operational.lean`): `mellinDeriv`, `MemMellinSobolev`,
   integration by parts with `AbsolutelyContinuousOnInterval`, the $L^1$ interpolation
   inequality. Unlocks: 6.4, 6.16.
6. $L^2$ theory (`SFIT/Mellin/L2.lean`): `mellinL2Measure`, the change-of-variables
   isometry onto $L^2(\mathbb R)$, `mellinL2` from `Lp.fourierTransformₗᵢ`. Unlocks: 6.10,
   6.11 (ii), 6.16 (ii).
7. Vertical residues and Gamma estimates (`SFIT/MellinBarnes/Residues.lean`,
   `SFIT/Gamma/Sector.lean`): port `mellinInv_eq_sum_residue_add(_of_iSup_norm)` and
   `MellinBarnesSeries`; `residue_cpow_neg_mul_eq` (residue = $x^{-p}$ times a polynomial
   in $\log x$); shifted Stirling on sectors, the constants `gammaKappa`, `gammaH`,
   `gammaTheta`, `gammaLogA₀`; vertical exponential bound for gamma products.
   Unlocks: 7.1, 7.2, 7.3, 7.7, 7.13, 7.14, 7.15.
8. Contours and special functions (`SFIT/MellinBarnes/Contour.lean`, ...): port
   `Complex.BarnesContour` and `nonempty_barnesContour`; `besselK`;
   `regularizedGaussHypergeometric`, `kummerU`; `MeijerGParameters`, `meijerGKernel`,
   `meijerGLog`, `meijerG`; new `FoxHParameters`, `foxHKernel`, `foxHLog`. Unlocks: 6.12
   (Bessel pairs), 7.3 (iv), 7.5, 7.7, 7.9, 7.10.
9. Continuation (`SFIT/Mellin/Continuation.lean`): port `mellinContinuationAtZero/AtTop`
   and residues, add log terms; `IsMellinContinuation f b G`. Unlocks: 7.12, 7.14, 7.15.
10. Zeta growth on vertical strips (functional equation + 7.1 + Phragmén–Lindelöf).
   Unlocks: 7.14.
11. Poisson summation for $W^{1,1}(\mathbb R)$ and Shannon sampling (shared with section 3).
   Unlocks: 6.16.

#### First formalization targets

1. 6.15 Ramanujan's master theorem (S). Complete sorry-free proof in lean-codes
   `ToMathlib.Analysis.SpecialFunctions.RamanujanMaster`; only Mathlib dependencies; the
   sector extension is one dominated-differentiation lemma. High visibility, quick.
2. 6.8 family, Parseval and convolution inversion (S). Ports of clean DLMFMathlib/DLMF
   proofs on top of TauCeti's convolution theorem; needed by 6.11, 7.10, 7.15. Blocked only
   by the a.e. inversion lemma of 6.6 for the second claim of (i); (iii)–(v) are unblocked.
3. 6.3 strip holomorphy, derivatives and uniform Riemann–Lebesgue (M, mostly S). Base for
   the transform-side inversion theorem and every continuation argument.
4. 7.3 basic Mellin–Barnes integrals for complex $z$ (S). One continuation lemma used four
   times over existing real-$z$ results; first Mellin–Barnes content in the library.
5. 7.5 Barnes' first lemma on a straight line (S), then on `BarnesContour` (M). The
   straight-line form is a direct port (`mellin_barnes_four`, clean, 35 modules); the
   contour port establishes the infrastructure used by 7.7 and 7.9.

### Build plan for sections 8–9
Sign and normalization summary. SFIT $Hf(x)=\frac1\pi\mathrm{p.v.}\int f(y)/(x-y)\,dy$ equals
TauCeti's `TauCeti.rieszTransform F (1 : ℝ)` on $L^2$ (symbol $-i\,\mathrm{sgn}\,\xi$, kernel
$1/(\pi z)$), and equals **minus** lean-DLMF's `DLMF.AlgebraicAnalytic.hilbertTransform`
(kernel $1/(\pi(t-x))$). `DLMF.AlgebraicAnalytic.pichoridesConstant` has the synopsis
normalization (operator-norm constant; the DLMF theorem is stated for $p$-th powers with
$A_p^p$). DLMF's Stieltjes transform and jump formula agree with SFIT's $\rho=1$ normalization.

#### Build order

1. **Principal value on the line** (`SFIT/Hilbert/Basic.lean`).
   `SFIT.hilbertTruncated`, `SFIT.HasHilbertTransformAt`, `SFIT.hilbertTransform` (junk `0`),
   `_def`/intro/elim lemmas (`HasHilbertTransformAt.hilbertTransform_eq`,
   `hilbertTransform_eq_zero_of_not_exists`), linearity at points of existence,
   `integrableOn_div_sub_of_memLp` (port of DLMFMathlib `integrableOn_Ioi_div_of_memLp`), the
   symmetric-difference form (port of `hilbertTruncated_eq_integral_Ioi`), and the bridge
   lemmas `hilbertTruncated_eq_neg_dlmf`, `HasHilbertTransformAt.iff_dlmf` (stated, not
   imported, unless lean-DLMF becomes a dependency). Unlocks 8.1, 8.9 (pointwise rules), 8.15,
   8.16, 9.3(a), 9.12 (values).
2. **Bridge to the $L^2$ multiplier** (`SFIT/Hilbert/L2.lean`). Port of
   `Transforms/HilbertL2` + `DLMFMathlib.Analysis.Fourier.HilbertRiesz` +
   `DLMFMathlib.Analysis.Integral.HilbertAbel`: `hilbertTransform_ae_eq_rieszTransform`
   (8.3(a)), first for $\mathbb C$, then for complex Hilbert spaces $F$. Unlocks all $L^2$ algebra
   (8.3, 8.8, 8.11 Bedrosian, 8.13) via TauCeti.
3. **A.e. existence on $L^p$** (`SFIT/Hilbert/AE.lean`). Port of `Transforms/HilbertMaximal`
   and `ae_tendsto_hilbertTruncated`: `ae_hasHilbertTransformAt` (8.2 first claim). Unlocks every
   a.e. statement and the finite Hilbert transform's existence (9.12).
4. **Poisson kernels** (`SFIT/Hilbert/Poisson.lean`). `SFIT.conjugatePoissonKernel`, bridge to
   `ProbabilityTheory.cauchyPDFReal`, port of `ae_tendsto_conjugatePoisson_hilbertTransform`.
   Unlocks 8.7, the boundary-value half of 8.8, 9.16.
5. **$L^p$ theory** (`SFIT/Hilbert/Lp.lean`). `SFIT.pichoridesConstant`, port of
   `hilbertTransform_lp_bound` (and of `DLMFMathlib.Analysis.Fourier.Pichorides`, which is
   large), `memLp_hilbertTransform`, `eLpNorm_hilbertTransform_le`, `SFIT.hilbertLp` with
   `‖hilbertLp p‖ ≤ pichoridesConstant p`; pairing identities and $H^2=-I$ on $L^p$ (8.3(b)).
   Unlocks 8.4 (except sharpness), 8.11 Tricomi, 9.12 boundedness, 9.14, 9.15.
6. **Stieltjes transform** (`SFIT/Stieltjes/Basic.lean`). `SFIT.HasStieltjesTransform`,
   `SFIT.stieltjesTransform` (improper, junk `0`), `stieltjesTransform_eq_integral`,
   `SFIT.stieltjesTransformMeasure`, bridges to `DLMF.AlgebraicAnalytic.stieltjesTransform`
   and `TauCeti.stieltjesExtension`. Then 9.1 (convergence/holomorphy by Abel summation).
   Unlocks 9.2–9.10.
7. **Finite Hilbert transform** (`SFIT/Stieltjes/FiniteHilbert.lean`).
   `SFIT.finiteHilbertTransform`, Glauert's principal-value integral
   $\frac1\pi\mathrm{p.v.}\int_0^\pi\frac{\cos n\theta}{\cos\phi-\cos\theta}d\theta
   =-\frac{\sin n\phi}{\sin\phi}$, `DLMF.Legendre.legendrePolynomial` (lean-DLMF). Unlocks
   9.12, 9.13, 9.15.
8. **Special-function layer** (shared with other sections): Struve $\mathbf H_\nu$, $Y_\nu$,
   $\mathrm{Ei}$, ${}_1F_1$, ported from lean-DLMF with their Poisson integral representations.
   Unlocks 8.16.

Later, independent: Hardy space of the upper half-plane and half-plane Paley–Wiener (8.8),
Cotlar's inequality and the maximal Hilbert transform (8.2, 8.5), sharpness of $A_p$ (8.4),
circle transference (8.14), Lerch's theorem (9.4, shared with section 4).

#### Recommended first targets

1. **8.3(a) bridge, principal value = `TauCeti.rieszTransform F 1` a.e. on $L^2$** (M). Highest
   leverage: it connects the SFIT principal value to all of TauCeti's $L^2$ theory, and the
   $\mathbb C$-valued proof already exists in lean-DLMF (proved), so the work is a port with a
   sign flip plus the generalization to Hilbert-space values.
2. **8.1 + 8.2(a.e.) port: definitions, Schwartz/Hölder pointwise existence, a.e. existence on
   $L^p$** (M). Builds the foundation every other entry uses; mostly a port of proved DLMF code.
3. **8.15 elementary pairs** (S–M). Unblocked once (1) of the build order exists; direct
   computations; they also serve as test cases for the definitions (the indicator pair inside
   the interval, sinc, $(x+i\alpha)^{-1}$), and give $\mathcal T[1]$ for 9.12.
4. **9.12/9.13 finite Hilbert values and Chebyshev relations via Glauert's integral** (M).
   One principal-value computation yields all the Chebyshev identities; Mathlib's
   `Polynomial.Chebyshev.T_real_cos`/`U_real_cos` do the rest. Unblocked after step 1.
5. **9.1 + 9.10 for $S_\rho$: convergence/holomorphy on the slit plane and the power and
   exponential pairs** (M, S–M). Defines the generalized transform with the improper integral,
   ports the proved DLMF $\rho=1$ results, and gives exact pairs through the identity theorem.

The 8.4 Pichorides upper bound is tempting (proved in lean-DLMF) but the port of
`DLMFMathlib.Analysis.Fourier.Pichorides` and its subfiles is large; schedule it after targets
1–2, which it depends on.

### Build plan for sections 10–12
#### The foundation decision

Sections 10–12 need four layers that neither Mathlib nor TauCeti supplies: analytic facts
about `J_ν` (derivative, ODE, bounds, large-argument asymptotics), the Macdonald function
`K_ν` at imaginary order, Legendre and conical functions on `(1,∞)` and `(-1,1)`, and the
classical Bessel integrals. lean-DLMF proves almost all of the first, second and fourth layers
and the definitions and several integrals of the third (status checked by `#print axioms`
on 2026-12-11; see [Bessel and Legendre foundations for sections
10–12](#bessel-and-legendre-foundations-for-sections-1012)).

lean-DLMF is a dependency of lean-SFIT (decided 2026-12-11; see [AGENTS.md](AGENTS.md)).
Its special functions are therefore used directly, in DLMF normalization, rather than
redefined: the index kernel is `DLMF.Bessel.besselK` at order `τ * I`, the conical function
is lean-DLMF's `legendreP` at degree `-1/2 + τ * I` (with `conicalP` for the Ferrers range),
and the `J_ν` calculus is lean-DLMF's on top of Mathlib's `Complex.besselJ`. Where the
definition lists below propose an SFIT kernel (`SFIT.besselKIndex`, `SFIT.conicalP`,
`SFIT.olevskiiKernel`), read it as a real-variable abbreviation of the lean-DLMF function,
or omit it; the integral representations it was to be defined by
(`∫ e^{-x cosh u} cos(τu) du`, TauCeti's `Complex.eulerIntegral`) become theorems, most of
them already proved in lean-DLMF. The transforms themselves (`hankelTransform`,
`kontorovichLebedev`, `mehlerFock`, `olevskii`) are SFIT definitions. lean-DLMF's
`mehlerFockTransform` and `mehlerFockInverse` have no theorems; use them, through a conversion
lemma, only if their normalization matches the synopsis.

Import closures of most lean-DLMF Bessel and Legendre modules contain admitted leaves
(`DLMF.Hypergeometric.Asymptotics`, `DLMF.OrthogonalPolynomials.Topics`,
`DLMF.IncompleteGamma.Uniform*`), so every lean-DLMF declaration used in a completed proof
must pass a `#print axioms` check; the ones named in this file as proved pass. The entries
that need lean-DLMF's Legendre theory (12.1 second display, 12.6(b)(c)(e), 12.8 connection
formula, 10.8 Ferrers form) are no longer deferred.

#### Definitions (build order)

1. `SFIT.radialMeasure`, `SFIT.powerMeasure c` (withDensity on `Ioi 0`). No dependencies.
2. `SFIT.hankelTransform ν f k` (Mathlib `besselJ`), `SFIT.finiteHankelTransform ν a f k`.
3. `SFIT.besselKIndex τ x`, `SFIT.besselKReal a τ x`, `SFIT.besselKImag a τ x` (plain integrals),
   `SFIT.kontorovichLebedev f τ`.
4. `SFIT.conicalP τ x := Complex.eulerIntegral (1/2 - τ I) (1/2 + τ I) 1 ((1 - x)/2)`,
   `SFIT.conicalPOrder m τ x` (Mehler-form integral), `SFIT.mehlerFock`, `SFIT.mehlerFockOrder`,
   `SFIT.olevskiiKernel a τ y := Γ(2a) · Complex.eulerIntegral (a + τ I) (a - τ I) (2a) (-y)`,
   `SFIT.olevskii`.
5. Weighted target measures `SFIT.kontorovichLebedevWeight`, `SFIT.mehlerFockWeight`,
   `SFIT.olevskiiWeight a`, `SFIT.lebedevSkalskayaWeight`, and the `L²` operators
   `hankelTransformL2`, `kontorovichLebedevL2`, `mehlerFockL2`, `olevskiiL2`,
   `lebedevSkalskayaReL2` (extension by continuity; built only when the isometry on a dense
   class is available).
6. `SFIT.besselJNormalized`, `SFIT.hankelMeasure`, `SFIT.hankelTriangleKernel`,
   `SFIT.hankelConvolution` (10.14 only).

#### Foundational lemmas (build order, with the gaps they unlock)

- **F1. `J_ν` calculus.** `hasDerivAt_besselJ`, `(xJ_ν')' = (ν²/x - x)J_ν`, `J_ν(x) = O(x^ν)` at
  `0+`, `J_ν'(x) = O(x^{ν-1})`. Source lean-DLMF `hasDerivAt_besselJ`, `two_deriv_besselJ`,
  `besselJ_ode`. Unlocks 10.5–10.6, 10.15 (operator identity).
- **F2. `J_ν` real-axis bounds.** `x^{1/2}|J_ν(x)| ≤ A_ν` for `ν ≥ -1/2`, and DLMF 10.7.8. Source
  `exists_norm_besselJ_mul_bounds`, `isBigO_besselJ_atTop`, `besselJ_sub_cos_isBigO`. Unlocks
  10.1, then 10.2, 10.3, 10.8(c).
- **F3. `besselKIndex` basics.** Bridge to `DLMF.Bessel.besselK (τ I) x`; evenness; `C^∞` in
  `(τ, x)` with derivative bounds by `∫ u^k e^{-x cosh u} du`; the ODE; the bound
  `|K_{iτ}(x)| ≤ K_0(x)`. Source `besselK_eq_integral_cosh`, `hasDerivAt_besselKMoment`,
  `norm_cosh_pow_mul_besselKKernel_le`. Unlocks 11.1, 11.2, 11.11.
- **F4. Contour shift and index decay.** `|K_{iτ}(x)| ≤ e^{-δ|τ|}K_0(x cos δ)`, `0 ≤ δ < π/2`,
  and the large-`τ` bound `O(τ^{-1/2} e^{-πτ/2})` locally uniformly in `x`. Unlocks 11.2 (decay),
  11.7(c), 11.3–11.5.
- **F5. Mellin transform of `K_{iτ}`.** From `mellin_besselK`. Unlocks 11.8, then 11.5.
- **F6. Dirichlet–Jordan for Fourier integrals and cosine inversion** (gaps 1.10, 2.12, owned by
  other sections). Unlocks 10.2, 11.3, 11.6, 11.7(d), 12.1 (inversion), 12.2.
- **F7. Conical-function representations.** `conicalP` bridge to `DLMF.Legendre.legendreP`;
  Mehler's first form from Laplace's integral; second form from the connection formula and
  Mehler's `Q`-form; the order-`m` form. Source `legendreP_laplace`,
  `conical_associated_connection`, `mehlerRepresentation_ofReal`,
  `associatedP_fractional_integral`. Unlocks 12.1, 12.4, 12.6, 12.8, 12.9 (`a = 1/2`).
- **F8. Abel transform on `(1,∞)`** (`(Af)(y) = ∫_y^∞ f(x)(x - y)^{-1/2} dx` and its inversion,
  shared with gap 13.6). Unlocks 12.2, 12.3.
- **F9. Laguerre completeness in `L²(t^ν e^{-t} dt)`.** Not located in Mathlib, TauCeti or the
  siblings (to be confirmed in lean-DLMF `OrthogonalPolynomials`). Unlocks the spectral route
  to 10.3–10.4.

#### First targets (unblocked, size S or M)

1. **10.1 boundedness and existence** (S). Needs only F2, which is proved in lean-DLMF; every
   later Hankel statement uses its integrability lemma.
2. **10.5–10.6 operational rules and Bessel operator** (S). Mathlib's recurrence plus F1;
   pure integration by parts.
3. **10.7 radial Fourier transform** (S). A port of proved lean-SFVK code
   (`SFVK.MotionGroups.fourier_radial`, `fourier_angularMode`) that uses only Mathlib, TauCeti
   polar integration and `besselJ`; also closes gap 1.11's radial formula.
4. **11.1 kernel facts and 11.11 operator rule** (S–M). With `besselKIndex` defined as an
   integral, realness, evenness, the ODE (including `τ = 0`) and the operator rule are
   differentiation under the integral sign; the contour-shift bound is one rectangle argument.
5. **11.8 Mellin transform of the kernel, `p = 1`** (S). `mellin_besselK` plus TauCeti's
   Mellin–Parseval formula `TauCeti.integral_mul_comp_mul_eq_mellinInv`.

Next tier (M): 12.1 first Mehler form from Laplace's integral (needs the `conicalP` bridge),
12.6(a)(d), 12.5(a), 11.6, 11.7, 10.8 restatements, 10.10(a). The L items (10.2, 10.3–10.4,
10.10(c), 10.14, 10.15 series, 11.3–11.5, 11.12 transforms, 12.2, 12.3, 12.9) wait on F4, F6,
F8, F9.

### Build plan for sections 13–16
#### Foundational definitions and lemmas, in build order

1. **Fractional-integral core** (`SFIT/FractionalIntegral/Basic.lean`).
   `SFIT.riemannLiouvilleIntegral α a f x`, `SFIT.riemannLiouvilleIntegralRight α b f x`
   (complex order, `E`-valued, `•`), with `_def` lemmas, the reflection lemma and bridges to
   `DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralFrom`/`riemannLiouvilleIntegralUpper`
   (`E = ℂ`) and `CKMA.fractionalIntegral` (real case). The key lemmas: the Fubini triangle
   lemma with the Beta integral (port of DLMF's `riemannLiouvilleIntegralFrom_comp_of_integrable`),
   giving the semigroup law a.e., and everywhere when `1 ≤ re (α + β)`; and the $L^p(a,b)$
   bound via TauCeti's `MeasureTheory.eLpNorm_convolution_le`.
   Unlocks 13.1, 13.2, 13.3, 13.5, 13.6 and the half of 13.4 that uses $I_{0+}$.
2. **Riemann–Liouville derivative** `SFIT.riemannLiouvilleDeriv α a f`
   (`iteratedDeriv (⌊re α⌋₊ + 1)` of $I^{n-\alpha}$), and a lemma identifying `iteratedDeriv` with
   `iteratedDerivWithin (Ioo a b)` on the open interval. Port DLMF's private power rule
   `fractionalDerivative_cpow`. Unlocks 13.2(ii)–(iii) and 13.6–13.8.
3. **Half-line operators** `SFIT.weylIntegral`, `SFIT.erdelyiKoberIntegral`,
   `SFIT.erdelyiKoberIntegralRight`, `SFIT.riemannLiouvilleIntegralSq`, `SFIT.weylIntegralSq`,
   `SFIT.abelTransform`. The key lemma is the Beta-average form
   $I^\alpha_\eta f(t)=\Gamma(\alpha)^{-1}\int_0^1(1-u)^{\alpha-1}u^\eta f(t\sqrt u)\,du$.
   Unlocks 13.4, 13.9, 13.10, 13.11.
4. **Hyperplane slicing and the Radon transform** (`SFIT/Radon/Basic.lean`).
   `SFIT.hyperplaneMeasure θ` (push-forward of `volume` on `(ℝ ∙ θ)ᗮ`), `SFIT.radonTransform`,
   `SFIT.radonTransformENNReal`, `SFIT.backprojection`, `SFIT.xrayTransform`, and the slicing
   lemma "`∫ x, f x = ∫ p, ∫ y, f (p • θ + y) ∂hyperplaneMeasure θ`" for integrable and for
   nonnegative `f`, from TauCeti's `measurePreserving_orthogonalLineEquiv`. Add the bridge to
   `μHE[n-1]` on the hyperplane, and the polar identity
   $\int_{S^{n-1}}\int_{\mathbb R}|\sigma|^{n-1}h(\sigma\theta)\,d\sigma\,d\theta=2\int h$.
   Unlocks 14.1–14.3, 14.11, 14.12, and 13.11 (with item 3).
5. **Multipliers on functions** `SFIT.radonFilter β g` and `SFIT.rieszMultiplier γ f` (Fourier
   multipliers $|\sigma|^\beta$, $|\xi|^{-\gamma}$ on Schwartz functions, via `𝓕`/`𝓕⁻`), plus
   `SFIT.evenSubmodule` of $L^2(S^{n-1}\times\mathbb R)$. Unlocks 14.4–14.7.
6. **Sphere integrals** (`SFIT/Radon/Sphere.lean`). The great-subsphere disintegration
   $\int_{S^{n-1}}\int_{S\cap\theta^\perp}h=|S^{n-2}|\int_{S^{n-1}}h$, the Funk transform
   `SFIT.funkTransform`, and a port of lean-DLMF's `funk_hecke_dimension` (re-expressed for
   TauCeti's `MvPolynomial.harmonicSubmodule`). Unlocks 14.3(ii), 14.13, and later 14.9, 14.14.
7. **Normalized Bessel function** `SFIT.Hankel.besselJNormalized α z :=
   Γ(α+1) · ₀F̃₁(;α+1;-z²/4)`, shared with section 10's $\mathfrak j_\nu$ (10.14). Port the
   Poisson integral (`DLMF.Bessel.regularized0F1_eq_poisson_cos`) and derive the bounds and the
   Bessel-operator eigen-equation (termwise, or from `DLMF.Bessel.besselJ_ode`). Unlocks 16.3,
   16.4, and the product formula behind 10.14, 15.10 and 16.10.
8. **Wavelet definitions** `SFIT.waveletDilate`, `SFIT.waveletTransform` and
   `SFIT.waveletAdmissibility` on `Lp ℂ 2`, with `ℝ≥0∞` values, plus a lemma that dilation and
   translation are continuous into $L^2$. Unlocks 15.1, 15.2, 15.4, 15.7.
9. **Weinstein set-up** `SFIT.weinsteinMeasure α` on `E × ℝ`, `SFIT.weinsteinSchwartz` (even in
   the last variable), `SFIT.weinsteinKernel`, `SFIT.weinsteinTransform`,
   `SFIT.weinsteinOperator`. Unlocks 16.1, 16.5, 16.7, 16.9 directly, and 16.6 and 16.10 with
   section 10's Hankel inversion, Plancherel and translation (10.2, 10.4, 10.14).

External prerequisites from other sections:
- the Laplace transform definition (section 4) for the final form of 13.3;
- $L^1$ Fourier uniqueness (1.9) for 14.2(iv);
- the p.v. Hilbert transform and its multiplier (8.1–8.3) for 14.6;
- the Riesz family of homogeneous distributions (section 3) for the Riesz form of 14.3;
- Paley–Wiener (2.8) for 14.8–14.10;
- the Hankel inversion, Plancherel and translation theorems (10.2, 10.4, 10.14) for 15.11, 16.6
  and 16.10.

The sibling Hankel inversion and Plancherel statements are admitted (`sorry`) in lean-SFVK and
lean-DLMF, so they cannot be ported.

#### Recommended first targets

1. **13.1 + 13.2 (Riemann–Liouville integral and semigroup law).** M, unblocked. This is the
   base of section 13. Most of the mathematics is already proved in lean-DLMF (complex orders,
   a.e. semigroup on $L^1$, power rule) and lean-CKMA (the $L^1$ bound). The work is
   generalization to `E`-valued data and a lower limit `a`, the $L^p$ bound by TauCeti's Young
   inequality, and the left-inverse $D^\alpha I^\alpha f=f$.
2. **14.1 + 14.2 (Radon transform on $L^1$ and the projection-slice theorem).** M + S,
   unblocked. Defining `hyperplaneMeasure`/`radonTransform` and proving the slicing lemma
   with TauCeti's `measurePreserving_orthogonalLineEquiv` sets up all of section 14 and 13.11.
   Projection-slice is then a few lines (14.1(v) with an exponential).
3. **13.5 (Mellin transforms of $I^\alpha_{0+}$ and $I^\alpha_-$).** S, unblocked after item 1 of
   the build order and `weylIntegral`. TauCeti's `hasMellin_integral_mul_div` plus two Beta–Mellin
   pairs. A high-value bridge between section 13 and the Mellin sections 6–7.
4. **16.3 (normalized Bessel function: series, Poisson integral, bounds).** S, unblocked.
   `SFIT.Hankel.besselJNormalized` is shared by sections 10, 15 and 16. The Poisson integral is a
   direct port of `DLMF.Bessel.regularized0F1_eq_poisson_cos` (proved). The bounds follow by
   differentiating under the integral.
5. **13.6 (Abel equation: solvability, inversion, explicit solution).** M, needs target 1. Port
   lean-CKMA's `mem_range_fractionalIntegral_iff` and `fractionalIntegral_deriv_inverse` to
   complex order, a general lower limit and complex values; then add the explicit solution for
   absolutely continuous data. It is the classical centrepiece of section 13.

Close runners-up: 15.7 (Mexican hat and Haar constants; S, needs only the wavelet definitions
and a small Frullani lemma) and 16.7 (Weinstein Gaussian; S, from
`fourier_gaussian_innerProductSpace` and lean-DLMF's `sonine_integral`).

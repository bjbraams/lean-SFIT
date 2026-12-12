# Credits

- The statements follow the sources listed in `SFIT-bib.md`; the source locators are given in
  the reference guide of `SYNOPSIS.md` and in the Lean docstrings.
- lean-DLMF is a Lake dependency. SFIT uses its special functions and transforms directly,
  among them `DLMF.Bessel.besselK`, `DLMF.Legendre.legendreP`, the transforms in
  `DLMF.AlgebraicAnalytic.Transforms`, the Barnes lemmas, Watson's lemma, the Pichorides
  constant and the spherical-harmonic Fourier formulas, with conversion theorems to the SFIT
  normalizations. Only declarations whose axioms are free of `sorryAx` are cited.
- `SFIT.FractionalIntegral.Injectivity` and `SFIT.FractionalIntegral.Abel` port the
  injectivity argument, `CKMA.fractionalIntegral_deriv_inverse` and
  `CKMA.mem_range_fractionalIntegral_iff` from lean-CKMA
  (`CKMA/Analysis/IntegralEquation/FractionalIntegral.lean`).
- The statement forms of the radial Fourier formula in `SFIT.Hankel.RadialFourier` and
  `SFIT.Fourier.Radial` follow lean-SFVK's `SFVK.MotionGroups.fourier_radial` and
  `SFVK.MotionGroups.fourier_angularMode`; no lean-SFVK code is copied.
- `SFIT.Mellin.MellinBarnes` and `SFIT.Mellin.RamanujanMaster` are copies, with declarations
  renamed into `SFIT.Mellin`, of lean-codes' `ToMathlib.Analysis.MellinBarnes` and
  `ToMathlib.Analysis.SpecialFunctions.RamanujanMaster`, with the lemmas they need from
  `ToMathlib.Analysis.Integral.Tail`, `ToMathlib.Analysis.Complex.Carlson` and
  `ToMathlib.Analysis.SpecialFunctions.Pow`. `SFIT.Mellin.Ramanujan` builds on them.
- The theta pair in `SFIT.Mellin.Dirichlet` uses Mathlib's `hasSum_mellin_pi_mul_sq`; the
  truncated exponential pair in `SFIT.Mellin.Pairs` uses lean-DLMF's
  `DLMF.Gamma.Gamma_truncated_exp`, and the sine pair in `SFIT.Mellin.TrigLimits` uses lean-DLMF's
  `Complex.tendsto_integral_cpow_mul_sin`.
- Lerch's theorem in `SFIT.Laplace.Uniqueness` uses TauCeti's
  `TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp` from
  `TauCeti.Probability.Moments.VanishingMoments`.
- Bernstein's inequality in `SFIT.Fourier.BandLimited` and `SFIT.Fourier.Distribution` uses
  TauCeti's `TemperedDistribution.ext_real`, `toDistribution`,
  `Distribution.map_eq_zero_of_disjoint_dsupport`,
  `ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq` and
  `contDiff_convolution_left_of_dominated`, and adapts the kernel-scaling lemmas of
  `TauCeti.Analysis.Holder.Zygmund`.
- The Weinstein Gaussian in `SFIT.Weinstein.GaussianIntegral` uses lean-DLMF's
  `DLMF.Bessel.integrableOn_and_integral_exp_cpow_regularized0F1_complex_scaled`.
- The sampling formula in `SFIT.Fourier.Sampling` uses TauCeti's
  `MeasureTheory.MemLp.hasSum_fourierCoeff_mul` from `TauCeti.Analysis.Fourier.Uniqueness`.
- `SFIT.Weinstein.normalizedBesselJ_eq_integral_cos` converts lean-DLMF's
  `DLMF.Bessel.regularized0F1_eq_poisson_cos` to the Weinstein normalization.
- The agreement of the integral and Plancherel transforms in `SFIT.Fourier.L2` uses
  `MeasureTheory.Integrable.coeFn_fourier_toLp` from `TauCeti.Analysis.Fourier.LpSpace`.
- Integration by parts in `SFIT.Mellin.Operational` and `SFIT.Stieltjes.Convergence` uses
  `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt` from
  `TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`.
- The Radon convolution theorem combines Mathlib’s `Real.fourier_mul_convolution_eq`
  with the projection-slice theorem and lean-DLMF’s `Integrable.ae_eq_of_fourier_eq`.
  Radon uniqueness and the compact-support theorem in `SFIT.Fourier.PaleyWiener` use
  `Integrable.ae_eq_zero_of_fourier_eq_zero` from the same
  `DLMFMathlib.Analysis.Fourier.L1Uniqueness` module.
- `SFIT.Stieltjes.LaplaceIntegral` obtains the Gamma-integral representation of
  `(s + t)^(-ρ)` from TauCeti's `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` and
  `Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi`
  (`TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate`). The Fourier transform of
  the Poisson kernel in `SFIT.Hilbert.Poisson` comes from TauCeti's Cauchy characteristic
  function `TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc`, and the odd
  symmetry in `SFIT.Hilbert.Basic.PrincipalValue` uses `MeasureTheory.integral_eq_zero_of_odd`
  from `TauCeti.MeasureTheory.Integral.OddSymmetric`.
- The finite Hilbert transforms of Legendre polynomials in `SFIT.Stieltjes` use lean-DLMF's
  `DLMF.Legendre.legendrePolynomial`.
- `SFIT.Laplace.eqOn_rightHalfPlane_of_ofReal_pos_eq` in `SFIT.Laplace.Analyticity` follows the
  accumulation-point argument of TauCeti's `AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq`
  (`TauCeti.Analysis.Complex.RealIdentity`). `SFIT.Laplace.Basic.Laguerre` bridges to lean-DLMF's
  `DLMF.OrthogonalPolynomials.laguerrePolynomialL` through `laguerrePolynomialL_eq_sum`.

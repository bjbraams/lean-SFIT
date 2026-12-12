# Credits

- The statements follow the sources listed in `SFIT-bib.md`; the source locators are given in
  the reference guide of `SYNOPSIS.md` and in the Lean docstrings.
- lean-DLMF is a Lake dependency. SFIT uses its special functions and transforms directly,
  among them `DLMF.Bessel.besselK`, `DLMF.Legendre.legendreP`, the transforms in
  `DLMF.AlgebraicAnalytic.Transforms`, the Barnes lemmas, Watson's lemma, the Pichorides
  constant and the spherical-harmonic Fourier formulas, with conversion theorems to the SFIT
  normalizations. Only declarations whose axioms are free of `sorryAx` are cited.
- `SFIT.FractionalIntegral.Basic.Injectivity` and `SFIT.FractionalIntegral.Abel` port the
  injectivity argument, `CKMA.fractionalIntegral_deriv_inverse` and
  `CKMA.mem_range_fractionalIntegral_iff` from lean-CKMA
  (`CKMA/Analysis/IntegralEquation/FractionalIntegral.lean`).
- The statement forms of the radial Fourier formula in `SFIT.Hankel.RadialFourier` and
  `SFIT.Fourier.Radial` follow lean-SFVK's `SFVK.MotionGroups.fourier_radial` and
  `SFVK.MotionGroups.fourier_angularMode`; no lean-SFVK code is copied.
- `SFIT.Mellin.Ramanujan` builds on lean-codes' `Complex.ramanujan_master_theorem`.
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

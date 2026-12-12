/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Wavelet.Basic
public import SFIT.Wavelet.Elementary
public import SFIT.Wavelet.Haar
public import SFIT.Wavelet.GaussianExamples

/-!
# The continuous wavelet transform (GAPS and Synopsis section 15)

* `SFIT.Wavelet.Basic`: the wavelet family, the transform, the admissibility constant and the
  Haar, Mexican-hat and Morlet functions (foundational layer).
* `SFIT.Wavelet.Elementary`: admissibility, boundedness, covariance and the Parseval formula
  (15.1–15.4).
* `SFIT.Wavelet.Haar`: the Haar wavelet (15.7).
* `SFIT.Wavelet.GaussianExamples`: the Mexican-hat and Morlet wavelets (15.8–15.9).

The Bessel wavelet transform (15.11) is not formalized here.
-/

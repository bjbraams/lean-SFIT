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

Area umbrella: imports the foundational layer `SFIT.Wavelet.Basic` and the theorem-layer files:
admissibility, the wavelet transform, the Parseval formula and the examples (15.1–15.9);
the Bessel wavelet transform (15.11) is deferred to after section 10.
-/

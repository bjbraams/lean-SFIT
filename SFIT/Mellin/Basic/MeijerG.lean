/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG

/-!
# The Meijer `G` kernel in the Mellin convention

Meijer's `G`-function is lean-DLMF's `DLMF.Hypergeometric.meijerGLog P w` on the logarithmic
plane (`z = e^w`) and `DLMF.Hypergeometric.meijerG P z = meijerGLog P (log z)`, with parameters
`DLMF.Hypergeometric.MeijerGParameters` (ordered lists `a`, `b` and counts `m`, `n`) and the
kernel `DLMF.Hypergeometric.meijerGKernelLog` in the DLMF 16.17.1 convention
`Γ(b_j - s) Γ(1 - a_j + s) z^s`. We use these definitions as they are.

The synopsis (items 7.9–7.10) writes the kernel in the Mellin convention
`Γ(b_j + s) Γ(1 - a_j - s) z^{-s}`, so that it is the Mellin transform of `G`; the two agree
under `s ↦ -s`. This file defines that Mellin-convention gamma ratio `meijerGKernel` and the
bridge to the DLMF kernel. Reciprocal Gamma factors are written as `(Gamma _)⁻¹`, which is
entire, so `meijerGKernel` has no junk value.

GAPS.md, Definitions needed for section 7; entries 7.9, 7.10 (synopsis 7.9, 7.10):
Marichev, §4, (4.53), p. 70; BMS, §3.36, p. 533.

## Main results

* `SFIT.Mellin.meijerGKernel`: the gamma ratio of 7.9 in the Mellin convention.
* `SFIT.Mellin.meijerGKernelLog_neg`: `meijerGKernelLog P w (-s) = meijerGKernel P s e^{-sw}`.
-/

public section

open Complex DLMF.Hypergeometric

namespace SFIT.Mellin

/-- The Meijer `G` gamma ratio in the Mellin convention,
`∏_{j ≤ m} Γ(b_j + s) ∏_{j ≤ n} Γ(1 - a_j - s) / (∏_{j > m} Γ(1 - b_j - s) ∏_{j > n} Γ(a_j + s))`
(synopsis 7.9), with reciprocal Gammas written as `(Gamma _)⁻¹`. GAPS 7.9. -/
@[expose]
noncomputable def meijerGKernel (P : MeijerGParameters) (s : ℂ) : ℂ :=
  ((P.b.take P.m).map fun b => Gamma (b + s)).prod *
    ((P.a.take P.n).map fun a => Gamma (1 - a - s)).prod *
    ((P.b.drop P.m).map fun b => (Gamma (1 - b - s))⁻¹).prod *
    ((P.a.drop P.n).map fun a => (Gamma (a + s))⁻¹).prod

/-- The Mellin kernel of Meijer’s `G` multiplies Gamma factors and reciprocal Gamma factors.
GAPS 7.9, Synopsis 7.9. -/
theorem meijerGKernel_def (P : MeijerGParameters) (s : ℂ) :
    meijerGKernel P s = ((P.b.take P.m).map fun b => Gamma (b + s)).prod *
      ((P.a.take P.n).map fun a => Gamma (1 - a - s)).prod *
      ((P.b.drop P.m).map fun b => (Gamma (1 - b - s))⁻¹).prod *
      ((P.a.drop P.n).map fun a => (Gamma (a + s))⁻¹).prod :=
  rfl

/-- Bridge to the DLMF 16.17.1 kernel: `meijerGKernelLog P w (-s) = meijerGKernel P s · e^{-sw}`,
i.e. the DLMF integrand `Γ(b_j - t) ⋯ z^t` at `t = -s` is the Mellin-convention integrand
`Γ(b_j + s) ⋯ z^{-s}`. GAPS 7.9, Synopsis 7.9. -/
theorem meijerGKernelLog_neg (P : MeijerGParameters) (w s : ℂ) :
    meijerGKernelLog P w (-s) = meijerGKernel P s * cexp (-(s * w)) := by
  simp only [meijerGKernelLog, meijerGKernel_def, neg_mul, sub_eq_add_neg, neg_neg]

/-- The kernel of `G^{1,0}_{0,1}(z | 0)` is `Γ(s)`. GAPS 7.9, Synopsis 7.9. -/
theorem meijerGKernel_Gamma (s : ℂ) : meijerGKernel ⟨[], [0], 1, 0⟩ s = Gamma s := by
  simp [meijerGKernel_def]

end SFIT.Mellin

/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Meromorphic continuation from a Mellin strip

`IsMellinContinuation` requires agreement with a convergent integral on a nonempty open
strip inside the half-plane of continuation. The convergence condition excludes equality
with a divergent integral’s junk value. GAPS 7.12, Synopsis 7.12.
-/

public section

open Set

namespace SFIT.Mellin

/-- `G` continues the Mellin transform of `f` to `Re s < b`: `G` is meromorphic there and
agrees with `𝓜f` on a nonempty fundamental strip `σ₀ < Re s < b`. GAPS 7.12, Synopsis 7.12. -/
@[expose]
def IsMellinContinuation (f : ℝ → ℂ) (b : ℝ) (G : ℂ → ℂ) : Prop :=
  MeromorphicOn G {s | s.re < b} ∧
    ∃ σ₀ < b, ∀ s : ℂ, σ₀ < s.re → s.re < b → MellinConvergent f s ∧ G s = mellin f s

/-- A continuation is meromorphic and agrees with the transform throughout some open strip.
GAPS 7.12, Synopsis 7.12. -/
theorem isMellinContinuation_def (f : ℝ → ℂ) (b : ℝ) (G : ℂ → ℂ) :
    IsMellinContinuation f b G ↔ MeromorphicOn G {s | s.re < b} ∧
      ∃ σ₀ < b, ∀ s : ℂ, σ₀ < s.re → s.re < b → MellinConvergent f s ∧ G s = mellin f s :=
  Iff.rfl

end SFIT.Mellin

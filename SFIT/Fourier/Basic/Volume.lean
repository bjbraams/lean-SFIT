/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volumes used by the radial integrals

Two real-valued volume facts on a finite-dimensional real inner product space `V` with
Lebesgue measure, used to evaluate `∫ m_a` (Bochner–Riesz) and `∫ P_t` (Poisson kernel) in
polar coordinates: the whole space has volume one when `V` is zero-dimensional, and the unit
ball has volume `π^{n/2}/Γ(n/2 + 1)`. In dimension zero, integrals reduce to values at the
origin.

GAPS 1.12–1.13, Synopsis 1.12–1.13; Grafakos, *Classical Fourier Analysis*, Appendix B.5,
p. 578.

## Main results

* `SFIT.Fourier.volume_real_univ_of_subsingleton`
* `SFIT.Fourier.integrable_of_subsingleton`, `SFIT.Fourier.integral_eq_apply_zero_of_subsingleton`
* `SFIT.Fourier.volume_real_unitBall`
-/

public noncomputable section

open MeasureTheory Module Set
open scoped Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- On a zero-dimensional inner product space, Lebesgue measure gives the whole space (a point)
measure one. GAPS 1.12, Synopsis 1.12. -/
theorem volume_real_univ_of_subsingleton [Subsingleton V] :
    (volume : Measure V).real Set.univ = 1 := by
  have : IsEmpty (Fin (finrank ℝ V)) := by
    rw [Module.finrank_zero_of_subsingleton (R := ℝ) (M := V)]
    infer_instance
  let b := (stdOrthonormalBasis ℝ V).toBasis
  have hpara : parallelepiped (b : Fin (finrank ℝ V) → V) = ({0} : Set V) := by
    ext x
    simp only [mem_parallelepiped_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, _, rfl⟩
      simp [Finset.univ_eq_empty]
    · intro hx
      refine ⟨0, ?_, ?_⟩
      · simp [mem_Icc]
      · simp [hx, Finset.univ_eq_empty]
  have huniv : (Set.univ : Set V) = {0} := Set.univ_nonempty.eq_zero
  have hvol : (volume : Measure V) = b.addHaar := rfl
  rw [measureReal_def, hvol, huniv, ← hpara, Basis.addHaar_self, ENNReal.toReal_one]

/-- On a zero-dimensional space every function is integrable: Lebesgue measure is finite.
GAPS 1.12, Synopsis 1.12. -/
theorem integrable_of_subsingleton [Subsingleton V] {E : Type*} [NormedAddCommGroup E]
    (f : V → E) : Integrable f := by
  have : CompactSpace V := Subsingleton.compactSpace
  have : IsFiniteMeasure (volume : Measure V) := CompactSpace.isFiniteMeasure
  exact Integrable.of_subsingleton

/-- On a zero-dimensional space the integral is the value at the origin.
GAPS 1.12, Synopsis 1.12. -/
theorem integral_eq_apply_zero_of_subsingleton [Subsingleton V] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : V → E) :
    ∫ x, f x = f 0 := by
  have : CompactSpace V := Subsingleton.compactSpace
  have : IsFiniteMeasure (volume : Measure V) := CompactSpace.isFiniteMeasure
  let : Unique V := uniqueOfSubsingleton (0 : V)
  rw [integral_unique, volume_real_univ_of_subsingleton, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

/-- The real volume of the unit ball is `π^{n/2} / Γ(n/2 + 1)`, `n = dim V ≥ 1`; a real-valued
form of Mathlib's `InnerProductSpace.volume_ball`. GAPS 1.12, Synopsis 1.12. -/
theorem volume_real_unitBall [Nontrivial V] :
    (volume : Measure V).real (Metric.ball (0 : V) 1) =
      Real.pi ^ ((finrank ℝ V : ℝ) / 2) / Real.Gamma ((finrank ℝ V : ℝ) / 2 + 1) := by
  rw [measureReal_def, InnerProductSpace.volume_ball (0 : V) 1, ENNReal.ofReal_one, one_pow,
    one_mul]
  have hΓ : 0 < Real.Gamma ((finrank ℝ V : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hnn : 0 ≤ √π ^ finrank ℝ V / Real.Gamma ((finrank ℝ V : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hΓ.le
  rw [ENNReal.toReal_ofReal hnn, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring_nf

end SFIT.Fourier

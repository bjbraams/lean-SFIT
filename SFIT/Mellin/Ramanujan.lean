/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import ToMathlib.Analysis.SpecialFunctions.RamanujanMaster
import DLMFMathlib.Analysis.Complex.ParametricHolomorphy
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ramanujan's master theorem

Let `0 < δ < 1`, `A < π`, and let `φ` be holomorphic on `Re z > -δ` with
`|φ(z)| ≤ C e^{P Re z + A |Im z|}` there. The Mellin–Barnes integral
`F(z) = (2πi)⁻¹ ∫_{(δ/2)} (π / sin πs) φ(-s) z^{-s} ds` is holomorphic on the sector
`|arg z| < π - A` of the slit plane, equals `∑_{k ≥ 0} φ(k) (-x)^k` for `0 < x < e^{-P}`, and
has Mellin transform `π φ(-s) / sin(πs)` on `0 < Re s < δ`.

The series and Mellin claims are lean-codes' `Complex.ramanujan_master_theorem` (Hardy's form,
proved; `ToMathlib.Analysis.SpecialFunctions.RamanujanMaster`) for the real function
`Complex.ramanujanFunction φ δ = mellinInv (δ/2) (ramanujanKernel φ)`; this file adds the
holomorphic extension `ramanujanExtension φ δ` to the sector, by dominated differentiation of
the Mellin–Barnes integral (the kernel decays like `e^{-(π-A)|Im s|}` and
`|z^{-s}| ≤ |z|^{-Re s} e^{|arg z| |Im s|}`), using lean-DLMF's
`Complex.differentiableOn_integral_of_locally_dominated` (DLMFMathlib).

GAPS.md, entry 6.15 (synopsis 6.15): PK, (3.1.16) and the following discussion, pp. 84–85.

## Main results

* `SFIT.Mellin.ramanujanExtension`: the Mellin–Barnes integral on the complex plane.
* `SFIT.Mellin.norm_ramanujanKernel_le`: exponential decay of the kernel on vertical lines.
* `SFIT.Mellin.differentiableOn_ramanujanExtension`: holomorphy on the sector.
* `SFIT.Mellin.ramanujan_master_theorem`: Ramanujan's master theorem with the sector extension.
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

/-- The Mellin–Barnes integral of Ramanujan's master theorem on the complex plane,
`F(z) = (2π)⁻¹ ∫ z^{-(δ/2 + iy)} (π / sin π(δ/2 + iy)) φ(-(δ/2 + iy)) dy`, with principal powers.
On `(0, ∞)` it is lean-codes' `Complex.ramanujanFunction φ δ`. GAPS and Synopsis 6.15. -/
@[expose]
noncomputable def ramanujanExtension (φ : ℂ → ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ y : ℝ, z ^ (-(((δ / 2 : ℝ) : ℂ) + y * I)) •
    ramanujanKernel φ (((δ / 2 : ℝ) : ℂ) + y * I)

/-- The extension integrates the Ramanujan kernel on the line `Re s = δ/2`.
GAPS 6.15, Synopsis 6.15. -/
theorem ramanujanExtension_def (φ : ℂ → ℂ) (δ : ℝ) (z : ℂ) :
    ramanujanExtension φ δ z = (1 / (2 * Real.pi)) • ∫ y : ℝ,
      z ^ (-(((δ / 2 : ℝ) : ℂ) + y * I)) • ramanujanKernel φ (((δ / 2 : ℝ) : ℂ) + y * I) :=
  rfl

/-- On the positive axis the extension is lean-codes' `Complex.ramanujanFunction`.
GAPS and Synopsis 6.15. -/
theorem ramanujanExtension_ofReal (φ : ℂ → ℂ) (δ x : ℝ) :
    ramanujanExtension φ δ x = ramanujanFunction φ δ x :=
  rfl

/-- Exponential decay of Ramanujan's kernel on a vertical line `Re s = σ ∈ (0, δ)`:
`|π φ(-s) / sin πs| ≤ 2π|C| e^{-Pσ} / |sin πσ| · e^{-(π-A)|Im s|}`. GAPS and Synopsis 6.15. -/
theorem norm_ramanujanKernel_le {φ : ℂ → ℂ} {δ C P A : ℝ} (h : RamanujanClass φ δ C P A)
    {σ : ℝ} (hσ0 : 0 < σ) (hσδ : σ < δ) (t : ℝ) :
    ‖ramanujanKernel φ (σ + t * I)‖ ≤
      2 * Real.pi * |C| * Real.exp (-P * σ) / |Real.sin (Real.pi * σ)| *
        Real.exp (-((Real.pi - A) * |t|)) := by
  have hσ1 : σ < 1 := hσδ.trans h.delta_lt_one
  have hsinσ : 0 < |Real.sin (Real.pi * σ)| :=
    abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])).ne'
  have hz : -δ < (-((σ : ℂ) + t * I)).re := by simp; linarith
  have hφ := h.bound _ hz
  simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, neg_im, add_im, mul_im, zero_add, abs_neg] at hφ
  have hsin := abs_sin_mul_cosh_le_norm_sin_pi σ t
  have hcosh := Real.exp_abs_div_two_le_cosh (Real.pi * t)
  rw [abs_mul, abs_of_pos Real.pi_pos] at hcosh
  have hlow : |Real.sin (Real.pi * σ)| * (Real.exp (Real.pi * |t|) / 2) ≤
      ‖Complex.sin (Real.pi * ((σ : ℂ) + t * I))‖ :=
    (mul_le_mul_of_nonneg_left hcosh (abs_nonneg _)).trans hsin
  unfold ramanujanKernel
  rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi / ‖Complex.sin (Real.pi * ((σ : ℂ) + t * I))‖ * ‖φ (-((σ : ℂ) + t * I))‖
      ≤ Real.pi / (|Real.sin (Real.pi * σ)| * (Real.exp (Real.pi * |t|) / 2)) *
          (|C| * (Real.exp (-P * σ) * Real.exp (A * |t|))) := by
        rw [← Real.exp_add]
        gcongr
        refine hφ.trans (mul_le_mul (le_abs_self C) (le_of_eq (by ring_nf)) (by positivity)
          (abs_nonneg _))
    _ = _ := by
        rw [show -((Real.pi - A) * |t|) = A * |t| + -(Real.pi * |t|) by ring, Real.exp_add,
          Real.exp_neg]
        field_simp

/-- The sector `|arg z| < θ` of the slit plane is open. GAPS and Synopsis 6.15. -/
theorem isOpen_slitPlane_inter_abs_arg_lt (θ : ℝ) :
    IsOpen {z : ℂ | z ∈ slitPlane ∧ |z.arg| < θ} := by
  have hc : ContinuousOn (fun z : ℂ => |z.arg|) slitPlane := fun z hz =>
    (continuousAt_arg hz).abs.continuousWithinAt
  exact hc.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio

/-- Holomorphy of the extension on the sector `|arg z| < π - A` of the slit plane (GAPS entry
6.15; synopsis 6.15). -/
theorem differentiableOn_ramanujanExtension {φ : ℂ → ℂ} {δ C P A : ℝ}
    (h : RamanujanClass φ δ C P A) :
    DifferentiableOn ℂ (ramanujanExtension φ δ) {z | z ∈ slitPlane ∧ |z.arg| < Real.pi - A} := by
  set c : ℝ := δ / 2 with hc
  have hc0 : 0 < c := by have := h.delta_pos; positivity
  have hcδ : c < δ := by have := h.delta_pos; linarith
  set B := 2 * Real.pi * |C| * Real.exp (-P * c) / |Real.sin (Real.pi * c)|
  have hK := norm_ramanujanKernel_le h hc0 hcδ
  have hKc : Continuous fun t : ℝ => ramanujanKernel φ (c + t * I) := (h.kernel_line hc0 hcδ).1
  set U := {z : ℂ | z ∈ slitPlane ∧ |z.arg| < Real.pi - A}
  refine DifferentiableOn.const_smul (c := (1 / (2 * Real.pi) : ℝ)) ?_
  refine Complex.differentiableOn_integral_of_locally_dominated
    (isOpen_slitPlane_inter_abs_arg_lt _) (fun z hz => ?_) (Eventually.of_forall fun t => ?_)
    (fun z₀ hz₀ => ?_)
  · have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
    exact ((continuous_const.add (continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl hz0) |>.smul hKc).aestronglyMeasurable
  · intro z hz
    exact ((differentiableAt_id.cpow_const hz.1).smul_const _).differentiableWithinAt
  · set θ := (|z₀.arg| + (Real.pi - A)) / 2
    have hθ : |z₀.arg| < θ := by have := hz₀.2; simp only [θ]; linarith
    have hθA : θ < Real.pi - A := by have := hz₀.2; simp only [θ]; linarith
    have hn0 : 0 < ‖z₀‖ := norm_pos_iff.mpr (slitPlane_ne_zero hz₀.1)
    set V := {z : ℂ | z ∈ slitPlane ∧ |z.arg| < θ} ∩ {z | ‖z₀‖ / 2 < ‖z‖}
    have hV : V ∈ 𝓝 z₀ := ((isOpen_slitPlane_inter_abs_arg_lt θ).inter
      (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨⟨hz₀.1, hθ⟩, half_lt_self hn0⟩
    refine ⟨V, hV, fun t => (‖z₀‖ / 2) ^ (-c) * B * Real.exp (-((Real.pi - A - θ) * |t|)),
      (TauCeti.integrable_exp_neg_mul_abs (a := Real.pi - A - θ) (by linarith)).const_mul _,
      Eventually.of_forall fun t z hz => ?_⟩
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1.1
    rw [norm_smul, norm_cpow_of_ne_zero hz0]
    simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_im, add_im, mul_im, zero_add]
    have hpow : ‖z‖ ^ (-c) ≤ (‖z₀‖ / 2) ^ (-c) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hz.2.le (by linarith)
    have harg : z.arg * t ≤ θ * |t| := by
      have h3 : |z.arg * t| ≤ θ * |t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz.1.2.le (abs_nonneg t)
      exact (le_abs_self _).trans h3
    have hexp : 1 / Real.exp (z.arg * -t) ≤ Real.exp (θ * |t|) := by
      rw [one_div, ← Real.exp_neg, Real.exp_le_exp, show -(z.arg * -t) = z.arg * t by ring]
      exact harg
    calc ‖z‖ ^ (-c) / Real.exp (z.arg * -t) * ‖ramanujanKernel φ (c + t * I)‖
        ≤ ((‖z₀‖ / 2) ^ (-c) * Real.exp (θ * |t|)) *
            (B * Real.exp (-((Real.pi - A) * |t|))) := by
          rw [div_eq_mul_one_div]
          gcongr
          exact hK t
      _ = _ := by
          rw [show -((Real.pi - A - θ) * |t|) = θ * |t| + -((Real.pi - A) * |t|) by ring,
            Real.exp_add]
          ring

/-- **Ramanujan's master theorem** (GAPS entry 6.15; synopsis 6.15). Let `0 < δ < 1`, `A < π`,
and let `φ` be holomorphic on `Re z > -δ` with `|φ(z)| ≤ C e^{P Re z + A |Im z|}` there. Then
there is `F`, holomorphic on the sector `|arg x| < π - A` of the slit plane, with
`F(x) = ∑_{k ≥ 0} φ(k) (-x)^k` (absolutely) for `0 < x < e^{-P}`, and for `0 < Re s < δ` the
Mellin transform of `F` on `(0, ∞)` converges absolutely and equals `π φ(-s) / sin(πs)`.
PK, (3.1.16), pp. 84–85. The sector is intersected with the slit plane, where the principal
power `x^{-s}` is holomorphic; for `A ≥ 0` this is the sector `|arg x| < π - A` itself. -/
theorem ramanujan_master_theorem {φ : ℂ → ℂ} {δ C P A : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hA : A < Real.pi) (hφ : ∀ z : ℂ, -δ < z.re → DifferentiableAt ℂ φ z)
    (hbd : ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {x | x ∈ slitPlane ∧ |x.arg| < Real.pi - A} ∧
      (∀ x : ℝ, 0 < x → x < Real.exp (-P) →
        HasSum (fun k : ℕ => φ k * (-(x : ℂ)) ^ k) (F x)) ∧
      ∀ s : ℂ, 0 < s.re → s.re < δ →
        HasMellin (fun x : ℝ => F x) s (Real.pi / Complex.sin (Real.pi * s) * φ (-s)) := by
  have h : RamanujanClass φ δ C P A := ⟨hδ₀, hδ₁, hA, hφ, hbd⟩
  obtain ⟨hser, hmel⟩ := Complex.ramanujan_master_theorem h
  exact ⟨ramanujanExtension φ δ, differentiableOn_ramanujanExtension h, hser,
    fun s hs₀ hsδ => hmel s hs₀ hsδ⟩

end SFIT.Mellin

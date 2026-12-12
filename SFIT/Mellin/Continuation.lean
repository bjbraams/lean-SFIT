/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import SFIT.Mellin.Analytic

/-!
# Singular expansions and the analytic continuation of Mellin transforms

If `f(x) ∼ ∑ A_k x^{a_k} (log x)^{n_k}` as `x → 0⁺` and `f(x) = O(x^{-b'})` at `∞` for every
`b' < b`, then `𝓜f` continues meromorphically to `Re s < b`, with principal part
`∑_{a_k = a} A_k (-1)^{n_k} n_k! (s + a)^{-n_k-1}` at `-a`. The record
`SFIT.Mellin.IsMellinContinuation f b G` (meromorphic on `Re s < b` and equal to `𝓜f` on a
fundamental strip) is the interface used by the harmonic-sum asymptotics (entry 7.14).
lean-DLMF proves the case of strictly increasing exponents without logarithms
(`DLMF.AsymptoticApproximations.exists_meromorphic_mellinContinuationAtZero` and
`residue_mellinContinuationAtZero`, residues `A_k`; the mirror statements `...AtTop` with
residues `-B_k`).

GAPS.md, entry 7.12 (synopsis 7.12): PK, §3.1.2–3.1.3, pp. 80–83; Flajolet–Gourdon–Dumas,
Theorems 3–4.

## Main results

* `SFIT.Mellin.IsMellinContinuation`: the continuation record.
* `SFIT.Mellin.exists_meromorphic_mellin_continuation`: continuation with explicit principal
  parts (admitted).
* `SFIT.Mellin.differentiableOn_mellin_of_rapid_decay`: holomorphy on `Re s < b` for
  `f = O(x^N)` at `0⁺` (proved).
-/

public section

open Set Filter Complex Asymptotics Topology
open scoped Nat

namespace SFIT.Mellin

/-- `G` continues the Mellin transform of `f` to `Re s < b`: `G` is meromorphic there and
agrees with `𝓜f` on a nonempty fundamental strip `σ₀ < Re s < b`. -/
@[expose]
def IsMellinContinuation (f : ℝ → ℂ) (b : ℝ) (G : ℂ → ℂ) : Prop :=
  MeromorphicOn G {s | s.re < b} ∧
    ∃ σ₀ < b, ∀ s : ℂ, σ₀ < s.re → s.re < b → MellinConvergent f s ∧ G s = mellin f s

theorem isMellinContinuation_def (f : ℝ → ℂ) (b : ℝ) (G : ℂ → ℂ) :
    IsMellinContinuation f b G ↔ MeromorphicOn G {s | s.re < b} ∧
      ∃ σ₀ < b, ∀ s : ℂ, σ₀ < s.re → s.re < b → MellinConvergent f s ∧ G s = mellin f s :=
  Iff.rfl

/-- Meromorphic continuation from a singular expansion at `0⁺` (GAPS entry 7.12; synopsis
7.12): let `f` be locally integrable on `(0, ∞)`, `f(x) = O(x^{-b'})` at `∞` for every
`b' < b`, and `f(x) ∼ ∑ A_k x^{a_k} (log x)^{n_k}` as `x → 0⁺` with `Re a_k` non-decreasing to
`∞`. Then there is `G`, meromorphic on `Re s < b`, equal to `𝓜f` on `-Re a_0 < Re s < b`,
holomorphic off `{-a_k}`, and for every `N`, on `-Re a_N < Re s < b` off the poles,
`G(s) = 𝓜[1_{(0,1]}(f - ∑_{k<N} A_k x^{a_k} (log x)^{n_k})](s)
  + ∑_{k<N} A_k (-1)^{n_k} n_k! (s + a_k)^{-n_k-1} + 𝓜[1_{(1,∞)} f](s)`,
which displays the principal parts. PK, (3.1.20), p. 82. -/
theorem exists_meromorphic_mellin_continuation {f : ℝ → ℂ} {A a : ℕ → ℂ} {n : ℕ → ℕ} {b : ℝ}
    (hfc : MeasureTheory.LocallyIntegrableOn f (Ioi 0))
    (ha : Monotone fun k => (a k).re) (hainf : Tendsto (fun k => (a k).re) atTop atTop)
    (hf : HasAsymptoticExpansion (𝓝[>] 0)
      (fun k (x : ℝ) => (x : ℂ) ^ a k * (Real.log x : ℂ) ^ n k) A f)
    (hb : ∀ b' < b, f =O[atTop] fun x => x ^ (-b')) :
    ∃ G : ℂ → ℂ, MeromorphicOn G {s | s.re < b} ∧
      (∀ s : ℂ, -(a 0).re < s.re → s.re < b → G s = mellin f s) ∧
      (∀ s : ℂ, s.re < b → (∀ k, s ≠ -a k) → DifferentiableAt ℂ G s) ∧
      ∀ N : ℕ, ∀ s : ℂ, s.re < b → -(a N).re < s.re → (∀ k < N, s ≠ -a k) →
        G s = mellin (fun x => (Ioc 0 1).indicator (fun x =>
              f x - ∑ k ∈ Finset.range N, A k * (x : ℂ) ^ a k * (Real.log x : ℂ) ^ n k) x) s +
          ∑ k ∈ Finset.range N, A k * (-1) ^ n k * (n k)! / (s + a k) ^ (n k + 1) +
          mellin ((Ioi 1).indicator f) s := by
  -- BLOCKED: singular expansion with log powers. lean-DLMF has the log-free case only,
  -- and this file does not import it.
  sorry

/-- Holomorphic continuation under rapid decay at `0⁺` (GAPS entry 7.12; synopsis 7.12): if
`f` is locally integrable on `(0, ∞)`, `f(x) = O(x^N)` as `x → 0⁺` for every `N`, and
`f(x) = O(x^{-b'})` at `∞` for every `b' < b`, then `𝓜f` converges on `Re s < b` and is
holomorphic there. PK, p. 82. -/
theorem differentiableOn_mellin_of_rapid_decay {f : ℝ → ℂ} {b : ℝ}
    (hfc : MeasureTheory.LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ N : ℝ, f =O[𝓝[>] 0] fun x => x ^ N)
    (hb : ∀ b' < b, f =O[atTop] fun x => x ^ (-b')) :
    (∀ s : ℂ, s.re < b → MellinConvergent f s) ∧ DifferentiableOn ℂ (mellin f) {s | s.re < b} := by
  have hc : ∀ s : ℂ, s.re < b → MellinConvergent f s := fun s hs =>
    mellinConvergent_of_isBigO_rpow hfc (hb ((s.re + b) / 2) (by linarith)) (by linarith)
      (h0 (-(s.re - 1))) (by linarith)
  refine ⟨hc, fun s hs => ?_⟩
  have hs' : s.re < b := hs
  have hd := differentiableOn_mellin (a := s.re - 1) (b := b) fun σ hσ =>
    hc σ (by simpa using hσ.2)
  exact (hd.differentiableAt ((isOpen_re_mem_Ioo _ _).mem_nhds
    ⟨by linarith, hs'⟩)).differentiableWithinAt

end SFIT.Mellin

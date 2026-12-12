/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.Continuation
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
* `SFIT.Mellin.mellinConvergent_of_rapid_decay`,
  `SFIT.Mellin.differentiableOn_mellin_of_rapid_decay`: convergence and holomorphy on
  `Re s < b` for `f = O(x^N)` at `0⁺` (proved).
-/

public section

open Set Filter Complex Asymptotics Topology
open scoped Nat

namespace SFIT.Mellin

/-- Meromorphic continuation from a singular expansion at `0⁺`: let `f` be locally integrable on
`(0, ∞)`, `f(x) = O(x^{-b'})` at `∞` for every `b' < b`, and `f(x) ∼ ∑ A_k x^{a_k} (log x)^{n_k}` as
`x → 0⁺` with `Re a_k` non-decreasing to `∞`. Assume `-Re a_0 < b`. Then there is `G`, meromorphic
on `Re s < b`, equal to `𝓜f` on `-Re a_0 < Re s < b`, holomorphic off `{-a_k}`, and for every `N`,
on `-Re a_N < Re s < b` off the poles, `G(s) = 𝓜[1_{(0,1]}(f - ∑_{k<N} A_k x^{a_k} (log
x)^{n_k})](s) + ∑_{k<N} A_k (-1)^{n_k} n_k! (s + a_k)^{-n_k-1} + 𝓜[1_{(1,∞)} f](s)`, which displays
the principal parts. GAPS 7.12, Synopsis 7.12; PK, (3.1.20), p. 82. -/
theorem exists_meromorphic_mellin_continuation {f : ℝ → ℂ} {A a : ℕ → ℂ} {n : ℕ → ℕ} {b : ℝ}
    (hfc : MeasureTheory.LocallyIntegrableOn f (Ioi 0)) (hstrip : -(a 0).re < b)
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
  -- BLOCKED: singular expansion with log powers. lean-DLMF's
  -- `DLMF.AsymptoticApproximations.exists_meromorphic_mellinContinuationAtZero` covers only the
  -- log-free case with strictly increasing exponents.
  sorry

/-- Convergence under rapid decay at `0⁺`: if `f` is locally integrable on `(0, ∞)`,
`f(x) = O(x^N)` as `x → 0⁺` for every `N`, and `f(x) = O(x^{-b'})` at `∞` for every `b' < b`, then
`𝓜f(s)` converges absolutely for `Re s < b`. GAPS 7.12, Synopsis 7.12; PK, p. 82. -/
theorem mellinConvergent_of_rapid_decay {f : ℝ → ℂ} {b : ℝ}
    (hfc : MeasureTheory.LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ N : ℝ, f =O[𝓝[>] 0] fun x => x ^ N)
    (hb : ∀ b' < b, f =O[atTop] fun x => x ^ (-b')) {s : ℂ} (hs : s.re < b) :
    MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow hfc (hb ((s.re + b) / 2) (by linarith)) (by linarith)
    (h0 (-(s.re - 1))) (by linarith)

/-- Holomorphic continuation under rapid decay at `0⁺`: under the hypotheses of
`mellinConvergent_of_rapid_decay`, `𝓜f` is holomorphic on `Re s < b`. GAPS 7.12,
Synopsis 7.12; PK, p. 82. -/
theorem differentiableOn_mellin_of_rapid_decay {f : ℝ → ℂ} {b : ℝ}
    (hfc : MeasureTheory.LocallyIntegrableOn f (Ioi 0))
    (h0 : ∀ N : ℝ, f =O[𝓝[>] 0] fun x => x ^ N)
    (hb : ∀ b' < b, f =O[atTop] fun x => x ^ (-b')) :
    DifferentiableOn ℂ (mellin f) {s | s.re < b} := by
  intro s hs
  have hs' : s.re < b := hs
  have hd := differentiableOn_mellin (a := s.re - 1) (b := b) fun σ hσ =>
    mellinConvergent_of_rapid_decay hfc h0 hb (by simpa using hσ.2)
  exact (hd.differentiableAt ((isOpen_re_mem_Ioo _ _).mem_nhds
    ⟨by linarith, hs'⟩)).differentiableWithinAt

end SFIT.Mellin

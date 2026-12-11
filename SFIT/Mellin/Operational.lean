/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.MellinDeriv
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Operational rules of the Mellin transform

The derivative rule `𝓜[x f'](s) = -s 𝓜f(s)` under vanishing boundary terms, its iterates for
`f^{(n)}` and for `(x d/dx)^n`, the integral rule `𝓜[∫₀ˣ f](s) = -𝓜f(s+1)/s` on `Re s < 0`,
the Mellin translation `𝓜[h^c f(h·)](c + iτ) = h^{-iτ} 𝓜f(c + iτ)`, and the action of the
Mellin differential operator `Θ_c` on the classes `W^{r,1}_c` as multiplication by `c - s`.
The logarithm rule is `SFIT.Mellin.iteratedDeriv_mellin` (entry 6.3).

GAPS.md, entry 6.4 (synopsis 6.4, 6.5): BBMS, Proposition 6.8 and Corollary 6.9, pp. 129–130,
Theorem 6.10, p. 130, Theorems 6.14 and 6.15, pp. 132–133; PK, (3.1.7)–(3.1.10), pp. 81–82;
Debnath–Bhatta, §8.3, (8.3.1)–(8.3.16), pp. 371–374.

## Main results

* `SFIT.Mellin.mellin_mul_deriv`: `𝓜[x f'](s) = -s 𝓜f(s)` (admitted).
* `SFIT.Mellin.mellin_iterate_mul_deriv`: `𝓜[(x d/dx)^n f](s) = (-s)^n 𝓜f(s)` (proved from
  `mellin_mul_deriv`).
* `SFIT.Mellin.mellin_iteratedDeriv`: `𝓜[f^{(n)}](s) = (-1)^n (s-1)⋯(s-n) 𝓜f(s-n)` (admitted).
* `SFIT.Mellin.hasMellin_integral_zero_left`: the integral rule (admitted).
* `SFIT.Mellin.mellin_cpow_smul_comp_mul_left`: Mellin translation (proved).
* `SFIT.Mellin.mellin_iterate_mellinDeriv`, `SFIT.Mellin.mellin_iterate_mellinDeriv_of_mem_Ioo`:
  the Mellin derivative on `W^{r,1}_c` (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative rule (GAPS entry 6.4 (i); synopsis 6.4): let `f ∈ X_{Re s}` be locally
absolutely continuous on `(0, ∞)` with `x f'(x) ∈ X_{Re s}` and `x^{Re s} f(x) → 0` as
`x → 0⁺` and as `x → ∞`. Then `𝓜[x f'](s) = -s 𝓜f(s)`. PK, (3.1.7), p. 81; BBMS,
Proposition 6.8, p. 129. -/
theorem mellin_mul_deriv {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hf' : MellinConvergent (fun x => (x : ℂ) * deriv f x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (h0 : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) atTop (𝓝 0)) :
    mellin (fun x => (x : ℂ) * deriv f x) s = -s * mellin f s := by
  sorry

/-- The iterated derivative rule for `x d/dx` (GAPS entry 6.4 (ii); synopsis 6.4): if every
iterate `g_k = (x d/dx)^k f = Θ_0^k f`, `k < n`, satisfies the hypotheses of `mellin_mul_deriv`
at `s`, and `g_n ∈ X_{Re s}`, then `𝓜[(x d/dx)^n f](s) = (-s)^n 𝓜f(s)`. PK, (3.1.9), p. 82. -/
theorem mellin_iterate_mul_deriv {f : ℝ → ℂ} {s : ℂ} (n : ℕ)
    (hconv : ∀ k ≤ n, MellinConvergent ((mellinDeriv 0)^[k] f) s)
    (hac : ∀ k < n, ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval ((mellinDeriv 0)^[k] f) a b)
    (h0 : ∀ k < n, Tendsto (fun x : ℝ => x ^ s.re *
      ‖(mellinDeriv 0)^[k] f x‖) (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ k < n, Tendsto (fun x : ℝ => x ^ s.re *
      ‖(mellinDeriv 0)^[k] f x‖) atTop (𝓝 0)) :
    mellin ((mellinDeriv 0)^[n] f) s = (-s) ^ n * mellin f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mellinDeriv_zero_left, pow_succ, mul_comm ((-s) ^ n),
      mul_assoc,
      ← ih (fun k hk => hconv k (by omega)) (fun k hk => hac k (by omega))
        (fun k hk => h0 k (by omega)) (fun k hk => hinf k (by omega))]
    exact mellin_mul_deriv (hconv n (by omega)) (by
      simpa only [Function.iterate_succ_apply', mellinDeriv_zero_left] using hconv (n + 1) le_rfl)
      (hac n (by omega)) (h0 n (by omega)) (hinf n (by omega))

/-- The derivative rule of order `n` (GAPS entry 6.4 (ii); synopsis 6.4): let `n ≥ 1`, let `f` be
`C^{n-1}` on `(0, ∞)` with `f^{(n-1)}` locally absolutely continuous, `f^{(k)} ∈ X_{Re s - n + k}`
for `0 ≤ k ≤ n`, and `x^{Re s - k - 1} f^{(n-k-1)}(x) → 0` at `0⁺` and at `∞` for `k < n`. Then
`𝓜[f^{(n)}](s) = (-1)^n (s-1)(s-2)⋯(s-n) 𝓜f(s-n)`. PK, (3.1.8), p. 81; Debnath–Bhatta,
(8.3.5), p. 372. -/
theorem mellin_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k))
    (h0 : ∀ k < n, Tendsto (fun x : ℝ => x ^ (s.re - k - 1) * ‖iteratedDeriv (n - k - 1) f x‖)
      (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ k < n, Tendsto (fun x : ℝ => x ^ (s.re - k - 1) * ‖iteratedDeriv (n - k - 1) f x‖)
      atTop (𝓝 0)) :
    mellin (iteratedDeriv n f) s =
      (-1) ^ n * (∏ j ∈ Finset.range n, (s - (j + 1))) * mellin f (s - n) := by
  sorry

/-- The integral rule (GAPS entry 6.4 (iii); synopsis 6.4): if `Re s < 0` and `f ∈ X_{Re s + 1}`,
then `x ↦ ∫₀ˣ f` lies in `X_{Re s}` and `𝓜[∫₀ˣ f](s) = -𝓜f(s+1)/s`. PK, (3.1.9), p. 82;
Debnath–Bhatta, (8.3.10), p. 373. -/
theorem hasMellin_integral_zero_left {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-mellin f (s + 1) / s) := by
  sorry

/-- Mellin translation (GAPS entry 6.4 (iv); synopsis 6.4): for `h > 0`,
`𝓜[h^c f(h·)](c + iτ) = h^{-iτ} 𝓜f(c + iτ)`. No convergence hypothesis is needed (both sides are
`0` off `X_c`). BBMS, Proposition 6.8 (ii), p. 129. -/
theorem mellin_cpow_smul_comp_mul_left (f : ℝ → E) {h : ℝ} (hh : 0 < h) (c τ : ℝ) :
    mellin (fun x => (h : ℂ) ^ (c : ℂ) • f (h * x)) (c + τ * I) =
      (h : ℂ) ^ (-(τ * I)) • mellin f (c + τ * I) := by
  have h0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [mellin_const_smul, mellin_comp_mul_left f _ hh, smul_smul, ← cpow_add _ _ h0]
  congr 2
  ring

/-- The Mellin derivative on `W^{r,1}_c` (GAPS entry 6.4 (v); synopsis 6.5): if
`g ∈ W^{r,1}_c`, then `Θ_c^k g ∈ X_c` for `k ≤ r` and
`𝓜[Θ_c^r g](c + iτ) = (-iτ)^r 𝓜g(c + iτ)` for every real `τ`. BBMS, Theorem 6.10, p. 130, and
Theorems 6.14–6.15, pp. 132–133. -/
theorem mellin_iterate_mellinDeriv {r : ℕ} {c : ℝ} {g : ℝ → ℂ} (hg : MemMellinSobolev r c g)
    (τ : ℝ) :
    (∀ k ≤ r, MellinConvergent ((mellinDeriv c)^[k] g) c) ∧
      mellin ((mellinDeriv c)^[r] g) (c + τ * I) = (-(τ * I)) ^ r * mellin g (c + τ * I) := by
  sorry

/-- The Mellin derivative off its own line (GAPS entry 6.4 (v); synopsis 6.5): if
`g ∈ W^{r,1}_{c'}` for every `c' ∈ [a, b]`, then for `a < c, ν < b`,
`𝓜[Θ_c^r g](ν + iτ) = (c - ν - iτ)^r 𝓜g(ν + iτ)`. BBMS, Theorem 6.15, p. 133. -/
theorem mellin_iterate_mellinDeriv_of_mem_Ioo {r : ℕ} {a b c ν : ℝ} {g : ℝ → ℂ}
    (hg : ∀ c' ∈ Icc a b, MemMellinSobolev r c' g) (hc : c ∈ Ioo a b) (hν : ν ∈ Ioo a b)
    (τ : ℝ) :
    mellin ((mellinDeriv c)^[r] g) (ν + τ * I) = (c - ν - τ * I) ^ r * mellin g (ν + τ * I) := by
  sorry

end SFIT.Mellin

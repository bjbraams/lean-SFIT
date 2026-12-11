# Project instructions — lean-SFIT

Before working, read and follow [the shared Lean instructions](../lean-codes/AGENTS.common.md),
then apply the project-specific rules below. Resolve that path relative to this file.
Local rules take precedence over the shared defaults. If the shared file is unavailable,
report that fact rather than proceeding without it.

## Build settings

- Lake root: the directory containing this `AGENTS.md`, also called the main project
  directory.
- Build output: `.lake/build-SFIT`; preserve the matching `buildDir` in `lakefile.toml`.
- Ordinary build command: `lake build > /tmp/SFIT-build.log 2>&1`.

## Project

This special functions project formalizes integral transforms with focus on specific
transforms rather than on general theory. The PDF sources are in the References
subdirectory.

The first phase of the project is a prose mathematical inventory of definitions, theorems
and other statements that are appropriate for formalization.

The second phase of the project is Lean formalization. The Lean codes live under `SFIT/`.

## Bibliography

At first the project is bibliographical, not involving any Lean code. Several PDF files
are available in the References subdirectory.

## Dependencies and import layers

In general we follow the style of sibling projects ~/lean-DLMF and ~/lean-SFVK.

Mathlib and TauCeti are allowed throughout the SFIT library, including when filling
existing admissions. Preserve complex branches, normalizations, exceptional parameters
and the meaning of totalized series and integrals when adopting upstream statements.

- lean-DLMF is a Lake path dependency (package `LeanDLMF`, `../lean-DLMF`), approved
  2026-12-11. Use its special functions and transforms (`DLMF.Bessel.besselK`,
  `DLMF.Legendre.*`, `DLMF.AlgebraicAnalytic.*`, `DLMFMathlib.*`, …) with their DLMF
  normalizations instead of local copies; state any other normalization, such as the
  synopsis's Fourier normalization $e^{-2\pi i x\xi}$ or Hilbert kernel $1/(\pi(x-y))$,
  through a conversion theorem. Never copy lean-DLMF code here and never edit lean-DLMF
  from this project. The library search order is Mathlib → pinned TauCeti → lean-DLMF →
  local project code.
- Many lean-DLMF modules import admitted modules. Never cite an admitted lean-DLMF
  declaration (one whose `#print axioms` shows `sorryAx`) anywhere in SFIT, not even in a
  proof that is itself still admitted; state and prove the needed result in SFIT instead.
  Check every cited lean-DLMF declaration with `#print axioms` before using it. An SFIT
  result counts as proved only if its own axiom check shows no `sorryAx`.
- lean-DLMF is built in its own build directory, which SFIT must not write to. Before the
  first SFIT build that imports a lean-DLMF module, run
  `lake build --no-build <DLMF modules>` from this root; if it reports targets that need
  rebuilding, stop and ask rather than letting the SFIT build rebuild them.

## Lean code layout

- The formalization targets are the entries of `GAPS.md`. The Lean code lives under `SFIT/`,
  one directory per area: `Fourier` (synopsis sections 1–3), `Laplace` (4–5), `Mellin` (6–7),
  `Hilbert` (8), `Stieltjes` (9), `Hankel` (10), `IndexTransforms` (11–12),
  `FractionalIntegral` (13), `Radon` (14), `Wavelet` (15), `Weinstein` (16).
- Each area has a foundational layer (files under `SFIT/<Area>/Basic/`, collected by
  `SFIT/<Area>/Basic.lean`), a theorem layer (the other files under `SFIT/<Area>/`), and an
  area umbrella `SFIT/<Area>.lean` importing both. `SFIT.lean` imports every area umbrella.
  Register every new module in its umbrella in the same change that creates it.
- The foundational layer holds, for each central object (transform, kernel, convergence
  predicate, function space), the definition with a docstring stating its convention, domain,
  normalization and junk value, and its basic API: a defining lemma, introduction and
  elimination lemmas, `simp` lemmas, special values, and the bridge to the corresponding
  Mathlib, TauCeti or lean-DLMF object. Only fully proved results go into the foundational
  layer: no `sorry` and no dependence on admitted lemmas. A foundational module may import
  Mathlib, TauCeti, lean-DLMF and other foundational modules, never a theorem-layer module.
- Definitions never depend on `sorry`. The theorem layer may contain admitted statements
  (`sorry`); each admitted statement must be one that was checked for correctness (small
  cases, degenerate parameters, junk values) and must state every hypothesis.
- Imports between areas are allowed in both directions; only the file graph must be acyclic.
  If a definition or lemma is needed below its current file, move it down unchanged rather
  than copying it.
- Files at most 1500 lines (split near 1000), proofs at most 50 lines, lines at most 100
  characters, as in the shared instructions.

## Namespaces and names

In general we follow the style of sibling projects ~/lean-DLMF and ~/lean-SFVK.

- Every declaration under `SFIT/` lives in `SFIT.<Area>` (`SFIT.Laplace`, `SFIT.Hilbert`).
  Never declare a new name in a Mathlib, TauCeti or lean-DLMF namespace, except a dot-notation
  lemma whose namespace is fixed by the head symbol of its conclusion or hypothesis.
- Names follow Mathlib: spelled out, conclusion-first, no source initials, no equation
  numbers, no identifiers of development rounds or agents. One fact per lemma.
- Definitions in the foundational layer carry `@[expose]` and a `_def` or `_apply` lemma.
- Every file starts with the copyright header including `Authors: Bastiaan J Braams`.
- There is no source-tag attribute. Each module docstring and each declaration docstring
  names its `GAPS.md` entry and synopsis item (for example "Synopsis 4.1") and the source
  locator as given in the reference guide of `SYNOPSIS.md`. Never cite a locator that has not
  been read in the source.

## SFIT statement acquisition

- Cover definitions and mathematical theorems in the selected SFIT scope, including
  results stated in prose. Exclude graphical results and application notes.
- Purely numerical results are out of scope: tabulated function values, decimal values of
  zeros, constants or expansion coefficients (for example γ ≈ 0.5772156649). Exact values
  and asymptotic expansions remain in scope. A crude numerical bound may be proved as an
  helper lemma when a proof needs it (for example `γ < 3/5`).
- When a result is already in Mathlib, record a comment and a precise pointer to
  the upstream declaration instead of reproving it locally. Preserve any domain
  or branch differences when distinguishing upstream coverage from missing results.

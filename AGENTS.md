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
- Many lean-DLMF modules import admitted modules. Before relying on a lean-DLMF declaration
  in a completed proof, check it with `#print axioms`; an SFIT result counts as proved only
  if its own axiom check shows no `sorryAx`.
- lean-DLMF is built in its own build directory, which SFIT must not write to. Before the
  first SFIT build that imports a lean-DLMF module, run
  `lake build --no-build <DLMF modules>` from this root; if it reports targets that need
  rebuilding, stop and ask rather than letting the SFIT build rebuild them.

## Namespaces and names

In general we follow the style of sibling projects ~/lean-DLMF and ~/lean-SFVK.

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

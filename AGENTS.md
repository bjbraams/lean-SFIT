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

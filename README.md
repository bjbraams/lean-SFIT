# Special Functions: Integral Transforms

This project formalizes integral transforms in Lean 4, with the emphasis on
specific transforms and their special-function content rather than on
general theory. It follows the sibling special-functions projects
[lean-DLMF](../lean-DLMF/README.md) and lean-SFVK, and builds on the Lean
libraries Mathlib and TauCeti.

The [bibliography](SFIT-bib.md) organizes the subject in ten sections:

- **1. General and multi-transform references**, including the Bateman
  *Tables of Integral Transforms* and Prudnikov–Brychkov–Marichev.
- **2. Fourier transforms.**
- **3. Laplace transforms.**
- **4. Mellin transforms**, including Mellin–Barnes integrals.
- **5. Hilbert and Stieltjes transforms.**
- **6. Hankel and Bessel transforms.**
- **7. Index transforms:** Kontorovich–Lebedev, Mehler–Fock,
  Lebedev–Skalskaya and Olevskii.
- **8. Radon, Abel and integral-geometry transforms.**
- **9. Wavelet transforms.**
- **10. The Weinstein transform.**

## Plan

The first phase is a prose mathematical inventory of the definitions,
theorems and other statements in these sources that are suitable for
formalization, including results stated in prose. Graphical results,
application notes and purely numerical tables are outside its scope; exact
values and asymptotic expansions are within it. Where a result is already in
Mathlib, the inventory records a precise pointer to the upstream
declaration and any difference of domain, branch or normalization.

The second phase is the Lean formalization. The library is in
[SFIT/](SFIT/), with public entry point [SFIT.lean](SFIT.lean). All project
declarations use namespace `SFIT`.

## Build

Build from the project root with `lake build > /tmp/SFIT-build.log 2>&1`.
The Lean build depends on Mathlib and TauCeti, and on the sibling project
[lean-DLMF](../lean-DLMF/README.md) as a Lake path dependency for its special
functions and transforms; the toolchain and dependency pins are recorded in [lakefile.toml](lakefile.toml),
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
Contributor and agent instructions are in [AGENTS.md](AGENTS.md).

## References

Local copies of most of the bibliography are kept in a `References`
directory, which is not distributed with the repository.

## License

Released under the Apache 2.0 license; see [LICENSE](LICENSE).

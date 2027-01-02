# Frohmanian Tether: verified architecture and obstructions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23972602.svg)](https://doi.org/10.5281/zenodo.23972602)

[![Kernel certificate](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![Lean header](https://github.com/BenFrohman/./actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/lean-header.yml) [![Lean](https://github.com/BenFrohman/./actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/lean.yml) [![truth-gate](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


## Current official CI kernel certificate

[certificates/kernel-certificate-run48294323656-96298880/](certificates/kernel-certificate-run48294323656-96298880/) holds the unmodified CI artifact from [run 48294323656](https://github.com/BenFrohman/frohmanian-tether-verified/actions/runs/48294323656) on commit `96298880` (main), whose Lean sources match this branch. Quoted from its files:
- `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- `Build completed successfully (8296 jobs).`
- `RESULT: 0 hits`
- `AUDIT PASS: 723 theorems in 30 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- `RESULT: 32 of 32 modules replayed through the kernel, 0 failures`

The earlier certificate files in `certificates/` (run 43937815391) are kept unchanged as history.

## Kernel certificate

[certificates/CERTIFICATE.md](certificates/CERTIFICATE.md): commit `d8d8164`, `leanprover/lean4:v4.30.0-rc1`. `lake build` passes; the sorry/axiom scan finds 0 hits; **659 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`**; 31 of 31 modules replayed through the kernel, 0 failures ([CI run](https://github.com/BenFrohman/frohmanian-tether-verified/actions/runs/43937815391)).

Lean 4 (v4.30.0-rc1, Mathlib v4.30.0-rc1) formalization that maps the claims of the technical
compilation *The Frohmanian Symplectic Tether: Architecture, Reduced Jacobi Identity, and the
Frohmanian Curve* (Zenodo record 23942466) to machine-checked theorems. Each claim ends up as
proved, conditional, refuted or not formalized. **This repository makes no Clay
Millennium claim.**

## Build

    lake build                                # 2684 jobs, no `sorry`
    lake env lean scripts/AxiomAudit.lean     # 37 key theorems; only propext / Classical.choice / Quot.sound

## Status table (see `FTVerified/Paper.lean`)

| PDF claim (page) | Status | Lean |
|---|---|---|
| C1/C3 locality, self-pairing ≤ 0 (p6) | PROVED | `frohmanianTether_self_nonpos`, `tetherKernel_self_nonpos` |
| C2 degeneracy on kinetic energy (p6–7) | PROVED | `frohmanianTether_degenerate`, `tetherKernel_degenerates_on_kinetic_energy` |
| C3 negative feedback, coefficient fixed (p6) | CONDITIONAL (finite-dim, Route A) | `frohmanianTether_feedback`, `feedback_fixes_coefficient`, `routeA_determines_kappa` |
| C4/C5 uniqueness (p6) | CONDITIONAL (admissible class) | `uniqueness_of_minimal_metric_tether` |
| Tether damps the energy budget (p3, p10) | REFUTED | `ObstructionAudit.flow_contribution_zero_of_C2`, `bilin_kernel_of_nonpos_of_self_zero`, `energy_conservation_not_C2` |
| Chevalley–Eilenberg d²B = 0 (p6) | CONDITIONAL (coboundary); symmetric part not a cochain | `CE.d2_d1`, `CE.cocycle_of_coboundary`, `CE.symPart_not_cochain` |
| 9-term Jacobi expansion (p8) | PROVED | `jacobiator_nine_terms`, `jacobi_iff_mixed_cancel`, `FieldJacobi.jacT_eq_mixedSum`, `FieldJacobi.jacF_eq_zero` |
| Jacobi vanishes on the reduced orbit (p3, p8, p11) | REFUTED | `JacobiWitness.tethered_jacobiator_ne_zero`, `FieldJacobi.shearY_jacobi_fails_transverse` (+ `divFree_aZ`); bracket is metriplectic, `FieldMetriplectic.dissF_nonpos` |
| Jacobi in special cases | CONDITIONAL | `jacobiator_eq_zero_of_central`, `FieldJacobi.shearY_jacobi_holds`, `tethered_jacobi_identity` (vanishing assumed) |
| Shear counterexample ⇒ reduced orbit necessary (p7–8) | PARTLY REFUTED | `shearX_jacobi_fails`, `not_divFree_uX`, `Shear.shear_divFree` |
| Independent majorant, quartic absorption (p9) | CONDITIONAL (ODE inequality assumed) | `comparison_bound`, `layer2_bound`, `Riccati.tethered_ceiling`, `Riccati.riccati_blowup` |
| Negative feedback at maxima (p9–10) | CONDITIONAL (pointwise) | `viscous_nonpos_at_max`, `periodic_exists_max` |
| Clay-standard global regularity (p1, p3, §7) | CONDITIONAL only | `frohmanian_symplectic_tether_theorem(_global)` (open hypotheses) |
| Alain's Curve (§2); Frohmanian Curve J_red = 0 (§4); §5 representations; explicit majorant ODE | NOT FORMALIZED | none; the PDF gives no explicit J_red |

## Provenance

Files are copied unchanged except for `import` paths:

* `FTVerified/May/*` from `BenFrohman/frohmanian-symplectic-tether-may-form` @ `878b311`
  (`TetherMayForm/*`); includes the transitive dependencies of `Final`.
* `FTVerified/Sdiff/*` from `BenFrohman/frohmanian-tether-geometric` (formerly sdiff), branch
  `gateaux-pairing` @ `9e40ae7`: `ObstructionAudit` and its imports `SymplecticTether`,
  `ArnoldGeometric`, `NS_Equations`, `ForMathlib/Projection`.
  Note: `SymplecticTether.reduced_pairing_of_unmodified_and_tether` carries a `hweight`
  hypothesis that is unsatisfiable as discussed in the source repo's `HWEIGHT_OBSTRUCTION.md`.
* New: `FTVerified/Paper.lean`, `scripts/AxiomAudit.lean`.

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). License: Apache-2.0.

## Paper

`paper/frohmanian-tether-verified.pdf` (source `paper/frohmanian-tether-verified.tex`) reports only the
proved/conditional results above and states the refuted and unformalized claims as such.

## Copyright and license

Copyright 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0; see `LICENSE`, `NOTICE`, `AUTHORS`, `CITATION.cff`.

## License and attribution

This work is licensed under the Apache License 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). Any use, reproduction, or redistribution, in whole or in part, must retain the NOTICE file and credit Benjamin Stanley Frohman as the author. If you use this work in a publication, please cite it (see [CITATION.cff](CITATION.cff) / the Zenodo DOI).

## Zenodo records: current versions

Zenodo records cited above or linking to this repository, with their concept DOI and the current version on Zenodo. Version DOIs cited elsewhere in this README for a specific earlier version are left as they were.

- The Truth Gate: Locking Lean Formalizations to Their Papers' Exact Claims: concept DOI (all versions) [10.5281/zenodo.24296029](https://doi.org/10.5281/zenodo.24296029); current version 1.0.2 (2026-12-03) [10.5281/zenodo.24810506](https://doi.org/10.5281/zenodo.24810506).
- Failure of Antisymmetry and of the Cyclic Jacobi Identity for a Specified Finite-Fourier Tethered Operation (Companion paper II): concept DOI (all versions) [10.5281/zenodo.24145334](https://doi.org/10.5281/zenodo.24145334); current version 1.1 (2026-11-11) [10.5281/zenodo.24145335](https://doi.org/10.5281/zenodo.24145335).
- A Restricted Jacobi Identity (Elementary Checked Boundary Case) for the Field-Level Tethered Bracket on the Divergence-Free Shear Class (Companion paper I): concept DOI (all versions) [10.5281/zenodo.24145328](https://doi.org/10.5281/zenodo.24145328); current version 1.1 (2026-11-11) [10.5281/zenodo.24145329](https://doi.org/10.5281/zenodo.24145329).
- The Jacobi identity for the Lie–Poisson bracket on the regular dual of sdiff(T^3), with every cancellation displayed: concept DOI (all versions) [10.5281/zenodo.24145326](https://doi.org/10.5281/zenodo.24145326); current version 1.1 (2026-11-11) [10.5281/zenodo.24145327](https://doi.org/10.5281/zenodo.24145327).
- The Frohmanian Tether: A Machine-Checked Audit of Its Architecture and Obstructions: concept DOI (all versions) [10.5281/zenodo.23972601](https://doi.org/10.5281/zenodo.23972601); current version (2026-11-05) [10.5281/zenodo.23972602](https://doi.org/10.5281/zenodo.23972602).

## Citation

Please cite [CITATION.cff](CITATION.cff) and the published Zenodo record: [10.5281/zenodo.23972602](https://doi.org/10.5281/zenodo.23972602).

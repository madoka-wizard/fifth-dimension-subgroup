# Development

## Reproducible environment

`lean-toolchain` selects Lean v4.24.0. `lakefile.toml` selects Mathlib v4.24.0,
and `lake-manifest.json` records its exact revision and transitive dependencies.
Keep these files together when copying or using the library.

```sh
lake exe cache get
lake build
```

The default targets include both public libraries and the three audit modules.
No external group-theory package is required.

## Public imports

- `import GammaFour` exposes the unrestricted inclusion and its supporting
  results, together with the compiled main-result formulations.
- `import Tahara` exposes Tahara's representation theorem.
- Focused imports can be used to avoid unrelated parts of the development.
  For example, `GammaFour.FiniteApproximation` contains the finite-quotient
  theorem, and `Tahara.FiniteSums` contains finite-index summation lemmas.

The public roots do not import the audit commands. Audits remain required
build targets rather than part of a downstream user's mathematical imports.

## Focused checks

```sh
lake build GammaFour.MainResults
lake env lean Tahara/Audit.lean
lake env lean GammaFour/Audit.lean
lake env lean GammaFour/GeneralAudit.lean
```

`Tahara.AuditSupport` implements the shared axiom check. Its whitelist is
`propext`, `Classical.choice`, and `Quot.sound`; encountering any other axiom
fails elaboration. The individual audit modules choose the declarations to
check and print the relevant types and axiom lists.

`GammaFour/MainResults.lean` supplies compiled versions of the README's
principal statements, including the expanded interpretation of the fifth
dimension subgroup.

## Conventions and shared lemmas

- Use `Tahara.gamma` or its abbreviation `GammaFour.gamma` for positive
  mathematical indexing. Mathlib's `lowerCentralSeries` starts at zero.
- `Tahara.commR` is the paper commutator. `Tahara.commR_eq_mathlib` is the
  bridge to Mathlib's convention.
- Use `GammaFour.CentralSeries` for surjective maps and lower-central
  quotients; the finite-approximation proof shares this API.
- Use `dimensionSubgroup_le_of_quotient_eq_bot` for the quotient-kernel step.
- `Tahara.BasicProducts` contains general word-count and block-order lemmas.
- `Tahara.FiniteSums` contains index-only calculations. It does not import
  the coordinate-presentation proof.

When changing a shared definition, build its dependents and run the complete
default build before committing. Keep proof assumptions visible in theorem
statements, and update the compiled main-result formulations when public
statements change.

## Repository contents

Track Lean sources, English documentation, the Lake configuration, and the
pinned dependency manifest. Build products and downloaded dependencies under
`.lake/` are excluded by `.gitignore`. Machine-specific logs and scratch
checks do not belong in the repository.

# Integral dimension subgroups in Lean 4

This project formalizes the inclusion

$$
D_5(G) \subseteq \gamma_4(G)
$$

for every group. Here the dimension subgroup is defined over the integral
group ring, and the lower central series uses positive mathematical
indexing. The proof combines a formalized representation theorem of Tahara,
an integral lifting argument for finite groups, and a reduction from arbitrary
groups to finite quotients.

The proof was found by Maksim Marchenko.

The project is pinned to Lean and Mathlib **v4.24.0**. Its only external
Lean dependency is Mathlib.

## Build

Install [Elan](https://github.com/leanprover/elan), then run from the project root:

```sh
lake exe cache get
lake build
```

The default build checks both libraries, the compiled main-result statements,
and all three axiom audits. The source contains no `sorry` declarations.
The audited results depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Main proven results

The principal statements below are restated in the compiled file
[`GammaFour/MainResults.lean`](GammaFour/MainResults.lean).

### The fifth dimension subgroup

- **Every group:** `GammaFour.dimension_five_le_gamma_four G` proves
  $D_5(G) \subseteq \gamma_4(G)$, with only a `Group G` instance.
- **Class at most three:** `GammaFour.dimension_five_eq_bot_of_class_three G`
  proves $D_5(G)=1$ when $\gamma_4(G)=1$.
- **Finite groups:** `GammaFour.dimension_five_le_gamma_four_finite G` is the
  finite-group theorem used by the unrestricted proof. It constructs the
  needed coordinates and handles the Sylow subgroups internally.

### Tahara's representation theorem

`Tahara.tahara_theorem C` proves the equivalence

$$
g\in D_5(G)
\quad\Longleftrightarrow\quad
\exists P,\; \operatorname{Admissible}(C,P)\ \land\ w(C,P)=g.
$$

Its hypotheses are a finite group, $\gamma_5(G)=1$, and valid cyclic-coordinate
data `C : Tahara.CyclicCoordinates G`. The word and the fourteen arithmetic
conditions are defined in [`Tahara/Specification.lean`](Tahara/Specification.lean).
The theorem proves both directions. The unrestricted inclusion does not
require coordinate data from the caller.

### Finite approximation

`GammaFour.FiniteApproximation.finite_normal_separator` proves that every
nonidentity element of a finitely generated nilpotent group survives in a
finite quotient. This result is proved in the project from Mathlib's
structure theorem for finitely generated abelian groups and elementary
lower-central-series arguments.

## Definitions and usage

| Mathematical object | Lean declaration | Source |
| --- | --- | --- |
| Integral group ring $\mathbb Z[G]$ | `Tahara.ZG G` | [`Tahara/GroupRing.lean`](Tahara/GroupRing.lean) |
| Augmentation difference $g-1$ | `Tahara.delta G g` | [`Tahara/GroupRing.lean`](Tahara/GroupRing.lean) |
| Augmentation power $I^n$ | `Tahara.AugPow G n` | [`Tahara/GroupRing.lean`](Tahara/GroupRing.lean) |
| Integral dimension subgroup $D_n(G)$ | `GammaFour.dimensionSubgroup G n` | [`GammaFour/Dimension.lean`](GammaFour/Dimension.lean) |
| Lower central term $\gamma_n(G)$ | `GammaFour.gamma G n` | [`GammaFour/Conventions.lean`](GammaFour/Conventions.lean) |
| Cyclic coordinates and admissible parameters | `Tahara.CyclicCoordinates`, `Tahara.AdmissibleExplicit` | [`Tahara/Specification.lean`](Tahara/Specification.lean) |
| Finite support for dimension membership | `GammaFour.exists_finitely_generated_dimension_witness` | [`GammaFour/FiniteGeneration.lean`](GammaFour/FiniteGeneration.lean) |

For positive degrees, $D_n(G)$ consists of the elements whose augmentation
difference belongs to $I^n$. The augmentation powers are the integral spans
of products of exactly $n$ group differences. The degree-zero convention is
$D_0(G)=G$.

`gamma G n` means Mathlib's `lowerCentralSeries G (n - 1)`, so
$\gamma_1(G)=G$ and $\gamma_4(G)$ is `lowerCentralSeries G 3`.
The paper commutator is $[a,b]=a^{-1}b^{-1}ab$; its relation to Mathlib's
commutator convention is proved in `Tahara.GroupCalculus`.

```lean
import GammaFour

example (G : Type*) [Group G] :
    GammaFour.dimensionSubgroup G 5 ≤ GammaFour.gamma G 4 :=
  GammaFour.dimension_five_le_gamma_four G
```

Use `import Tahara` for the representation theorem alone. Focused imports
such as `GammaFour.General` and `GammaFour.FiniteApproximation` are also
available. Public library roots do not import the audit commands; the
default build still runs the audits explicitly.

## Project layout

```text
Tahara.lean                         public representation-theorem library
Tahara/GroupRing.lean               integral group ring and augmentation powers
Tahara/Collector.lean               weighted word collection
Tahara/CyclicCollector.lean         collection in cyclic lower-central coordinates
Tahara/I3Basis.lean                 integral basis of the third augmentation power
Tahara/Phi.lean, PhiMap.lean         the coordinate map
Tahara/Psi.lean, Presentation.lean   its inverse and the relation presentation
Tahara/Admissibility.lean           explicit parameter conditions
Tahara/Recovery.lean, Word.lean     recovery of group words
Tahara/Main.lean                   Tahara's representation theorem
Tahara/FiniteSums.lean              shared finite-index calculations
GammaFour.lean                     public dimension-subgroup library
GammaFour/MainResults.lean         compiled summary of the principal statements
GammaFour/IntegerDiagonalization.lean  integral Smith-normal-form input
GammaFour/MatrixLift.lean           integral lifting witness
GammaFour/Parity*.lean, EvenLift.lean  the 2-primary correction
GammaFour/WordCollection.lean       collection of admissible Tahara words
GammaFour/Main.lean                the finite-group inclusion
GammaFour/FiniteGeneration.lean    reduction to finitely generated subgroups
GammaFour/FiniteApproximation.lean finite quotients of nilpotent groups
GammaFour/General.lean             the unrestricted inclusion
Tahara/Audit.lean                  representation-theorem axiom audit
GammaFour/{Audit,GeneralAudit}.lean finite and unrestricted axiom audits
docs/Proof.md                     mathematical proof map
docs/Development.md               build and maintenance notes
```

See the [proof map](docs/Proof.md) for the mathematical dependencies and the
[development notes](docs/Development.md) for focused checks.

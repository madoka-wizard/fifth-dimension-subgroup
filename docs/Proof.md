# Proof map

The project proves $D_5(G)\subseteq\gamma_4(G)$ for an arbitrary group and
also retains the full finite-group representation theorem used in the proof.
All dimension subgroups are integral.

## The unrestricted reduction

[`GammaFour/General.lean`](../GammaFour/General.lean) joins three independent
pieces of the argument. The theorem
`dimension_five_le_gamma_four_of_finite` states the conditional reduction
explicitly; the main theorem applies it to the proved finite-group case.

1. Pass to $Q=G/\gamma_4(G)$. Functoriality sends an element of $D_5(G)$ to
   $D_5(Q)$, and $\gamma_4(Q)=1$.
2. If $g\in D_5(Q)$, a finite augmentation witness places $g$ in $D_5(H)$ for
   a finitely generated subgroup $H\leq Q$. The subgroup still has class at
   most three.
3. If $g\ne1$ in $H$, residual finiteness supplies a finite quotient in which
   it remains nontrivial. This quotient has class at most three, while the
   finite-group theorem forces its fifth dimension subgroup to be trivial.
   This contradiction shows that $D_5(Q)=1$.

The final step back to $G$ is the general quotient-kernel lemma
`dimensionSubgroup_le_of_quotient_eq_bot`. The same lemma is used in the
finite-group reduction; no separate quotient argument is needed.

### Finite augmentation witnesses

[`GammaFour/FiniteGeneration.lean`](../GammaFour/FiniteGeneration.lean) uses
the definition of an augmentation power as a span. Each spanning product
uses a finite list of group elements. Induction over a linear combination
collects those lists into one finite generating set; addition uses the union
of two such sets.

After adding the element under consideration to that set, the injective map
$\mathbb Z[H]\to\mathbb Z[Q]$ identifies its lifted augmentation difference
with the witness. This proves membership in $D_n(H)$ for every positive
$n$, rather than just for degree five.

### Residual finiteness

[`GammaFour/FiniteApproximation.lean`](../GammaFour/FiniteApproximation.lean)
proves residual finiteness by induction on the nilpotency class.

The abelian base case uses Mathlib's decomposition of a finitely generated
abelian group into free and finite cyclic coordinates. A nonzero finite
coordinate already gives a finite character. A nonzero integer coordinate
is detected by reduction modulo an integer larger than its absolute value.

For the inductive step, let $A$ be the final central layer. First prove that
$A$ is finitely generated: lift generators of the preceding layer modulo
$A$ and bracket them with generators of the whole group. Centrality makes
these brackets multiplicative in both inputs.

Choose a finite-index subgroup of $A$ avoiding the element when it lies in
$A$. Intersect the inverse images of this subgroup under the finitely many
central commutator homomorphisms. The resulting subgroup $U$ has finite
index, and an appropriate central quotient of $U$ has smaller nilpotency
class. The induction hypothesis supplies a separator there. Lifting it to
$U$, and then to the ambient group, preserves finite index. Finally take a
normal core to obtain an actual finite quotient.

The shared lower-central-series map and quotient results are in
[`GammaFour/CentralSeries.lean`](../GammaFour/CentralSeries.lean).

## The finite-group argument

The finite case is exported by
`GammaFour.dimension_five_le_gamma_four_finite` in
[`GammaFour/Main.lean`](../GammaFour/Main.lean).

- Quotient by $\gamma_4(G)$ and decompose the resulting finite nilpotent
  group into its Sylow subgroups.
- Construct cyclic coordinates in each finite primary group. These are
  genuine coordinates on the lower-central quotients; no arithmetic witness
  is assumed as extra group data.
- Apply Tahara's representation theorem to write a fifth-dimension element
  as an admissible word.
- In class at most three, the higher blocks vanish and the remaining word
  reduces to triple-commutator corrections.
- Construct an integral matrix lift. Smith normal form supplies invertible
  changes of basis over the integers. No rational division is used to infer
  an integral solution.
- For odd primes, the correction exponents vanish by divisibility. For the
  prime two, the parity-elimination argument constructs the additional even
  coefficients needed to kill the corrections.

The lifting and parity statements are proved as arithmetic lemmas before
being applied to group coordinates.

## Tahara's representation theorem

The independent library `Tahara` treats finite groups satisfying
$\gamma_5(G)=1$ with valid cyclic-coordinate data.

| Stage | Files | Role |
| --- | --- | --- |
| Group ring | `GroupRing`, `GroupCalculus`, `WeightedIdentities` | Define augmentation powers and prove the weighted identities. |
| Collection | `Certificate`, `Collector`, `CyclicCollector` | Collect words while preserving their value and weight. |
| Integral bases | `BasicProductBasis`, `I3Basis` | Construct actual integral bases, rather than assuming a presentation. |
| Coordinate presentation | `Phi`, `PhiMap`, `RelationSoundness`, `Psi`, `Presentation` | Prove that the kernel is generated by the seven relation families. |
| Explicit parameters | `FiniteSums`, `Admissibility`, `Parameters` | Translate coordinate equations into the fourteen arithmetic conditions. |
| Group recovery | `Recovery`, `Word`, `Main` | Recover the represented group element and prove both directions of the equivalence. |

The detailed collection and relation calculations are retained because they
establish the integral presentation. Generic word counts, ordering of word
blocks, finite sums, and quotient functoriality are factored into reusable
lemmas instead of repeated inside those calculations.

## Foundations

The default build audits the final representation theorem, the finite-group
inclusion, the unrestricted inclusion, and selected supporting constructions.
The checks use Lean's transitive axiom collector and permit only `propext`,
`Classical.choice`, and `Quot.sound`. The unrestricted audit also checks a
statement with the dimension-subgroup and lower-central-series aliases
expanded explicitly.

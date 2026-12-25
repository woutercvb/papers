# The stability threshold for colouring reconfiguration

Lean 4 formalization of the proofs in W. Cames van Batenburg's paper of the same title. The two main results are:

(i) For each $\Delta \ge 1$, the largest stability threshold among graphs with maximum degree $\Delta$ is precisely the maximum of $\Delta+2$ and $2\Delta-1$.

(ii) For every $\Delta\ge 4$ and $\Delta+2\le k\le 2\Delta-2$, there are connected regular examples of graphs $G$ with a perfect matching and reconfiguration diameter strictly greater than $3|V(G)|/2$.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and Mathlib to **v4.24.0**. The first command downloads the compiled dependencies. The last command prints the axiom dependencies of the principal results and checks every declaration in the `Stability` namespace against the allowlist `propext`, `Classical.choice`, and `Quot.sound`. The project disables implicit variable creation and has no proof placeholders or additional axioms. The workflow under `.github/workflows` at the repository root runs the same build and audit on pushes and pull requests.

## Reading the results

Start in [Main.lean](Stability/Main.lean). To inspect statements interactively, create a Lean file in the project root containing

```lean
import Stability

#check Stability.theorem1
#check Stability.theorem2
#check Stability.stable_diameter
#check Stability.lemma4
#check Stability.Gadget.lemma5
#print axioms Stability.theorem1
```

All names in the table are relative to the `Stability` namespace.

| Paper | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `theorem1`, `extremal` | [Main](Stability/Main.lean) |
| Theorem 2 | `theorem2` | [Main](Stability/Main.lean) |
| Lemma 3 | `lemma3` | [Lower](Stability/Lower.lean) |
| Lemma 4 | `lemma4`, `list_distance` | [Upper](Stability/Upper.lean), [Reconfiguration](Stability/Reconfiguration.lean) |
| Claim 1 | `tight`, `claim1_cycle` | [Walk](Stability/Walk.lean), [Alternation](Stability/Alternation.lean) |
| Claim 2 | `claim2` | [Block](Stability/Block.lean) |
| Lemma 5 | `Gadget.perfect`, `Gadget.lemma5` | [Obstruction](Stability/Obstruction.lean) |
| Section 5, regular examples | `family`, `unbounded_family` | [Family](Stability/Family.lean) |
| Triangle-free, 2-degenerate remark | `sparse_threshold` | [Sparse](Stability/Sparse.lean) |

## Definitions and conventions

* [Core](Stability/Core.lean) defines finite simple graphs using a symmetric irreflexive adjacency relation on a finite type. A matching is an involution. Its non-fixed points are the matched vertices. The definition of $\mu$ maximizes their number and divides by two. The proof `Matching.even` justifies the division.
* Ordinary $k$-colourings take values in `Fin k`. Lists are arbitrary finite subsets of a colour type. One step changes exactly one vertex. A `Walk` records a count at each vertex, and its length is the sum of those counts. [Reconfiguration](Stability/Reconfiguration.lean) proves equivalence with ordinary walks of that length in the graph of proper colourings.
* [Diameter](Stability/Diameter.lean) uses the least uniform bound on walk lengths, with value $\infty$ when no finite bound exists. Under this convention a graph with no colourings has diameter zero. The threshold is the least positive palette size from which the diameter always equals $|V|+\mu$. The class threshold is the supremum of these thresholds. The proof exhibits a greatest element.
* `degreeClass D` means maximum degree exactly $D$. The stable-diameter theorem only needs an upper bound on the degree. [FiniteDistance](Stability/FiniteDistance.lean) separately proves finiteness for $k\ge D+2$.
* Fractions in lower bounds are cleared by multiplication. In Theorem 2 the equality $|V|=2\mu$ makes the natural-number quotient $3|V|/2$ exact.

## How the proofs follow the paper

**Section 2.** [Critical](Stability/Critical.lean) and [Swap](Stability/Swap.lean) prove the required case of Brooks' theorem directly. In a minimal obstruction the matching pairs give a symmetry. Precolouring nonadjacent vertices alike first rules out incomplete cross-edges between adjacent pairs, then forces the component to be complete. [Switch](Stability/Switch.lean) finds the three matched pairs and implements the paper's replacement by $xy',x'z,yz'$. Minimizing the number of saturated swap-graph vertices handles disconnected graphs. The final count sums over both endpoints of each matched edge. The parity proof and the lower bound share the identity `Matching.paired_sum`.

**Section 3.** [Cover](Stability/Cover.lean) derives the bipartite matching needed for a minimum cover from finite Hall, and minimizes the number of leaves among minimum covers. [Moves](Stability/Moves.lean) and [Process](Stability/Process.lean) prove the two recolouring cases on the cover and finish its independent complement. [Upper](Stability/Upper.lean) keeps fixed vertices in the ambient graph. Properness forbids the colours on those neighbours, implementing the list restriction in the paper. The proof processes all components of a chosen colour with at least three vertices in one induction step. The move `set_target` also proves finiteness in the wider connectivity range.

**Section 4.** [Construction](Stability/Construction.lean) and [Geometry](Stability/Geometry.lean) use zero-based indices, with $k=n+1$ locally and centre index $n$. A slot consists of a permutation and an index. The three layers `x`, `y`, and `z` give $3k\cdot k!$ vertices in total. [Cycles](Stability/Cycles.lean) orders the slots carrying each ordered label cyclically. The two alternating perfect matchings force equality of counts on each label. [Tournament](Stability/Tournament.lean) proves existence of a Hamilton path by insertion. [Block](Stability/Block.lean) splits the walk at the first and last changes of the centre. Backward induction shows that all path vertices still have their initial colours at the first change. Forward induction shows that they have their final colours at the last change. The covering condition then rules out a single intermediate colour.

**Section 5.** [Connected](Stability/Connected.lean) proves connectivity using the equivalent condition that every predicate constant across edges is constant everywhere. [Regular](Stability/Regular.lean) joins opposite copies at cyclic offsets and reverses the endpoint colourings on one side. [Family](Stability/Family.lean) restricts each global walk to every copy and sums the resulting lower bounds. The parameter `q` in `family` is the paper’s $m$. Each of the $2m$ copies contributes at least one extra move.

**Remark.** At $k=2D-2$ the alternating choice of neighbours already fills all $D-1$ spokes. [Sparse](Stability/Sparse.lean) uses this same choice to prove triangle-freeness and gives a deletion order for 2-degeneracy.

Background results on mixing and the open problems are outside the formalization.

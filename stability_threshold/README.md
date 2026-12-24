# The stability threshold for colouring reconfiguration

**W. Cames van Batenburg**

[Lean 4 project](lean/) · [Main proofs](lean/Stability/Main.lean)

This is a formalization in Lean of the paper [The stability threshold for colouring reconfiguration](thestabilitythreshold.pdf).
The ReadMe file that you are currently reading has been lightly edited by the author, but the rest of the Lean formalization has been entirely AI-generated, only based on the .pdf file of the final version of the manuscript that was submitted to arXiv on December 24th 2026.

Summary of the results: Suppose we are given a graph $G$ and an integer $k$. The reconfiguration graph $R_k(G)$ is the graph that has the proper $k$-colourings of $G$ as vertices, two of which are adjacent if and only if they differ on precisely one vertex of $G$. The \emph{stability threshold} of a graph $G$ is defined as the least integer $k(G)$ such that the reconfiguration graph of proper $k$-colourings of $G$ has the same diameter for all $k\ge k(G)$. For every $\Delta \ge 3$, it is shown that the largest stability threshold among graphs with maximum degree $\Delta$ is precisely $2\Delta-1$. We also show that there exist $n$-vertex $\Delta$-regular graphs $G$ with matching number $\mu$ for which $n+\mu=\frac{3n}{2}$ and the diameter of $R_{2\Delta-2}(G)$ is strictly larger than $\frac{3n}{2}$, thus disproving a conjecture of Cambie, Cranston and the author.


Theorem 1 and Theorem 2 below are the statements of the main results of the paper.

## Theorem 1 — The exact stability threshold

The stability threshold of $G$ is the least positive integer $t$ such that $\text{diam} R_k(G)=n+\mu$ for every $k\ge t$.
For every $\Delta\ge 1$, the largest stability threshold among finite simple graphs of maximum degree exactly $\Delta$ is

$$
\boxed{\max\{\Delta+2,\,2\Delta-1\}}.
$$

The same maximum holds for $\Delta$-regular graphs. A connected $\Delta$-regular graph attains it.

<details>
<summary>Lean statement of Theorem 1 and the attainment result</summary>

```lean
theorem theorem1 (D : ℕ) (hd : 0 < D) :
    classThreshold (degreeClass D) = max (D+2) (2*D-1) ∧
    classThreshold (regularClass D) = max (D+2) (2*D-1)
```

Here `cutoff D` denotes `max (D+2) (2*D-1)`.

```lean
theorem extremal (hd : 0 < D) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Connected G ∧ Regular G D ∧ threshold G = cutoff D
```

[Read the proofs in Lean](lean/Stability/Main.lean)

</details>

## Theorem 2 — Examples below the threshold

For every $\Delta\ge 4$ and $\Delta+2\le k\le 2\Delta-2$, there exists a connected $\Delta$-regular graph $G$ with a perfect matching for which

$$
n+\mu(G)=\frac{3n}{2}<\text{diam}R_k(G)<\infty.
$$

<details>
<summary>Lean statement of Theorem 2</summary>

```lean
theorem theorem2 (hd : 4 ≤ D) (lo : D+2 ≤ k) (hi : k ≤ 2*D-2) :
    ∃ (V : Type) (_ : Fintype V) (G : Graph V),
      Connected G ∧ Regular G D ∧ Perfect G ∧
      3 * Fintype.card V / 2 = Fintype.card V + mu G ∧
      ↑(3 * Fintype.card V / 2 : ℕ) < diameter G k ∧ diameter G k < ⊤
```

The symbol `⊤` denotes infinite diameter.

[Read the proof in Lean](lean/Stability/Main.lean) · [Construction of arbitrarily large examples](lean/Stability/Family.lean)

</details>

The excerpts use the `Stability` namespace and the variables `{D k : ℕ}` from the source file. The [project guide](lean/README.md) maps the paper’s lemmas to Lean declarations and explains how to check the proofs.

# Papers and Lean formalizations

## The stability threshold for colouring reconfiguration

**W. Cames van Batenburg**

[Lean 4 project](stability-threshold/lean/) · [Main proofs](stability-threshold/lean/Stability/Main.lean)

A recolouring step changes the colour of one vertex while keeping the colouring proper. The graph $R_k(G)$ has the proper $k$-colourings of $G$ as vertices and these steps as edges. Write $n=|V(G)|$ and let $\mu(G)$ be the maximum size of a matching.

### Theorem 1 — The exact stability threshold

The stability threshold of $G$ is the least positive integer $t$ such that $\operatorname{diam} R_k(G)=n+\mu(G)$ for every $k\ge t$.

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

[Read the proofs in Lean](stability-threshold/lean/Stability/Main.lean)

</details>

### Theorem 2 — Examples below the threshold

For every $\Delta\ge 4$ and $\Delta+2\le k\le 2\Delta-2$, there exists a connected $\Delta$-regular graph $G$ with a perfect matching for which

$$
n+\mu(G)=\frac{3n}{2}<\operatorname{diam}R_k(G)<\infty.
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

A perfect matching makes the number of vertices even, so the division by two is exact. The symbol `⊤` denotes infinite diameter.

[Read the proof in Lean](stability-threshold/lean/Stability/Main.lean) · [Construction of arbitrarily large examples](stability-threshold/lean/Stability/Family.lean)

</details>

The excerpts use the `Stability` namespace and the variables `{D k : ℕ}` from the source file. The [project guide](stability-threshold/lean/README.md) maps the paper’s lemmas to Lean declarations and explains how to check the proofs.

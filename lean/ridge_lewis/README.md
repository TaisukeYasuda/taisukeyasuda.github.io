# Ridge Lewis Weights for ℓp Subspace Approximation: Lean formalization

A Lean 4 formalization of results from [Ridge Lewis Weights for ℓp Subspace Approximation](https://taisukeyasuda.github.io/docs/papers/ai/ridge_lewis.pdf). The formalization was written by Grok 5.

## Results

The definitions are in [`RidgeLewis/Defs.lean`](RidgeLewis/Defs.lean). Throughout, $p \ge 1$, $\lambda > 0$, and the rows are nonzero.

| File | Paper | Statement |
| --- | --- | --- |
| [`Exist.lean`](RidgeLewis/Exist.lean) | Proposition 2.1 | Ridge Lewis weights exist and are unique. |
| [`Mass.lean`](RidgeLewis/Mass.lean) | Theorem 1.2 | $\sum_i w_i \le \max\{1, p/2\} \dim F + \mathrm{cost}(F)/\lambda$ for every subspace $F$. |
| | Lemma 2.4 | The mass inequality for arbitrary weights when $p \ge 2$. |
| [`Bicriteria.lean`](RidgeLewis/Bicriteria.lean) | Theorems 1.3, 3.1 | The head of the Gram matrix is a bicriteria solution. |
| | Corollary 1.4 | The mass is comparable to $\min_F (\dim F + \mathrm{cost}(F)/\lambda)$. |
| | Proposition 3.3 | The weights bound the sensitivities. |
| [`Geom.lean`](RidgeLewis/Geom.lean) | Lemmas 2.7, 2.8 | Geometry and domination for one-sided weights. |
| [`Online.lean`](RidgeLewis/Online.lean) | Theorem 5.2, Lemma 5.4 | Mass, one-sidedness, and domination for online weights at a fixed scale. |
| [`Adaptive.lean`](RidgeLewis/Adaptive.lean) | Lemmas 5.8, 5.9, Proposition 5.10 | The certificate and the mass bound $O(k\log(n\kappa))$ for adaptive online weights. |
| [`Coreset.lean`](RidgeLewis/Coreset.lean) | Theorem 4.5, Corollary 5.6 | For $p = 1$, offline and fixed-scale online coresets of expected size $\tilde O(k/\varepsilon^2)$. |

## Differences from the paper

- The proofs work with quadratic forms and avoid matrix square roots. For $p \ge 2$, the mass inequalities use the same split as for $p < 2$ instead of Ky Fan's principle.
- For $p > 2$, existence comes from maximizing $\log\det M(w) - (1-2/p)\sum_i w_i$ over a box of weights.
- Pseudoinverses are replaced by the variational formula $a^\top M^+ a = \sup_x (2\langle a,x\rangle - x^\top M x)$.
- The coreset theorems use independent sampling and success probability $9/10$. The proof in [`Prob.lean`](RidgeLewis/Prob.lean) includes symmetrization and the contraction inequality in mean square.
- Not formalized: coresets for $p > 1$, the adaptive online coreset theorem, the algorithms for computing the weights, and the asymptotic lower bound in Theorem 5.2(c).

## Building

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
lake env lean Check.lean
```

The last command prints the axioms used by each theorem. These are only `propext`, `Classical.choice`, and `Quot.sound`.

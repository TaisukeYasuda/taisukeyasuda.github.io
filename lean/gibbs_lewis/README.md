# ℓp Gibbs Scores Are Lewis Weights: Lean formalization

A Lean 4 formalization of the main results of [ℓp Gibbs Scores Are Lewis Weights](https://taisukeyasuda.github.io/docs/papers/ai/gibbs_lewis.pdf). The formalization was written by Grok 5.

## Results

The definitions are in [`GibbsLewis/Defs.lean`](GibbsLewis/Defs.lean) and the main theorems in [`GibbsLewis/Main.lean`](GibbsLewis/Main.lean).

| Lean theorem | Paper | Statement |
| --- | --- | --- |
| `gibbs_score_bounds` | Theorem 1.1 | For $1 \le p \le 2$, $\frac58 w_i \le p\tau_i \le \frac3{p+1} w_i$. |
| `gibbs_score_upper` | Theorem 1.1 | The upper bound holds for $0 < p < 2$. |
| `gibbs_score_two` | Theorem 1.1 | At $p = 2$, $2\tau_i = w_i$. |
| `upper_bound_cov` | Theorem 1.2(a) | In Lewis position, for $0 < p < 2$ and unit $v$, $(\mathbb E\langle v,g\rangle^2)^{p/2} \le \frac3{p(p+1)\kappa_p}$. |
| `lower_bound_cov` | Theorem 1.2(b) | In Lewis position, for $1 \le p \le 2$ and unit $v$, $(\mathbb E\langle v,g\rangle^2)^{p/2} \ge \frac1p$. |

## Differences from the paper

- The lower constant is $\frac58$ instead of $2^{-p/2}\Gamma(1+p)$. The proof integrates by parts against the test function $z(1+|z|)^{p/2-1}$ and does not use Prékopa's theorem. See [`GibbsLewis/LowerSharp.lean`](GibbsLewis/LowerSharp.lean).
- The Lewis weights are given as a hypothesis, and the matrix is assumed to have full column rank.
- The Gaussian mixture is built from a Lévy process. See [`GibbsLewis/Mixture.lean`](GibbsLewis/Mixture.lean).
- The bounds on higher moments and the sampling application are not formalized.

## Building

With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
lake env lean Check.lean
```

The last command prints the axioms used by each theorem. These are only `propext`, `Classical.choice`, and `Quot.sound`.

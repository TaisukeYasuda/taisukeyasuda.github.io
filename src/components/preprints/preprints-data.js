export const PREPRINT_GROUPS = [
  {
    "heading": "Coresets",
    "papers": [
      {
        "id": "ridge_lewis",
        "author": "Taisuke Yasuda",
        "title": "Ridge Lewis Weights for $\\ell_p$ Subspace Approximation",
        "pitch": "Ridge Lewis weights sum to $O(k)$ at ridge parameter $\\mathrm{OPT}/k$, and their Gram matrix gives a bicriteria solution. One round of sampling recovers the known coreset size and extends it to the online setting.",
        "pdf": "/docs/papers/ai/ridge_lewis.pdf",
        "code": null,
        "abstract": "<p>We show new connections between ridge Lewis weights and \\(\\ell_p\\) subspace approximation. These weights sum to \\(O(k)\\) when the ridge parameter is \\(\\mathrm{OPT}/k\\), where \\(\\mathrm{OPT}\\) is the optimal cost of a \\(k\\)-dimensional subspace, generalizing a connection between ridge leverage scores and low rank approximation in the Frobenius norm shown by Cohen, Musco, and Musco. The leading eigenvectors of their Gram matrix then span an \\(O(k)\\)-dimensional subspace of cost \\(O(\\mathrm{OPT})\\). One round of sampling by ridge Lewis weights gives a strong coreset of \\(\\widetilde O(k^{1\\lor p/2}/\\varepsilon^2)\\) rows. This matches the size of Lin, Mirrokni, and Woodruff and, for \\(p&lt;2\\), the lower bound of Li, Wang, and Woodruff up to logarithmic factors. We achieve the same size online, which improves on the online coresets of Woodruff and Yasuda.</p>",
        "lean": "https://github.com/TaisukeYasuda/taisukeyasuda.github.io/tree/master/lean/ridge_lewis"
      },
      {
        "id": "weak_lp_regression",
        "author": null,
        "title": "The Size of Weak Coresets for $\\ell_p$ Regression",
        "pitch": "Weak coresets for $\\ell_p$ regression need exactly $2d-\\lfloor\\varepsilon d/(2^{p-1}-1)\\rfloor$ rows for moderate $\\varepsilon$.",
        "pdf": "/docs/papers/ai/weak_lp_regression.pdf",
        "code": null,
        "abstract": "<p>We prove that, for \\(1&lt;p&lt;\\infty\\) and small \\(\\varepsilon\\), the worst-case size of a \\((1+\\varepsilon)\\)-weak coreset for \\(\\ell_p\\) regression in dimension \\(d\\) is exactly \\(2d-\\lfloor\\varepsilon d/(2^{p-1}-1)\\rfloor\\). This extends the least squares case of Saxena and others, and the matching lower bound holds on the cross instance of Hanneke, Moran, Shlimovich, and Yehudayoff. For independent inverse-probability sampling, \\(O_p(d/\\varepsilon)+\\tilde O_p(d^{p/2})\\) rows suffice for \\(p&gt;2\\), extending the least squares bound of Mahoney. For the same sampling model, which may depend on the responses, \\(\\Omega_p(d/\\varepsilon)\\) rows are necessary for \\(1&lt;p&lt;\\infty\\) and success probability \\(0.95\\), extending the lower bound of Chen and Price for active least squares regression.</p>"
      },
      {
        "id": "logistic_coresets",
        "author": null,
        "title": "The Joint Dependence of Logistic Coresets on Dimension, Imbalance, and Accuracy",
        "pitch": "Logistic regression coresets of size $\\tilde O(d\\mu/\\varepsilon^2)$, tight for coresets formed from input rows.",
        "pdf": "/docs/papers/ai/logistic_coresets.pdf",
        "code": null,
        "abstract": "<p>We show that \\(\\widetilde O(d\\mu/\\varepsilon^2)\\) reweighted rows suffice for a strong coreset of the logistic loss in dimension \\(d\\) with imbalance at most \\(\\mu\\). This improves the quadratic dependence on \\(\\mu\\) of Mai, Musco, and Rao. It also establishes the bound claimed by Munteanu and Omlor, whose sampling rule we refute by a counterexample. For large \\(n\\) and \\(d\\) at least logarithmic in \\(\\mu/\\varepsilon\\), the bound is tight up to logarithmic factors for coresets formed from input rows, by combining the lower bounds of Li, Wang, and Woodruff and of Dexter, Drineas, and Khanna with our isolation lemma. For arbitrary rows in this range, we prove that \\(\\widetilde \\Omega((d+d^{1/2}\\mu)/\\varepsilon^2)\\) rows are necessary, where the term \\(d/\\varepsilon^2\\) follows from the work of Li and of Dexter, Drineas, and Khanna.</p>"
      }
    ]
  },
  {
    "heading": "Embeddings",
    "papers": [
      {
        "id": "gibbs_lewis",
        "author": null,
        "title": "$\\ell_p$ Gibbs Scores Are Lewis Weights",
        "pitch": "For $1\\le p\\le2$, the Lewis weight of every row agrees up to a constant factor with its average contribution under the Gibbs measure $e^{-\\|Ax\\|_p^p}$. In Lewis position, that measure is nearly isotropic.",
        "pdf": "/docs/papers/ai/gibbs_lewis.pdf",
        "code": null,
        "abstract": "<p>We prove that for \\(1\\le p\\le2\\), the \\(\\ell_p\\) Lewis weight of each row of a matrix \\(A\\) agrees up to an absolute constant factor with the importance score that Jambulapati, Lee, Liu, and Sidford obtain by averaging \\(\\lvert \\langle a_i,x\\rangle\\rvert^p\\) against the Gibbs measure with density proportional to \\(e^{-\\lVert Ax\\rVert_{p}^p}\\). The underlying geometric fact is that in Lewis position the covariance of this measure is within absolute constants of the identity. The proof represents the Gibbs measure as a mixture of Gaussians. As an application, we give a short PAC-Bayesian analysis of Lewis weight sampling that uses the Gibbs measure as its prior.</p>",
        "date": "January 2027",
        "lean": "https://github.com/TaisukeYasuda/taisukeyasuda.github.io/tree/master/lean/gibbs_lewis"
      },
      {
        "id": "pacbayes_lewis",
        "author": "Taisuke Yasuda",
        "title": "Lewis Weight Sampling Through the PAC-Bayesian Lemma",
        "pitch": "A short proof that $\\tilde O(d^{1\\lor p/2}/\\varepsilon^2)$ Lewis-weighted rows give an $\\ell_p$ subspace embedding, using the PAC-Bayesian lemma on each layer of a noisy layer cake representation.",
        "pdf": "/docs/papers/ai/pacbayes_lewis.pdf",
        "code": null,
        "abstract": "<p>We prove that \\(\\widetilde O(d^{1\\lor p/2}/\\varepsilon^2)\\) rows sampled by Lewis weights form an \\(\\ell_p\\) subspace embedding for every fixed \\(p\\ge1\\), matching up to logarithmic factors the bounds of Bourgain, Lindenstrauss, and Milman and of Talagrand. The proof replaces chaining by the PAC-Bayesian lemma. We apply the lemma to each layer of a noisy layer cake representation of \\(|t|^p\\).</p>"
      },
      {
        "id": "sensitivity_survey",
        "author": null,
        "title": "Survey: Sensitivity Sampling and $\\ell_p$ Subspace Embeddings",
        "pitch": "Sensitivity sampling and its connections to approximation theory, with matching lower bounds at high accuracy in terms of the total sensitivity $S$.",
        "pdf": "/docs/papers/ai/sensitivity_survey.pdf",
        "code": null,
        "abstract": "<p>We survey \\(\\ell_p\\) subspace embeddings of rank-\\(d\\) matrices with total \\(\\ell_p\\) sensitivity at most \\(S\\), using the identity that the total sensitivity is the least \\((p,\\infty)\\) Nikolskii constant over all changes of density. For \\(p&gt;2\\), this identity gives the upper bound \\(\\widetilde O_p(S\\varepsilon^{-p})\\) of Dai, Kosov, and Murasko and, with Kosov’s estimate, \\(\\widetilde O_p(dS^{1-2/p}\\varepsilon^{-2})\\). We prove lower bounds matching the smaller of these two for independent sampling and, in a wide range of \\(\\varepsilon\\), for arbitrary reweighting. For \\(p&lt;2\\), we match the upper bound of Chen and Dereziński for sensitivity sampling. We also give a polynomial-size instance on which augmenting sensitivities by leverage scores needs \\(\\Omega(d^{2-p/2}\\varepsilon^{-2})\\) rows, which contradicts a claim of Munteanu and Omlor.</p>"
      },
      {
        "id": "oblivious_l1",
        "author": null,
        "title": "Tight Lower Bounds for Oblivious $\\ell_1$ Subspace Embeddings",
        "pitch": "Oblivious $\\ell_1$ embeddings need $\\exp(\\Omega(d/(\\varepsilon\\delta)))$ rows, matching the exponent of the known upper bound up to logarithmic factors.",
        "pdf": "/docs/papers/ai/oblivious_l1.pdf",
        "code": null,
        "abstract": "<p>We prove that an \\((\\varepsilon,\\delta)\\)-oblivious \\(\\ell_1\\) subspace embedding of a \\(d\\)-dimensional subspace requires \\(r=\\exp(\\Omega(d/(\\varepsilon\\delta)))\\) rows. The exponent matches the upper bound of Li, Woodruff, and Yasuda up to polylogarithmic factors. For arbitrary distortion \\(\\kappa\\), we prove the bound \\(\\kappa=\\Omega(d/\\log r)\\) stated by Li, Woodruff, and Yasuda, by a short repair of their proof using the contraction argument of Wang and Woodruff. The same argument gives \\(\\kappa=\\Omega_p((d/\\log r)^{1/p})\\) for oblivious \\(\\ell_p\\) subspace embeddings with \\(1&lt;p&lt;2\\). Adapting the construction of Li, Woodruff, and Yasuda gives upper bounds matching these two up to a logarithmic factor. For \\(1&lt;p&lt;2\\) and constant distortion, this reduces the number of rows from the doubly exponential bound of Wang and Woodruff to a singly exponential one in \\(d\\).</p>"
      },
      {
        "id": "lp_bases",
        "author": null,
        "title": "Well-Conditioned Bases for Subspaces of $\\ell_p$",
        "pitch": "Every $d$-dimensional subspace of $\\ell_p$, $1<p<2$, has a $(d^{1/p},O(1),p)$-well-conditioned basis, uniformly in $p$. This settles a curiosity, with no new algorithmic application.",
        "pdf": "/docs/papers/ai/lp_bases.pdf",
        "code": null,
        "abstract": "<p>We show that, for \\(1&lt;p&lt;2\\), every \\(d\\)-dimensional subspace of \\(\\ell_p^n\\) has a \\((d^{1/p},C,p)\\)-well-conditioned basis with an absolute constant \\(C\\). This is optimal up to \\(C\\) for every subspace, and it removes the dependence on \\(p\\) in the bound given by the random factorizations of Benyamini and Gordon. This settles the aggregate form of an existence question left open when the spanning sets of Woodruff and Yasuda replaced such bases in the analysis of oblivious \\(\\ell_p\\) embeddings. Spanning sets of \\(O(d)\\) vectors already gave the algorithmic consequences, and we know of no new application.</p>"
      }
    ]
  },
  {
    "heading": "Column selection and subspaces",
    "papers": [
      {
        "id": "greedy_css",
        "author": null,
        "title": "Greedy Column Subset Selection Needs a Logarithmic Factor",
        "pitch": "For $k\\ge2$, greedy needs $\\Theta(k(\\log\\rho+1/\\varepsilon))$ columns to reach $(1+\\varepsilon)\\mathrm{OPT}$. The same bound holds for the error of the whole span in $\\ell_p$ subspace approximation.",
        "pdf": "/docs/papers/ai/greedy_css.pdf",
        "code": null,
        "abstract": "<p>We prove that, for \\(k\\ge 2\\), greedy column subset selection needs \\(\\Omega(k\\log\\rho)\\) columns in the worst case to reach squared Frobenius error \\((1+\\varepsilon)\\mathrm{OPT}\\), where \\(\\rho\\) is the ratio of the initial error to the optimal error \\(\\mathrm{OPT}\\). The lower bound uses a self-similar chain of decoy columns. Combined with the upper bound that follows from the analysis of Chen, Epperly, Tropp, and Webber and the lower bound \\(\\Omega(k/\\varepsilon)\\) of Deshpande and Vempala, this gives the tight bound \\(\\Theta(k(\\log\\rho+1/\\varepsilon))\\). For \\(p\\ge 1\\) and \\(k\\ge 4\\), the same bound holds for the error of the whole span of the greedy columns in \\(\\ell_p\\) subspace approximation, using the lower bound \\(\\Omega(k/\\varepsilon)\\) of Woodruff and Yasuda and of Denktaş.</p>"
      },
      {
        "id": "lasso_greedy",
        "author": null,
        "title": "One-Shot Lasso Captures a Fraction of the Best Sparse Improvement",
        "pitch": "Refitting on the $k$ unit-norm columns selected by the lasso captures a $1/(1+L_S/\\mu_T)$ fraction of the best $k$-sparse improvement. Either the lasso or greedy methods can outperform the other by a large factor.",
        "pdf": "/docs/papers/ai/lasso_greedy.pdf",
        "code": null,
        "abstract": "<p>We prove that, if \\(X\\) has unit-norm columns and the lasso selects a set \\(S\\) of \\(s\\) columns, the least squares fit on \\(S\\) captures at least a \\(1/(1+kL_S/(s\\mu_T))\\) fraction of the improvement captured by any set \\(T\\) of \\(k\\) columns, where \\(L_S\\) is the largest eigenvalue of \\(X_S^\\top X_S\\) and \\(\\mu_T&gt;0\\) is the smallest eigenvalue of \\(X_T^\\top X_T\\). This bound is tight up to a constant factor, has the strength of the oblivious bound of Das and Kempe for \\(s=k\\), and extends to the group lasso, column subset selection, and convex losses. We quantify the separations between the lasso and greedy methods observed by Radchenko and James . Greedy methods can capture \\(\\Theta(k)\\) times more than the lasso, which is optimal when \\(\\mu_T\\) is bounded below. In sparse regression, a small modification of an example of Elenberg et al. lets the best lasso support of size \\(k\\) capture \\(\\Theta(1/\\mu_T)\\) times more than greedy methods for every fixed \\(k\\ge 2\\), which is also optimal.</p>"
      },
      {
        "id": "huber_css",
        "author": null,
        "title": "Square-Root Distortion for Huber-Loss Column Subset Selection",
        "pitch": "An elementary proof of distortion $O(\\sqrt k)$ with $O(k\\log d)$ columns, and a tradeoff for fewer columns.",
        "pdf": "/docs/papers/ai/huber_css.pdf",
        "code": null,
        "abstract": "<p>We show that every \\(n\\times d\\) matrix has \\(O(k\\log 2d)\\) columns whose span approximates it in the entrywise Huber loss within a factor \\(O(\\sqrt k)\\) of the best rank-\\(k\\) approximation. This answers a question of Woodruff and Yasuda, who obtained the factor \\(O(k)\\). The bound also follows from known least squares results of Boutsidis, Drineas, and Magdon-Ismail or of Chen and Price, and our proof is elementary. It rests on a leave-one-out bound: in a block of \\(m\\) columns, the total cost of fitting each column from the others, excluding fewer than \\(2k\\) columns, is at most \\(O(\\sqrt m)\\) times the Huber error of any rank-\\(k\\) approximation on that block. When \\(d\\) is at least twice the number of selected columns, a lower bound based on the construction of Song, Woodruff, and Zhong shows that the factor \\(\\sqrt k\\) is optimal up to \\(\\sqrt{\\log 2d}\\).</p>"
      },
      {
        "id": "lp_subspace_approx",
        "author": null,
        "title": "The Polynomial-Time Approximability of $\\ell_p$ Subspace Approximation",
        "pitch": "A $(1+\\varepsilon)\\gamma_p$-approximation for all $k$ and $p>2$, matching the known hardness threshold. Known work also gives conditional hardness for $p<2$.",
        "pdf": "/docs/papers/ai/lp_subspace_approx.pdf",
        "code": null,
        "abstract": "<p>We give a randomized polynomial-time \\((1+\\varepsilon)\\gamma_p\\)-approximation for \\(\\ell_p\\) subspace approximation for every fixed \\(p&gt;2\\), where \\(\\gamma_p\\) is the \\(L_p\\) norm of a standard Gaussian. This matches the NP-hardness threshold of Guruswami, Raghavendra, Saket, and Wu when \\(k=n^{\\Omega(1)}\\) and the integrality gap of Deshpande, Tulsiani, and Vishnoi when \\(k\\to\\infty\\). For fixed \\(1&lt;p&lt;2\\), known results of Barak et al. and of Ban et al. easily imply that no constant factor is achievable under the Small Set Expansion Hypothesis. For \\(p=1\\), an unrefereed preprint of Bhattiprolu implies almost polynomial hardness if NP is outside randomized quasipolynomial time. Combining known tools gives a randomized polynomial-time \\(O(k^{1/p-1/2})\\)-approximation for fixed \\(1\\le p&lt;2\\) and \\(k\\ge1\\).</p>"
      }
    ]
  }
];

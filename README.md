# Almost-sure consensus in causal self-attention with symmetric value matrices

**Libor Burian also known as Burny** · [Cite this preprint](CITATION.cff)

[Read the paper](paper/causal-attention.pdf) · [LaTeX source](paper/causal-attention.tex) · [Source bundle](archive/causal-attention-source.tar.gz) · [Lean theorem](SymmetricConjecture2.lean#L3133) · [Verification log](verification.txt) · [Numerical examples](experiments/check_attention.py)

**Preprint, 21 December 2026.** For a continuous causal attention head with a symmetric value matrix, a positive largest eigenvalue of multiplicity at least two forces almost every initial sequence to converge to the normalized leading projection of its first token. The result holds for every positive finite length and each fixed score matrix. It gives the symmetric case of Conjecture 2 of Karagodin, Polyanskiy and Rigollet.

## What is proved and what is verified

| Result in the paper | Scope | Verification |
| --- | --- | --- |
| Theorem 1 | Global existence and uniqueness for every initial configuration, and the almost-everywhere limit for symmetric values | [Lean 4 source](SymmetricConjecture2.lean) and [kernel replay](ReplayProof.lean) |
| Theorem 2 | Sharp exceptional-set dimension bound and converse when consensus is required for every score matrix | Mathematical proof in Sections 2–4 |
| Theorem 3 | Vector spacing asymptotic and generic logarithmic decay exponent | Mathematical proof in Section 5 |
| Theorem 8 | Extension to a semisimple real leading eigenvalue with a strict real-part gap and a common period within each lower spectral group | Mathematical proof in Appendix A |

The full nonsymmetric Conjecture 2 is outside these results. The formal theorem is `CSA.symmetric_conjecture_two`. Section 6 explains how the definitions match the paper and where the two proofs use different arguments. The preprint has not undergone peer review. OpenAI ChatGPT and Codex were used to develop the arguments, write the formalization and numerical code, research prior work, and prepare the manuscript.

## Relation to prior work

- [Karagodin, Polyanskiy and Rigollet, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/file/d18d208fa9c333483e5724ade7beff0f-Paper-Conference.pdf) prove the identity-value case in Theorem 4.1 and propose the more general Conjecture 2 in Section 4.
- [Yi, Section 6 and Appendix B](https://arxiv.org/abs/2611.39030) gives the common-half-space result, almost-sure consensus for $n\le m$ or $d-m=1$, the instability of nonconsensus equilibria, and decay bounds. Here $m$ is the dimension of the leading eigenspace. Theorem 1 covers symmetric values also when $n>m$, $d-m\ge 2$, and the projected tokens have no common open half-space.
- For $d=4$, $m=2$, and $n=3$, [Wendel’s formula](https://doi.org/10.7146/math.scand.a-10655) gives a probability of $1/4$ that the leading projections of three independent uniform starts share no open half-plane. Theorem 1 still gives convergence with conditional probability one.
- [Nguyen et al.](https://arxiv.org/abs/2611.18088) study spectral reduction in the distinct-eigenvalue setting. [Rodríguez Abella, Silvestre and Tabuada](https://arxiv.org/abs/2412.02682v2) treat causal consensus under other hypotheses. [Chen et al.](https://arxiv.org/abs/2504.14697v3) study a related noncausal mean-field question.
- [fxeqxmulfx/transformer (20 October 2026)](https://github.com/fxeqxmulfx/transformer/blob/7cb8ba2158e4b546eaa25aea351f2876daf7af43/src/Transformer/Causal/MainTheorem.lean#L129-L162) formalizes the two-token case, the common-half-space criterion and almost-sure consensus for $n\le m$. The unrestricted $n>m$ branch in that revision ends in `sorry`. The [proof notes](https://github.com/fxeqxmulfx/transformer/blob/9cda45b7fb29ec7a11673868aa22d850bc908b98/review/causal_subspace_two_tokens.md) distinguish convergence of the projected direction from convergence of the entire token.
- [Google DeepMind's formalization of the 2024 paper](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md) includes an identity-value proof and a proposition defining Conjecture 2. This repository imports Mathlib directly and proves a symmetric specialization. The comparison concerns these specific revisions. We make no claim of absolute priority.
- The two decay scales already appear in [Yi, Proposition 6.6](https://arxiv.org/abs/2611.39030). The refinement in Theorem 3 is a simultaneous vector limit $e^{\lambda t/2}(x_i-x_j)\to(i-j)b$ with one nonzero vector $b$ almost surely. Its proof uses the classical [Cesàro matrix diagonalization, Eq. (3.6)](https://arxiv.org/abs/2210.08091).

See the [paper](paper/causal-attention.pdf) for the full comparison and bibliography. Priority and interpretation of the model require independent review.

## The formal statement

Let $E$ be a finite-dimensional real inner product space. Fix any two linear operators $Q,K$ on $E$, any real $\beta$, and a symmetric linear operator $V$. Suppose $\lambda>0$ bounds all eigenvalues of $V$ from above and $L=\ker(V-\lambda I)$ has dimension at least two. The dimension condition implies that $\lambda$ is itself an eigenvalue.

For any positive finite number of tokens on the unit sphere, consider

$$
p_{ij}(x) =
\frac{\exp(\beta\langle Qx_i,Kx_j\rangle)}
     {\sum_{k=0}^i \exp(\beta\langle Qx_i,Kx_k\rangle)},\qquad
h_i(x) = \sum_{j=0}^i p_{ij}(x) Vx_j,
$$

$$
\dot x_i=h_i(x)-\langle x_i,h_i(x)\rangle x_i.
$$

The formal result has two conclusions.

1. For **every** initial configuration there is a solution on all nonnegative times. Any two solutions with that initialization agree on those times.
2. For **almost every** initial configuration $u$ under product surface measure, $P_Lu_0\ne 0$ and every solution satisfies

$$
\forall i,\quad \lim_{t\to\infty} x_i(t)=\frac{P_Lu_0}{\|P_Lu_0\|}.
$$

Here $P_L$ is orthogonal projection onto $L$. The paper calls this the normalized $L$-component. Lean uses zero-based indexing, so $u_0$ is the paper's first token. The exceptional set can depend on the fixed operators and $\beta$.

## Reproduce the Lean checks

Use Lean and Lake through [elan](https://github.com/leanprover/elan). The project pins Lean 4.24.0 and Mathlib v4.24.0. Run the following from the repository root.

```bash
lake exe cache get
lake env bash verify.sh
```

The first command requires network access and enough space for Mathlib. If you have an existing Mathlib v4.24.0 project and matching Lean toolchain, the single proof file can also be checked with `lake env lean -DwarningAsError=true SymmetricConjecture2.lean` inside that project. The full script requires Bash and either sha256sum or shasum.

The script computes source hashes, compiles the entire proof with warnings treated as errors, checks the axiom list, and runs [ReplayProof.lean](ReplayProof.lean) against the fresh output. The replay program starts a second Lean process with the proof's imports, checks that the target theorem is absent, rejects local axiom declarations and skipped declarations, and calls `Lean.Environment.replay` on the module. Both checks use Lean's kernel. Mathlib and Lean's own imports are the dependency base. The replay checks the new module only.

[verification.txt](verification.txt) records the run. The build used the pinned dependency sources and Mathlib cache already on disk via Lake's local package overrides. The archive contains no compiled proof objects. The checked source is identified by its SHA-256 digest in the log.

The [original Lean archive](archive/SymmetricConjecture2-Lean4.zip) preserves the initial stand-alone proof package. The current manuscript and replication instructions are in this repository.

## Build the paper

The [submission source bundle](archive/causal-attention-source.tar.gz) contains only `causal-attention.tex` and the vector figure `spacing.pdf`. Extract the two files into one directory and run `pdflatex causal-attention.tex` three times. References are embedded in the TeX file. A full TeX Live installation includes the required packages. No Lean installation, Python environment, or network access is needed for this step.

With GNU Make from the repository root, use the commands below. The second command recreates the source bundle with GNU tar and gzip.

```bash
make -C paper paper
make -C paper source
```

## Cite the preprint

The [citation metadata](CITATION.cff) includes the author’s alias. The preprint uses the byline shown above and ends with an AI disclosure.

```bibtex
@unpublished{burian2026causal,
  author = {Libor Burian},
  title  = {Almost-sure consensus in causal self-attention with symmetric value matrices},
  year   = {2026},
  note   = {Preprint, 21 December 2026},
  url    = {https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/blob/main/paper/causal-attention.pdf}
}
```

## Reproduce the figure and numerical table

Run the following from the repository root in a Python environment. The recorded run used Python 3.12.16 and the [pinned packages](experiments/requirements.txt).

```bash
python3 -m pip install -r experiments/requirements.txt
python3 experiments/check_attention.py
python3 experiments/plot_spacing.py
```

The [complete output](experiments/results.txt) contains all six runs and two controls. The input generator uses seed 20261221. Table 1 reports the two negative log slopes and the final full-vector discrepancy. Figure 1 uses the symmetric run with three prescribed leading directions and is saved as [spacing.pdf](paper/spacing.pdf). Floating-point results may vary by platform. These examples illustrate finite-time behavior and play no role in the Lean proof.

## Audit the statement

| Lean declaration | Interpretation |
| --- | --- |
| `CSA.bilinear` | The logit is $\beta\langle Qx,Ky\rangle$. |
| `CSA.before`, `CSA.drive` | For token $i$, the previous tokens are indexed by `Fin i.val`. The current token is a separate summand in both numerator and denominator. |
| `CSA.drift`, `CSA.CSAFlow` | The tangent projection, initial conditions, unit norm, and ODE. Paths are functions of real time with an ordinary derivative at zero. Only nonnegative time is constrained by the equation and uniqueness. |
| `CSA.Sph`, `Measure.pi`, `Measure.toSphere` | The unit sphere and product of its surface measures obtained from additive Haar measure. Normalizing the surface measures leaves their null sets unchanged. |
| `CSA.proj`, `CSA.normalized` | Mathlib's orthogonal projection onto the eigenspace and multiplication by the reciprocal norm. The main theorem explicitly rules out zero projection almost everywhere. |
| `CSA.symmetric_conjecture_two` | The assumptions and both conclusions above, with `n+1` tokens. No pre-existing solution family is assumed. |

## How the Lean proof fits together

Section numbers below refer to [SymmetricConjecture2.lean](SymmetricConjecture2.lean).

- **Sections 1–8** work in an eigenbasis aligned with the first token's leading projection. Once all earlier tokens approach the pole exponentially, a token eventually stays in one of two hemispheres. On the positive side it converges exponentially. On the negative side the projective coordinates satisfy a perturbed diagonal equation. `Diagonal.ray` selects a dominant group of modes. Analyticity and a one-dimensional crossing argument force convergence to a frozen equilibrium in `Row.classify`.
- **Sections 9–14** treat the difficult exceptional set. At a frozen equilibrium in the negative chart, the derivative has a diagonal part and a rank-one term. A second leading direction supplies expansion. `rankOne` constructs a quadratic form whose growth persists for differences of nearby solutions, including in the presence of neutral modes. Bounded trajectories remaining there must have nonpositive quadratic form on their pairwise differences. Steinhaus' theorem rules out positive measure. A countable cover and a backward Grönwall estimate transfer this fact to initial conditions. The result is `one_more`.
- **Sections 15–20** handle the first token, changes of basis, measurability and causality. A countable test at integer times makes the Fubini argument explicit. `Runs.allVisits` assembles the induction for arbitrary sequence lengths.
- **Sections 21–23** obtain a global solution by modifying the vector field away from the product of spheres, then prove unit norm is preserved. The modification equals the original field on the invariant set. The angular measure calculation gives the surface law in the theorem.
- **Sections 24–26** use Mathlib's spectral theorem to reconstruct the original symmetric operator. They identify the projection, recover the original attention ODE, and discharge all intermediate hypotheses.

## Verification dependencies

- [Lean 4.24.0 kernel replay implementation](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean).
- [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

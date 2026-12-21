# Almost-sure consensus in causal self-attention with symmetric value matrices

**Libor Burian also known as Burny** · Preprint, 21 December 2026 · [Cite this preprint](CITATION.cff)

## What is new

**The first token determines the limit for almost every starting list, even when the list is arbitrarily long and the initial leading directions surround the origin.** [Theorem 1](paper/causal-attention.pdf#page=1) proves this for continuous causal self-attention with any fixed score matrix and a symmetric value matrix $V$ whose largest eigenvalue is positive and has at least two independent directions. Each token converges to the same unit vector, obtained by projecting the first starting token onto that leading space and dividing by the projection's length.

Let $n$ count the tokens, $d$ the coordinates per token, and $m$ the dimension of the leading space. **The additional regime relative to the results below is $n>m$ and $d-m\ge 2$, without a common open half-space assumption.** A common open half-space would mean there is a direction making a positive dot product with every leading projection. The new conclusion is almost sure under independent uniform starts. Exceptional configurations can still exist.

> **Lean 4 verifies the main result, Theorem 1, without using Theorems 2, 3 or 8.** The [checked proof](SymmetricConjecture2.lean#L3133-L3160) covers the additional regime above. It also proves existence and uniqueness for every starting list. Theorems 2, 3 and 8 are further results with paper proofs only. [Verification log](verification.txt#L14-L31) · [Source index](SOURCES.md)

| Earlier work | What it establishes | What changes here |
| --- | --- | --- |
| [Karagodin, Polyanskiy and Rigollet, Theorem 4.1 and Conjecture 2](https://arxiv.org/pdf/2411.04990#page=5) | Identity values give consensus for every length. They conjecture a wider result for a repeated largest eigenvalue. | [Theorem 1](SymmetricConjecture2.lean#L3133-L3164) proves their symmetric case, including unequal, zero and negative lower eigenvalues. |
| [Yi, Theorems 6.2–6.5](https://arxiv.org/pdf/2611.39030#page=11) and [Lemma B.1](https://arxiv.org/pdf/2611.39030#page=15) | Instability of other equilibria, capture, a common half-space test and [almost-sure results](https://arxiv.org/pdf/2611.39030#page=12) for $n\le m$ or $d-m=1$. Yi already treats a moving prefix in those cases. Some results allow nonsymmetric values. | With **several lower eigenvalue groups** and a moving prefix, we show that a token staying on the opposite side has a [limit](guide/04-limits.md). The [volume argument](guide/05-volume.md) and [induction](guide/06-consensus.md) rule this out almost surely for symmetric $V$ of any allowed dimension and length. |
| [Google DeepMind](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md) and [fxeqxmulfx](https://github.com/fxeqxmulfx/transformer/blob/9cda45b7fb29ec7a11673868aa22d850bc908b98/src/Transformer/Causal/MainTheorem.lean#L139-L170) | DeepMind states the conjecture and proves the identity case. The latter project proves several special cases and leaves its general $n>m$ branch unfinished. | [The Lean proof](DeepMindBridge.lean#L90-L115) covers all positive finite lengths after [adding symmetry alone](third_party/README.md) to DeepMind's statement. |
| [Rodríguez Abella et al.](https://arxiv.org/abs/2412.02682v2), [Nguyen et al.](https://arxiv.org/abs/2611.18088) and [related models](#relation-to-prior-work) | Other results concern identity values, a simple largest eigenvalue, restrictions on the scores, or different attention dynamics. | The comparison here fixes the causal differential equation and a repeated leading eigenvalue. It concerns a single continuous head. |

**An example where the distinction matters.** For $V=\operatorname{diag}(1,1,1/2,-1)$ and three tokens, the half-space test fails with probability $1/4$ under independent uniform starts. Consensus still occurs with conditional probability one on that event. See the [three-direction calculation](guide/08-dimension.md) and [the paper’s derivation](paper/causal-attention.pdf#page=2) using [Wendel's formula](https://doi.org/10.7146/math.scand.a-10655).

**The paper gives three further results for lists of at least two tokens.** [Theorem 2](guide/08-dimension.md) bounds the exceptional set's dimension by $n(d-1)-(m-1)$ and constructs scores attaining the bound. [Yi’s Proposition 6.6](https://arxiv.org/pdf/2611.39030#page=12) already gives the two decay scales. [Theorem 3](guide/09-spacing.md) determines the leading vector for every pair, with $e^{\lambda t/2}(x_i-x_j)\to(i-j)b$ for the same nonzero $b$ almost surely. [Theorem 8](guide/10-periods.md) also allows certain nonsymmetric values, including oblique projections, subject to a gap in real parts and a common rotation period within each lower group. These three arguments have paper proofs only.

This comparison concerns the cited literature and code revisions checked through 21 December 2026. We make no claim of absolute priority. The full nonsymmetric conjecture remains outside these results.

[Read the paper](paper/causal-attention.pdf) · [LaTeX source](paper/causal-attention.tex) · [Source bundle](archive/causal-attention-source.tar.gz) · [Lean theorem](SymmetricConjecture2.lean#L3133) · [Verification log](verification.txt) · [Numerical examples](experiments/check_attention.py)

**Start with the [step-by-step guide](guide/README.md) or [download the guide with the Lean proof](guide/consensus-guide.pdf).** The [two-arrow example](guide/01-start.md) introduces the question from scratch. Chapters 1–7 pair the mathematical argument with the actual Lean code. Chapters 8–10 work through the additional paper proofs. [Chapter 7](guide/07-deepmind.md) explains the [source comparison with Google DeepMind](third_party/README.md).

## What is proved and what is verified

| Result | Scope | Verification |
| --- | --- | --- |
| Theorem 1 | Global existence and uniqueness for every initial configuration, and the almost-everywhere limit for symmetric values | [Lean 4 theorem](SymmetricConjecture2.lean#L3133) and [kernel replay](ReplayProof.lean) |
| Section 6.2 | [DeepMind's Conjecture 2](DeepMindStatement.lean#L66-L86) with [one added premise](DeepMindStatement.lean#L89-L110) requiring symmetry of the value operator | [Lean 4 proof](DeepMindBridge.lean#L90) and [verification record](verification.txt) |
| Theorem 2 | Sharp exceptional-set dimension bound and converse when consensus is required for every score matrix | [Mathematical proof in Sections 4.4–4.5](paper/causal-attention.pdf#page=8) |
| Theorem 3 | Vector spacing asymptotic and generic logarithmic decay exponent | [Mathematical proof in Section 5](paper/causal-attention.pdf#page=10) |
| Theorem 8 | Extension to a semisimple real leading eigenvalue with a strict real-part gap and a common period within each lower spectral group | [Mathematical proof in Appendix A](paper/causal-attention.pdf#page=13) |

[Theorem 1 ends in Section 4.3](paper/causal-attention.tex#L636-L653). Its [Lean proof](SymmetricConjecture2.lean#L3157-L3160) shows directly that the probability of failing to reach the predicted limit is zero. [Section 4.4](paper/causal-attention.tex#L655-L665) begins a separate argument for Theorem 2, which bounds the [Hausdorff dimension of the exceptional set for exponential convergence](paper/causal-attention.tex#L206-L222). The [Lean proof of the symmetric case of DeepMind’s statement](DeepMindBridge.lean#L90-L111) uses Theorem 1 alone for the convergence result.

The full nonsymmetric Conjecture 2 is outside these results. The preprint has not undergone peer review.

[Section 6](paper/causal-attention.pdf#page=11) and the [statement audit](third_party/README.md) explain the scope of the second Lean theorem, `Papers.arxiv_2411_04990.symmetric_multi_top`. We compared seven definitions against the pinned source files. The [original proposition](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L711) is preserved. Its specialized copy changes the name and inserts `(matrixToCLM V).toLinearMap.IsSymmetric` under the matrix quantifiers. [DeepMind's project](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/lean-toolchain) uses Lean 4.36.0. The comparison is at the source level, with the selected definitions and proof compiled locally on [Lean 4.24.0](lean-toolchain).

OpenAI ChatGPT and Codex were used to develop the arguments, write the formalization and numerical code, research prior work, and prepare the manuscript.

## Relation to prior work

- [Geshkovski et al.](https://arxiv.org/abs/2305.05465) study clustering in continuous self-attention. [Markdahl et al.](https://arxiv.org/abs/1609.04885) study almost-global consensus on undirected networks of spheres. A causal mask gives directed interactions.
- [Nguyen et al.](https://arxiv.org/abs/2611.18088) study spectral reduction in the distinct-eigenvalue setting. [Rodríguez Abella, Silvestre and Tabuada](https://arxiv.org/abs/2412.02682v2) treat causal consensus under other hypotheses. [Chen et al.](https://arxiv.org/abs/2504.14697v3) study a related noncausal mean-field question.
- [Kuehn and Yoon](https://arxiv.org/abs/2604.26085) link scores to values in full attention. [Altafini](https://arxiv.org/abs/2511.11553) studies multistability and [discrete-time attention](https://arxiv.org/abs/2610.13518). [Gao et al.](https://arxiv.org/abs/2612.21111) add recurrent memory.
- [Dong et al.](https://proceedings.mlr.press/v139/dong21a.html) and [Wu et al.](https://arxiv.org/abs/2405.18781) analyze discrete networks. A rank-one matrix can have opposite unit rows. Here the [limit](SymmetricConjecture2.lean#L3133-L3164) specifies one common orientation.
- The [earlier formal proof notes](https://github.com/fxeqxmulfx/transformer/blob/9cda45b7fb29ec7a11673868aa22d850bc908b98/review/causal_subspace_two_tokens.md) distinguish convergence of the projected direction from convergence of the entire token. [Chapter 4](guide/04-limits.md) explains why convergence of the remaining components follows in our setting.
- [The spacing proof](guide/09-spacing.md) uses the classical [Cesàro matrix diagonalization, Eq. (3.6)](https://arxiv.org/abs/2210.08091).

See the [paper](paper/causal-attention.pdf) and the [citation audit](SOURCES.md) for the detailed comparison, sources and proof references. Priority and interpretation of the model require independent review.

## The formal statement

Let $E$ be a finite-dimensional real inner product space. Fix any two linear operators $Q,K$ on $E$, any real $\beta$, and a symmetric linear operator $V$. Suppose $\lambda>0$ bounds all eigenvalues of $V$ from above and $L=\ker(V-\lambda I)$ has dimension at least two. The dimension condition implies that $\lambda$ is itself an eigenvalue.

For any positive finite number of tokens on the unit sphere, the [definition of the dynamics](SymmetricConjecture2.lean#L2987-L3002) is

$$
p_{ij}(x) =
\frac{\exp(\beta\langle Qx_i,Kx_j\rangle)}
     {\sum_{k=0}^i \exp(\beta\langle Qx_i,Kx_k\rangle)},\qquad
h_i(x) = \sum_{j=0}^i p_{ij}(x) Vx_j,
$$

$$
\dot x_i=h_i(x)-\langle x_i,h_i(x)\rangle x_i.
$$

The [formal result](SymmetricConjecture2.lean#L3133-L3164) has two conclusions.

1. For **every** initial configuration there is a solution on all nonnegative times. Any two solutions with that initialization agree on those times.
2. For **almost every** initial configuration $u$ under product surface measure, $P_Lu_0\ne 0$ and every solution satisfies

$$
\forall i,\quad \lim_{t\to\infty} x_i(t)=\frac{P_Lu_0}{\|P_Lu_0\|}.
$$

Here $P_L$ is orthogonal projection onto $L$. The [original paper, Conjecture 2](https://arxiv.org/pdf/2411.04990#page=5) calls this the “normalized $L$-component” but prints a complementary-space subscript. We follow the words and [DeepMind’s interpretation in item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md). Lean uses zero-based indexing, so $u_0$ is the paper's first token. The exceptional set can depend on the fixed operators and $\beta$.

## Reproduce the Lean checks

Use Lean and Lake through [elan](https://github.com/leanprover/elan). The project pins [Lean 4.24.0](lean-toolchain) and [Mathlib v4.24.0](lake-manifest.json). The full check requires Bash, Python 3 and either `sha256sum` or `shasum`. Run the following from the repository root.

```bash
lake exe cache get
lake env bash verify.sh
```

The first command downloads the Mathlib cache. If you have a matching environment and want to check only Theorem 1, use `lake env lean -DwarningAsError=true SymmetricConjecture2.lean`. The full [verification script](verify.sh) hashes the sources, checks the upstream declaration digests, compiles all three modules with warnings treated as errors, checks the axiom lists of both target theorems, and runs [ReplayProof.lean](ReplayProof.lean) once per module.

In each fresh process the replay program loads that module’s imports, checks the target is absent, rejects new axioms and any declarations that would be skipped, then submits the module’s declarations to [Lean’s kernel replay implementation](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean). The dependency base includes Lean and Mathlib. The [recorded run](verification.txt) used the pinned Lean toolchain and a cached Mathlib build on `LEAN_PATH`. All 536 local declarations passed replay, comprising 500 in the main proof, 26 in the statement module and 10 in the final proof. The two target theorems each report `propext`, `Classical.choice` and `Quot.sound`.

Three additional checks are available from the repository root. The [first](third_party/check_statement.py) fetches both pinned upstream sources for a direct text comparison. The [second](guide/build.py) compares all 93 Lean passages in the guide with the three local source files. The [third](guide/check_sources.py) checks the source index and the pairing of prose with code.

```bash
python3 third_party/check_statement.py --online
python3 guide/build.py
python3 guide/check_sources.py
```

See [the guide build instructions](guide/README.md#check-and-build-the-guide) to recreate the linked PDF.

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

The [complete output](experiments/results.txt) contains all six runs and two controls. The [input generator](experiments/check_attention.py) uses seed 20261221. Table 1 reports the two negative log slopes and the final full-vector discrepancy. Figure 1 uses the symmetric run with three prescribed leading directions and is saved as [spacing.pdf](paper/spacing.pdf). Floating-point results may vary by platform. These examples illustrate finite-time behavior and play no role in the Lean proof.

## Audit the statement

| Lean declaration | Interpretation |
| --- | --- |
| [`CSA.bilinear`](SymmetricConjecture2.lean#L2896) | The logit is $\beta\langle Qx,Ky\rangle$. |
| [`CSA.before`](SymmetricConjecture2.lean#L1934), [`CSA.drive`](SymmetricConjecture2.lean#L2987) | For token $i$, the previous tokens are indexed by `Fin i.val`. The current token is a separate summand in both numerator and denominator. |
| [`CSA.drift`](SymmetricConjecture2.lean#L2992), [`CSA.CSAFlow`](SymmetricConjecture2.lean#L2998) | The tangent projection, initial conditions, unit norm, and ODE. Paths are functions of real time with an ordinary derivative at zero. Only nonnegative time is constrained by the equation and uniqueness. |
| [`CSA.Sph`](SymmetricConjecture2.lean#L2733), [`Measure.pi`](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/Pi.lean), [`Measure.toSphere`](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L57) | The unit sphere and product of its surface measures obtained from additive Haar measure. Normalizing the surface measures leaves their null sets unchanged. |
| [`CSA.proj`](SymmetricConjecture2.lean#L3063), [`CSA.normalized`](SymmetricConjecture2.lean#L3064) | Mathlib's orthogonal projection onto the eigenspace and multiplication by the reciprocal norm. The main theorem explicitly rules out zero projection almost everywhere. |
| [`CSA.symmetric_conjecture_two`](SymmetricConjecture2.lean#L3133) | The assumptions and both conclusions above, with `n+1` tokens. No pre-existing solution family is assumed. |

## How the Lean proof fits together

Section numbers below refer to [SymmetricConjecture2.lean](SymmetricConjecture2.lean).

- **[Sections 1–8](SymmetricConjecture2.lean#L25-L1258)** work in an eigenbasis aligned with the first token's leading projection. Once all earlier tokens approach the pole exponentially, a token eventually stays in one of two hemispheres. On the positive side it converges exponentially. On the negative side the projective coordinates satisfy a perturbed diagonal equation. `Diagonal.ray` selects a dominant group of modes. Analyticity and a one-dimensional crossing argument force convergence to a frozen equilibrium in `Row.classify`.
- **[Sections 9–14](SymmetricConjecture2.lean#L1259-L1820)** treat the difficult exceptional set. At a frozen equilibrium in the negative chart, the derivative has a diagonal part and a rank-one term. A second leading direction supplies expansion. `rankOne` constructs a quadratic form whose growth persists for differences of nearby solutions, including in the presence of neutral modes. Bounded trajectories remaining there must have nonpositive quadratic form on their pairwise differences. Steinhaus' theorem rules out positive measure. A countable cover and a backward Grönwall estimate transfer this fact to initial conditions. The result is `one_more`.
- **[Sections 15–20](SymmetricConjecture2.lean#L1821-L2500)** handle the first token, changes of basis, measurability and causality. A countable test at integer times makes the Fubini argument explicit. `Runs.allVisits` assembles the induction for arbitrary sequence lengths.
- **[Sections 21–23](SymmetricConjecture2.lean#L2501-L2854)** obtain a global solution by modifying the vector field away from the product of spheres, then prove unit norm is preserved. The modification equals the original field on the invariant set. The angular measure calculation gives the surface law in the theorem.
- **[Sections 24–26](SymmetricConjecture2.lean#L2855-L3166)** use Mathlib's spectral theorem to reconstruct the original symmetric operator. They identify the projection, recover the original attention ODE, and discharge all intermediate hypotheses.

The [final Lean module](DeepMindBridge.lean) reindexes the inclusive attention sum, translates the paths, derives the spectral bound and transfers the conclusion to a product of uniform probabilities. [Chapter 7](guide/07-deepmind.md) explains each step.

## Verification dependencies

- [Lean 4.24.0 kernel replay implementation](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean).
- [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

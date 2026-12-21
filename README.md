# Symmetric Causal Attention Consensus Theorem

A Lean 4 proof of the symmetric case of Conjecture 2 in [Clustering in Causal Attention Masking](https://arxiv.org/abs/2411.04990) by Karagodin, Polyanskiy and Rigollet. For the continuous causal attention equation, the first token determines the common limit of all tokens for almost every initialization under the spectral assumptions below.

The main theorem is `CSA.symmetric_conjecture_two` in [SymmetricConjecture2.lean](SymmetricConjecture2.lean#L3133). The file contains all local definitions and proofs in dependency order. Its imports are all from Mathlib.

[Lean theorem](SymmetricConjecture2.lean#L3133) · [Verification log](verification.txt) · [Manuscript](paper/causal-attention.pdf) · [LaTeX source](paper/causal-attention.tex) · [Numerical checks](experiments/check_attention.py) · [Original Lean archive](archive/SymmetricConjecture2-Lean4.zip)

**Scope of verification.** The manuscript predates the formalization. Its first page describes the verification status at that time. The Lean proof establishes the sufficient conditions for symmetric consensus in Theorem 1, including the precise limit. The converse, nonsymmetric extensions, exceptional-set dimension and token spacing are separate claims in the manuscript.

## What the theorem says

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

## Reproduce the checks

Use Lean and Lake through [elan](https://github.com/leanprover/elan). The project pins Lean 4.24.0 and Mathlib v4.24.0. Run the following from the repository root.

```bash
lake exe cache get
lake env bash verify.sh
```

The first command requires network access and enough space for Mathlib. If you have an existing Mathlib v4.24.0 project and matching Lean toolchain, the single proof file can also be checked with `lake env lean -DwarningAsError=true SymmetricConjecture2.lean` inside that project. The full script requires Bash and either sha256sum or shasum.

The script computes source hashes, compiles the entire proof with warnings treated as errors, checks the axiom list, and runs [ReplayProof.lean](ReplayProof.lean) against the fresh output. The replay program starts a second Lean process with the proof's imports, checks that the target theorem is absent, rejects local axiom declarations and skipped declarations, and calls `Lean.Environment.replay` on the module. Both checks use Lean's kernel. Mathlib and Lean's own imports are the dependency base. The replay checks the new module only.

[verification.txt](verification.txt) records the run. The build used the pinned dependency sources and Mathlib cache already on disk via Lake's local package overrides. The archive contains no compiled proof objects. The checked source is identified by its SHA-256 digest in the log.

## Numerical experiments

Run the six numerical examples and two controls from the repository root with Python 3, NumPy and SciPy.

```bash
python3 experiments/check_attention.py
```

[Recorded output](experiments/results.txt) was generated with NumPy 2.3.5 and SciPy 1.17.0. The examples include symmetric, Jordan and rotating lower blocks. The script checks numerical accuracy and explores the draft's spacing prediction. The Lean proof is independent of these simulations.

To rebuild the manuscript, run `pdflatex causal-attention.tex` twice in the `paper` directory.

## Audit the statement

| Lean declaration | Interpretation |
| --- | --- |
| `CSA.bilinear` | The logit is $\beta\langle Qx,Ky\rangle$. |
| `CSA.before`, `CSA.drive` | For token $i$, the previous tokens are indexed by `Fin i.val`. The current token is a separate summand in both numerator and denominator. |
| `CSA.drift`, `CSA.CSAFlow` | The tangent projection, initial conditions, unit norm, and ODE. Paths are functions of real time with an ordinary derivative at zero. Only nonnegative time is constrained by the equation and uniqueness. |
| `CSA.Sph`, `Measure.pi`, `Measure.toSphere` | The unit sphere and product of its surface measures obtained from additive Haar measure. Normalizing the surface measures leaves their null sets unchanged. |
| `CSA.proj`, `CSA.normalized` | Mathlib's orthogonal projection onto the eigenspace and multiplication by the reciprocal norm. The main theorem explicitly rules out zero projection almost everywhere. |
| `CSA.symmetric_conjecture_two` | The assumptions and both conclusions above, with `n+1` tokens. No pre-existing solution family is assumed. |

## How the proof fits together

- **Sections 1–8** work in an eigenbasis aligned with the first token's leading projection. Once all earlier tokens approach the pole exponentially, a token eventually stays in one of two hemispheres. On the positive side it converges exponentially. On the negative side the projective coordinates satisfy a perturbed diagonal equation. `Diagonal.ray` selects a dominant group of modes. Analyticity and a one-dimensional crossing argument force convergence to a frozen equilibrium in `Row.classify`.
- **Sections 9–14** treat the difficult exceptional set. At any frozen equilibrium the derivative has a diagonal part and a rank-one term. A second leading direction supplies expansion. `rankOne` constructs a quadratic form whose growth persists for differences of nearby solutions, including in the presence of neutral modes. Bounded trajectories remaining there must have nonpositive quadratic form on their pairwise differences. Steinhaus' theorem rules out positive measure. A countable cover and a backward Grönwall estimate transfer this fact to initial conditions. The result is `one_more`.
- **Sections 15–20** handle the first token, changes of basis, measurability and causality. A countable test at integer times makes the Fubini argument explicit. `Runs.allVisits` assembles the induction for arbitrary sequence lengths.
- **Sections 21–23** obtain a global solution by modifying the vector field away from the product of spheres, then prove unit norm is preserved. The modification equals the original field on the invariant set. The angular measure calculation gives the surface law in the theorem.
- **Sections 24–26** use Mathlib's spectral theorem to reconstruct the original symmetric operator. They identify the projection, recover the original attention ODE, and discharge all intermediate hypotheses.

## Scope and sources

This is a proof of the symmetric specialization of Conjecture 2. It does not settle the general nonsymmetric case or the draft's additional statements about necessity, exceptional-set dimension or rescaled token spacing. Formal verification checks the encoded statement. Interpretation of the paper and priority of the result remain matters for independent review.

- Karagodin, Polyanskiy and Rigollet, [Clustering in Causal Attention Masking](https://arxiv.org/abs/2411.04990), NeurIPS 2024. The [author-hosted PDF](https://people.lids.mit.edu/yp/homepage/data/2024_transformers_causal.pdf) gives the equation on page 3 and Conjecture 2 on page 5.
- [Lean 4.24.0 kernel replay implementation](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean).
- [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

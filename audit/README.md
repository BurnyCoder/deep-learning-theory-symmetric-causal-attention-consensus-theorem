# Lean proof audit • 22 December 2026

**No proof defect was found in the two audited theorems.** Both passed Lean kernel replay and an independent type check in Nanoda. An extra test found a gap in the original verification procedure. An extra `False` premise made a test copy vacuously true while preserving its name and axiom list. The [extended checks](check.sh) compare the actual theorem types and derive a separate statement of the manuscript's Theorem 1.

The research sources are unchanged from [revision 6858b3a](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/tree/6858b3a3c904bb5375d67b63ca80f9ffb33d5839). This audit concerns [the core theorem](../SymmetricConjecture2.lean#L3133-L3160) and [the symmetric restriction of the ported DeepMind conjecture](../DeepMindBridge.lean#L90-L115). The unrestricted conjecture, priority claims and the paper-only Theorems 2, 3 and 8 lie outside this audit.

[Build, replay, controls and external checker output](results.txt) · [Upstream comparison](upstream.txt) · [Reproduction commands](#reproduction)

## What can go wrong

As [Ammanamanchi, Bhat and Biderman, ICML 2026](https://proceedings.mlr.press/v306/ammanamanchi26a.html) put it, “the kernel only checks that a proof establishes a formal statement”. The statement can still mistranslate the question or hold only because its assumptions are impossible. [LongCat-Flash-Prover, Appendix E, Table 6](https://arxiv.org/pdf/2603.21065#page=41) gives examples of changed targets, extra assumptions, early termination, altered definitions and local instances. The checks below also follow the distinctions in [Lean's guide to validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

| Risk | Evidence for this revision |
| --- | --- |
| Missing proof, `sorry`, `admit`, extra axioms or trust in native evaluation | [InspectModules](InspectModules.lean#L29-L53) follows dependencies from **every** local declaration, including unused helpers, using [Lean's axiom collector](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Util/CollectAxioms.lean#L24-L50). The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. These are the standard assumptions of propositional extensionality, classical choice and quotient soundness. |
| Misleading printed output, skipped code, stale local builds or name collisions | [The runner](check.sh#L1-L48) hashes inputs, checks for unusual control and separator characters, creates a fresh build directory and treats warnings as errors. A separate process [rebuilds the kernel environment](InspectModules.lean#L55-L101) over a fixed list of Mathlib imports. It rejects duplicate names, new axioms, unsafe or partial declarations and missing targets. [Lean's replay routine](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean#L155-L174) would itself skip unsafe or partial declarations. |
| Hidden binders, changing the proposition or replacing a theorem with a definition | [CoreType](CheckPaper.lean#L13-L30) spells out the expected type, including type classes. Lean accepts the original proof directly at that type. The inspector compares the kernel types, allowing definitional equality for the core, and constructs the expected bridge type directly as `∀ d n : ℕ, SymmetricConjectureMultiTopEigenvalueClustering d n`. It also checks selected proof dependencies. |
| A definition or notation makes the conclusion easier than the manuscript | [Specification.lean](Specification.lean) imports only Mathlib and is elaborated before the research proof. [CheckPaper.lean](CheckPaper.lean#L57-L134) derives that independent statement. Source inspection of [the main file](../SymmetricConjecture2.lean), [statement](../DeepMindStatement.lean) and [bridge](../DeepMindBridge.lean) found no early exit, custom syntax, replacement elaborator or instance redefinition changing the claim. |
| A proof term that a single checker wrongly accepts | [Nanoda](https://lean-lang.org/doc/reference/latest/External-Kernels/), a [separate Rust implementation](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/src/tc.rs#L142-L180), checked the exported proofs and their dependencies with a [strict axiom list](nanoda.json). It accepted **46,785** declarations for the two research targets together. [The second export](results.txt#L65-L78) checked **47,334** declarations including the audit theorems. This total includes the first export's dependencies. |

The original [verification command](../verify.sh) also reproduced [its log](../verification.txt) byte for byte. [All 536 local declarations](results.txt#L44-L53) in the three research files replayed, including generated declarations. Replaying the four mathematical audit modules raised the total to 624. The larger external counts include dependencies from Lean and Mathlib.

## Does the theorem say what the paper says?

Read [the equation and Theorem 1](../paper/causal-attention.tex#L89-L121) alongside [the independent statement](Specification.lean#L20-L59). Its conclusion includes existence for every starting list, uniqueness on nonnegative times, and a nonzero leading projection and convergence of **every** token for almost every starting list. The score matrix is fixed before the almost-everywhere quantifier. There is no claim of a single exceptional set working for all scores simultaneously.

1. **Scores and mask.** [The independent field](Specification.lean#L31-L41) uses one arbitrary real matrix $A$, exponentiates $x_i^\top A x_j$ and includes every $j\le i$, including $i$. The [denominator is strictly positive](CheckPaper.lean#L42-L45) because the summand with $j=i$ is positive. [The comparison](CheckPaper.lean#L57-L79) takes $\beta=1$, $Q=I$, $K=A$ and uses the [equality of the two vector fields](../DeepMindBridge.lean#L18-L56) on unit vectors.
2. **Endpoint and quantifiers.** The [core solution predicate](../SymmetricConjecture2.lean#L2987-L3005) uses an ordinary derivative at zero. The [comparison predicate](Specification.lean#L43-L47) accepts a right derivative there. For negative time [extend the path](CheckPaper.lean#L80-L108) by $x(0)+t f(x(0))$, with $f$ the vector field. Both one-sided derivatives then agree. Only nonnegative times enter uniqueness. The [final proof](CheckPaper.lean#L110) handles every positive finite length, including one token.
3. **Probability and projection.** The core uses an unnormalized product of surface measures. [Normalization and total mass one](CheckPaper.lean#L34-L55) rule out a vacuous almost-everywhere conclusion from a zero measure. To compute [the limit](../SymmetricConjecture2.lean#L3063-L3064), project the first token's initial vector orthogonally **onto** the leading eigenspace and divide by the norm of the projection. The theorem explicitly proves this projection is nonzero almost everywhere.

### Relation to the upstream statement

[Seven source excerpts](upstream.txt) were compared with the pinned [Google DeepMind definitions](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean#L691-L711) and [Tau Ceti sphere measure](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Uniform/Sphere/Basic.lean#L72-L80) line by line, ignoring line endings. The [local restricted proposition](../DeepMindStatement.lean#L66-L110) changes the name and adds symmetry of $V$. It retains the strict bound for **nonzero** vectors in the orthogonal complement. At zero that strict inequality would be impossible. Projection follows the “normalized $L$-component” in [Karagodin, Polyanskiy and Rigollet, Conjecture 2](https://arxiv.org/pdf/2411.04990#page=5) and [DeepMind's explanation, item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md#L85-L86).

[The bridge](../DeepMindBridge.lean#L58-L111) derives the upper eigenvalue bound from symmetry and the strict complement inequality. Some hypotheses in the port are redundant for this proof. The source comparison covers the selected declarations under [different Lean versions](../third_party/README.md). It does not certify all dependencies across Lean 4.24.0 and upstream Lean 4.36.0.

## Can the hypotheses actually hold?

The [ported solution predicate](../DeepMindStatement.lean#L60-L64) requires the differential equation for **every real time**. An assertion about all such solutions could be vacuous even with a forward existence theorem. [AllTime.lean](AllTime.lean#L38-L93) proves that every starting list has a sphere-valued solution for all real times and arbitrary fixed $\beta,Q,K,V$. It uses the [cutoff and global existence lemmas](../SymmetricConjecture2.lean#L2516-L2609). Along this auxiliary flow, $g(t)=\|x_i(t)\|^2-1$ satisfies $g'=c(t)g$ with $c$ continuous. Uniqueness between zero and any real $t$ gives $g(t)=0$, so the cutoff stays one. This establishes existence in both time directions. The original uniqueness claim remains forward in time.

For a concrete test, take $V=\operatorname{diag}(1,1,1/2,-1)$ and three tokens. [Witness.lean](Witness.lean#L14-L117) proves all the spectral hypotheses, including exact leading dimension two and the characteristic-root condition. It applies the bridge for arbitrary $\beta,Q,K$ and uses the independent theorem at $A=0$ only to obtain a score-independent fact about the initial projection.

Here $n=3>m=2$ and $d-m=2$, outside the length and codimension cases in [Yi, Theorems 6.4 and 6.5](https://arxiv.org/pdf/2611.39030#page=12). To check the remaining half-space condition, write $a,b,c$ for the two leading coordinates of the three projected vectors and $[a,b]$ for the determinant of their two columns. [Consider the open set](Witness.lean#L118-L164) where $[a,b],[b,c],[c,a]$ are positive. It contains the triple $(1,0),(0,1),(-3/5,-4/5)$ with zero lower coordinates. The identity

$$
[a,b]c+[b,c]a+[c,a]b=0
$$

precludes any vector having positive inner product with all three projections. [The surface law gives this set positive measure](Witness.lean#L166-L195), using [Mathlib's polar-coordinate formula](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L43-L63). Intersecting with the almost-everywhere conclusion [proves positive measure of starts with converging solutions and no common open half-space](Witness.lean#L197-L215). This does not certify the particular triple's trajectory or the [paper's exact probability of $1/4$](../paper/causal-attention.tex#L162-L172).

## Negative controls

These tests use disposable copies. The [original replay](../ReplayProof.lean#L38-L42) checks the target name and declaration kind. The [original script](../verify.sh#L17-L32) checks printed axiom lists. Neither comparison fixes the entire theorem type. The original command is retained for reproducing the earlier log. Use the extended command below for statement checks.

| Deliberate change | Observed result |
| --- | --- |
| Add `(_extra : False)` to the bridge | Compilation, the printed axiom check and original replay still passed. The new comparison rejected the changed type. |
| Append an unused local axiom | The target's own axiom list stayed unchanged. The inspector rejected the local axiom. |
| Add an unused theorem proved by `sorry` and allow the warning for that copy | The inspector found `sorryAx` through the unused theorem. |
| Replace the last exported proof term by its type | Nanoda rejected the ill-typed term. |
| Reverse `z ≠ 0` in a copy of the upstream statement | The comparison rejected the altered excerpt at lines 691–711. |

[Control code](check.sh#L50-L147) · [Run log](results.txt) · [Upstream control](upstream.txt)

## Reproduction

From a trusted checkout with the [pinned Lean toolchain](../lean-toolchain), Bash and Python 3, run the following at the project root.

```bash
lake exe cache get
lake env bash audit/check.sh --controls
python3 third_party/check_statement.py --online
```

For a direct comparison from local downloads supply the pinned `Defs.lean` and `Basic.lean` as arguments to [the comparison script](../third_party/check_statement.py). To reproduce the upstream control, replace `z ≠ 0` with `z = 0` in lines 691–711 of a temporary copy of `Defs.lean` and repeat the comparison against that copy.

For the additional Rust check, build [lean4export for Lean 4.24.0](https://github.com/leanprover/lean4export/tree/f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd) and [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). The following uses an empty temporary directory for the two tools. The recorded run used Rust 1.90.0, the release Lean binary and prebuilt Mathlib dependencies on `LEAN_PATH`.

```bash
tools_dir="$(mktemp -d)"
git clone https://github.com/leanprover/lean4export.git "$tools_dir/lean4export"
git -C "$tools_dir/lean4export" checkout f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd
(cd "$tools_dir/lean4export" && lake build)
git clone https://github.com/ammkrn/nanoda_lib.git "$tools_dir/nanoda"
git -C "$tools_dir/nanoda" checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$tools_dir/nanoda" && cargo build --release --locked)
export LEAN4EXPORT="$tools_dir/lean4export/.lake/build/bin/lean4export"
export NANODA_BIN="$tools_dir/nanoda/target/release/nanoda_bin"
lake env bash audit/check.sh --external --controls
```

The external control expects the diagnostic of the pinned checker. [The script](check.sh#L90-L149) exports named theorems with their dependencies, requires the checker to find each root and checks for success with no skipped axioms. The displayed names are a lookup check. The theorem type comparisons use Lean expressions.

**Limits of the audit.** These tests assume trusted tools, checker inputs and build environment. They do not sandbox arbitrary Lean programs or implement [`lake comparator --paranoid`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). The separate formulation gives another statement to review against the mathematics. Its fidelity to the intended model still requires human judgment.

# Source provenance and statement comparison

The checked result in [DeepMindBridge.lean](../DeepMindBridge.lean) is `Papers.arxiv_2411_04990.symmetric_multi_top`. It proves the symmetric restriction of `Papers.arxiv_2411_04990.ConjectureMultiTopEigenvalueClustering`. The original, unrestricted proposition remains a definition.

## Which files were used?

- Google DeepMind, [formal-papers-2024, revision 386f845d](https://github.com/google-deepmind/formal-papers-2024/tree/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990), in particular [Defs.lean](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/Defs.lean) and [the authors' explanation of the projection convention, item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md).
- [Tau Ceti uniform sphere law, revision d91980bd](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Uniform/Sphere/Basic.lean#L72-L80), pinned by [DeepMind's manifest](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/lake-manifest.json). Copyright © 2026 The Tau Ceti contributors. All rights reserved.

[DeepMindStatement.lean](../DeepMindStatement.lean) contains a source port. We retained the namespaces, declaration bodies, and parameters listed below. We replaced the module wrapper and imports to compile on [this project's Lean 4.24.0](../lean-toolchain), omitted unrelated declarations and added the restricted definition. Upstream pins [Lean 4.36.0](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/lean-toolchain). This verifies a source-level match for the selected declarations and a kernel proof against the local dependencies. It does not certify binary compatibility or equivalence of all imported Mathlib definitions between those releases.

| Declaration | Upstream lines | Local lines |
| --- | --- | --- |
| `uniformSphereMeasure` with parameters | Tau Ceti 72–80 | [26–34](../DeepMindStatement.lean#L26-L34) |
| `tangentProj` | Defs 101–103 | [40–42](../DeepMindStatement.lean#L40-L42) |
| `matrixToCLM` | Defs 155–157 | [44–46](../DeepMindStatement.lean#L44-L46) |
| `causalAttentionZ` | Defs 231–233 | [48–50](../DeepMindStatement.lean#L48-L50) |
| `causalAttentionField` | Defs 248–254 | [52–58](../DeepMindStatement.lean#L52-L58) |
| `IsCausalAttentionSolution` | Defs 269–273 | [60–64](../DeepMindStatement.lean#L60-L64) |
| `ConjectureMultiTopEigenvalueClustering` | Defs 691–711 | [66–86](../DeepMindStatement.lean#L66-L86) |

Compare the last row with [the specialized definition](../DeepMindStatement.lean#L89-L110). Its sole additional hypothesis is `(matrixToCLM V).toLinearMap.IsSymmetric`. [The proof](../DeepMindBridge.lean#L90) requires no new identification hypotheses. It converts the inclusive sum, sphere-valued paths, product probabilities, and spectral bound. The all-real-time hypothesis implies the equation on nonnegative times. The theorem used here also establishes that the projected vector is almost surely nonzero. DeepMind's conclusion only asks for convergence when it is nonzero.

## Reproduce the comparison

Run `python3 third_party/check_statement.py` from the repository root for offline checks against pinned SHA-256 digests. Run `python3 third_party/check_statement.py --online` for direct comparison with both pinned upstream files, or pass their paths in the order `Defs.lean Basic.lean`. The comparison uses UTF-8 lines with line endings normalized. The script checks the exact edit to the specialization, too. Run `lake env bash verify.sh` to compile and replay all three modules. See [the recorded log](../verification.txt).

## Attribution

The selected third-party code is distributed under [Apache 2.0](Apache-2.0.txt). See the [DeepMind license](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/LICENSE) and [Tau Ceti license](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/LICENSE). The DeepMind statements adapt Nikita Karagodin, Yury Polyanskiy and Philippe Rigollet, [Clustering in Causal Attention Masking](https://arxiv.org/abs/2411.04990v2), copyright © 2024 the authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original formalization was AI-generated. This project selected and adapted its statements as described above and supplied a separate proof. No endorsement is implied. These materials are provided without warranties.

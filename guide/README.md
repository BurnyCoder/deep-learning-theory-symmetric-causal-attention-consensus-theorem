# How one token steers the others

**Libor Burian also known as Burny** · [Read from the beginning](01-start.md) · [Print or read the linked PDF](consensus-guide.pdf) · [Research paper](../paper/causal-attention.pdf)

Imagine two arrows of length one. In the [opening example](01-start.md) the first stays still. If the two arrows form an angle strictly between zero and a half-turn, the second turns toward the first. If the second arrow points exactly backward, the part of the pull that would turn it vanishes. How much does that one exception matter when we have a whole list of moving arrows?

The [first chapter](01-start.md) works through that question for two arrows. Starting with arithmetic, it introduces vectors, rates of change, attention and the meaning of “almost every.” The guide states the general results it uses from calculus, linear algebra and measure theory, with sources for further study.

**How far do you need to read?** Chapters 1–6 give the complete [Lean-verified proof of Theorem 1](../SymmetricConjecture2.lean#L3133-L3160). [Chapter 7](07-deepmind.md) shows how [that theorem proves the symmetric case of Google DeepMind’s statement](../DeepMindBridge.lean#L90-L111). Neither proof uses Theorems 2, 3 or 8. Chapters 8–10 explain those additional results, which have paper proofs only.

## Read the proof

| Chapter | Question | Paper | PDF page |
| --- | --- | --- | ---: |
| [1. How one token steers the others](01-start.md) | What does the prediction say, and how do you read it in Lean? | §1 | 2 |
| [2. Choosing coordinates and constructing the motion](02-flow.md) | Why does the equation have a unique solution for all future times? | §2.1 | 12 |
| [3. Making the first direction visible](03-rows.md) | What forces an arrow to choose a side and then stay there? | §§2.2–2.3 | 21 |
| [4. Why a token on the opposite side has a limit](04-limits.md) | What prevents its direction and its distance from oscillating forever? | §3 | 29 |
| [5. Why opposite-side limits are rare](05-volume.md) | How can a family of paths end up occupying zero volume? | §§4.1–4.2 | 36 |
| [6. From one row to all tokens](06-consensus.md) | How do results for individual arrows imply the claim for almost every list? | §4.3 | 44 |
| [7. Matching the Google DeepMind statement](07-deepmind.md) | Which assumptions are preserved, and how does the checked theorem imply the desired conclusion? | §6 | 51 |
| [8. How large can the exceptional set be?](08-dimension.md) | How can we count the free coordinates in a family of failures? | §§1.1, 4.4–4.5 | 56 |
| [9. How fast do two tokens come together?](09-spacing.md) | Why do consecutive tokens become equally spaced to first order? | §5 | 60 |
| [10. When the lower coordinates rotate](10-periods.md) | How can sampling at fixed times recover a limiting direction? | Appendix A | 63 |

In Chapters 1–7 on GitHub, expand **Lean 4** beneath each argument. The 93 passages include all 3,394 source lines, with the original line numbers and links to the [checked revision](https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem/tree/f3f0450742c90333135340a37d10726942c03bc9). A section’s **Sources** links point to background mathematics, previous results or library implementations. For a formalized derivation the accompanying Lean passage is the primary reference. The [source index](../SOURCES.md) also identifies the paper derivations and the role of each earlier result.

In the [PDF](consensus-guide.pdf), the numbered **Lean** links jump to the relevant code starting on page 68. The shaded headings take you back. The right margin gives a page number to use in print. **Source** opens the exact lines online. If a browser preview ignores internal links, open the downloaded PDF in a PDF reader. Long lines wrap in print. The PDF arranges passages in teaching order. The line numbers refer to the original files, which preserve the order needed to compile them.

| PDF label | Source | Purpose |
| --- | --- | --- |
| Lean | [SymmetricConjecture2.lean](../SymmetricConjecture2.lean) | Theorem 1, including existence, uniqueness and the limit |
| Lean S | [DeepMindStatement.lean](../DeepMindStatement.lean) | The upstream definitions and the single added symmetry condition |
| Lean B | [DeepMindBridge.lean](../DeepMindBridge.lean) | The proof using DeepMind’s choices of sums, paths and probabilities |

The [statement comparison](../third_party/README.md) records both upstream revisions and the difference in Lean versions. The [verification record](../verification.txt) reports the kernel checks. Reading a proof and verifying a proof term answer different questions. The first helps you decide whether the definitions describe the intended model. The second checks that the stated conclusion follows from the formal assumptions.

## Check and build the guide

From the repository root, run `python3 guide/build.py` with Python 3.10 or later. This check uses the standard library. It compares every displayed Lean passage with the cited source lines, checks each Lean link against the expected revision, filename and line range, and rejects missing or repeated lines. To compile and replay the proof itself, follow the [Lean instructions](../README.md#reproduce-the-lean-checks).

Use `python3 guide/check_sources.py` to check that each code block has a preceding explanation, every guide topic has sources and the [citation index](../SOURCES.md) agrees with both the guide and the paper. These are local consistency checks. They do not retrieve remote web pages or decide whether a reference proves a claim. See [the review record](../AUDIT.md) for what was compared against original sources.

To rebuild the reading edition install [Pandoc](https://pandoc.org/installing.html), [TeX Live](https://tug.org/texlive/) including pdfLaTeX, and the fonts DejaVu Sans Mono, Noto Sans Math and Noto Sans Canadian Aboriginal. Run the following in a Python environment.

```bash
python3 -m pip install PyMuPDF reportlab
python3 guide/build.py --pdf
python3 guide/check_links.py
```

The [build script](build.py) uses [Pandoc’s Markdown reader](https://pandoc.org/MANUAL.html#pandocs-markdown), [layout.tex](layout.tex), [ReportLab](https://docs.reportlab.com/reportlab/userguide/) and [PyMuPDF](https://pymupdf.readthedocs.io/en/latest/page.html). It looks for the `dejavu/` and `noto/` font directories under `/usr/share/fonts/truetype`. Set `GUIDE_FONTS` to a different parent directory if necessary. It checks the source passages before typesetting and the links between prose and code after assembly. The [link checker](check_links.py) also checks the chapter pages above against the PDF bookmarks and verifies that the PDF contains the chapters’ web links. Supply `--mathlib .lake/packages/mathlib` to check Mathlib source locations after installing the Lean dependencies.

**AI disclosure**

Proof generated by ChatGPT. Libor Burian also known as Burny pointed ChatGPT at this problem.

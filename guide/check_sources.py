"""Generate and check the article and reading-guide source index (standard library)."""
from __future__ import annotations

import argparse
import re

import build

ROOT, HERE, WEB = build.ROOT, build.HERE, build.WEB
TEX = "paper/causal-attention.tex"
OUT = ROOT / "SOURCES.md"
PAPER_REV = "3b96618c0a0e7231b3d3812f0a4a29ab3d081660"
# Each entry begins a contiguous passage in the TeX file. The middle field is a
# human description of the argument. Extra references supplement inline citations.
# Numbers point to chapters, pNN to paper lines, lNN to lines of the main proof.
PASSAGES = r"""
68|Abstract. Symmetric result, earlier regimes, separate refinements|l3133 p206 p224 p1027
89|§1. Inclusive causal mask, tangent velocity and arbitrary score matrix|1 l2987
106|Theorem 1. Quantifiers, global solution, uniqueness and almost-sure limit|6 l3133
123|Distance to the limit versus distance between tokens|9 p832
129|§1.1. Identity theorem, time change, Conjecture 2 and choice of projection|7
147|What Yi proves for a moving prefix, including the one-dimensional complement|4
162|Three projected directions. Wendel probability and conditioning|8 l3133
173|§1.2. Particle models, undirected sphere consensus and other causal hypotheses|KPR
183|Simple spectrum, plane reduction and the counterexample to Conjecture 1|Yi
191|Mean-field maximizers, full attention and multistability|CLPR KY Altafini AltafiniD
197|Rank, masks, recurrent memory and the limits of the model|Dong Wu Gao p89
206|§1.3. Definition of the exceptional set, sharp dimension and converse|8 p655 p718
224|Theorem 3. Simultaneous vector limit and logarithmic exponent|9 p759
239|Earlier linear rates, vector refinement and proof organization|9 p799 l3133
255|§2.1. Ordered eigenbasis, repeated direction and representing the field|2
269|Clipping, global Lipschitz bound and joining short solutions|2
289|Propagation of unit length, uniqueness and prefix independence|2 l2017 l2672
305|§2.2. Reflection, involution, score transformation and conjugation|3
322|Row components, quotient rule and cancellation of the radial term|2
345|Exponential error conventions and converting coordinate estimates into distance|3 l94 l349 l1018
353|First row. Sign, ratios and the normalized matrix exponential|3
374|§2.3. Boundary comparison and decay in an inhomogeneous equation|3
387|Capture with exponentially converging predecessors|3 l1157
404|Positive ratio equations used for spacing and the extension|9 p322
413|§3. Negative chart, uniform lower bound on self-weight and slope coefficients|4 l949 l971 l1039 l1134
427|Persistent group and the identity for its squared length|4
446|Lower bound on total energy when the coefficient is negative at zero|4
457|Moving lower barrier for group energy|4
474|Rescaling errors and extracting a limiting direction|4
502|Nonvanishing test levels and the convergence of length|4
513|The frozen derivative vanishes and the limiting point is at rest|4
522|§4.1. Differentiating at rest and finding a positive direction|5
535|Rank-one term, choice of linear coordinates and a growing quadratic form|5 ScalarTools
562|Transferring strict growth to pairs with a moving prefix|5
578|§4.2. Steinhaus and the missing cone of differences|5
588|Pullback to initial data, bounded patches and the countable cover|5
606|§4.3. Measurable initializations, visits at integer times and goodness|6
624|Freezing earlier visits in a slice, product integration and induction|6
636|Radial projection, product scaling, undoing the coordinates and closing Theorem 1|6 l3133
655|§4.4. Local graph estimate, chain scaling and expanding differences|8
687|Time-one map on prefixes, codimension count and free later tokens|8
718|§4.5. Opposite pairs, local attraction and attainment of the bound|8 Teschl
752|Nonpositive leading eigenvalue and the sign of the second token|8
759|§5. Ratio subtraction and control of the coefficient errors|9
782|Linear rates, variation of constants, Grönwall and the convolution|9
799|Classical Cesàro eigenvectors and the integrated mode coefficients|9
818|A nonzero second-row vector outside a null event|9
832|Taylor remainder, simultaneous spacing and the rate squeeze|9
851|§6. Previous Lean developments and the scope of the present formalization|7 dm fx
867|§6.1. Translation between lengths, scores, paths, times and measures|1 6 l3133
887|§6.2. Pinned upstream proposition, source comparison and added hypothesis|7 statement compare
908|Transfer of the spectral bound, sum, tangent field, solution and probability law|7 bridge
925|Replay, axiom lists and dependency boundary|verify replay log
935|§7. Two observed scales and the orientation of pair differences|plot data p224
954|Matrices, seed, initialization, integrator and tolerances|sim versions
973|Fitted rates and vector residuals|sim data crosscheck diagnostics p832
995|Tolerance changes, drift, positive and negative controls|sim data crosscheck diagnostics p718 p1302
1006|§8. Scope comparison and obstruction to the return argument|4 p106 p1302
1017|Reproduction instructions, code and data|verify make sim data crosscheck
1027|Appendix A. Semisimple splitting, spectral projection, period and statement|10 p1071
1056|Real-part gap, small complements and a polynomial exceptional set of matrices|10 p129
1071|§A.1. Oblique coordinates and exponential capture|10 p387
1086|Time change, forward boundedness and the conditional coefficient limit|10 p322
1118|§A.2. Jordan grouping, auxiliary scalar, energy and cut derivative|10
1164|Cuts involving the auxiliary scalar and selection of one group|10 p1118
1183|Undoing the Jordan evolution and extracting a direction at return times|10 Axler Teschl
1204|§A.3. Approximating the sampled prefix by an arc|10 p1183
1219|Increasing return map and finitely many fixed points|10
1235|Vanishing sampling error and the one-way crossing argument|10 LimitTools
1250|Expansion over a period and the dimension estimate|10 p655 p687
1263|Extension of sharpness and rates to oblique projections|10 p718 p759 Teschl
1274|§A.4. Explicit oblique example|10 p1071
1293|Nilpotent lower block and the difference between gap conditions|10 p1027
1302|Two incommensurate rotations, exceptional orbit and remaining regimes|10 p1219
"""

ARTIFACTS = {
    "dm": ("DeepMind", "https://github.com/google-deepmind/formal-papers-2024/blob/"
           "386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md"),
    "fx": ("special cases", "https://github.com/fxeqxmulfx/transformer/blob/"
           "9cda45b7fb29ec7a11673868aa22d850bc908b98/src/Transformer/Causal/MainTheorem.lean#L139-L170"),
    "statement": ("statement", "DeepMindStatement.lean#L66-L110"),
    "compare": ("comparison", "third_party/check_statement.py"),
    "bridge": ("proof", "DeepMindBridge.lean"),
    "verify": ("check", "verify.sh"), "replay": ("replay", "ReplayProof.lean"),
    "log": ("log", "verification.txt"), "make": ("build", "paper/Makefile"),
    "plot": ("figure", "experiments/plot_spacing.py"), "sim": ("solver", "experiments/check_attention.py"),
    "crosscheck": ("independent solver", "experiments/crosscheck.py"),
    "diagnostics": ("sampled errors", "experiments/crosscheck.txt"),
    "data": ("data", "experiments/results.txt"), "versions": ("versions", "experiments/requirements.txt"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def link(label, target):
    return f"[{label}]({target})"


def line_ref(name, a, b=None):
    return str(name) + f"#L{a}" + (f"-L{b}" if b is not None and b > a else "")


def article(paths):
    lines = (ROOT / TEX).read_text(encoding="utf-8").splitlines()
    entries = [row.split("|") for row in PASSAGES.strip().splitlines()]
    starts = [int(a) for a, _, _ in entries]
    end = lines.index(r"\begin{thebibliography}{99}") + 1
    require(lines[starts[0]-1] == r"\begin{abstract}", "Recheck the first TeX range")
    require(starts == sorted(set(starts)) and starts[-1] < end, "Invalid TeX ranges")
    refs = [(m[1], i) for i, line in enumerate(lines, 1)
            if (m := re.match(r"\\bibitem\{([^}]+)\}", line))]
    bib = dict(refs)
    require(len(refs) == len(bib), "Duplicate bibliography entry")
    anchors = {**ARTIFACTS}
    for _, url in anchors.values():
        require(url.startswith("https://") or (ROOT / url.split("#")[0]).is_file(), url)
    for k, i in refs:
        anchors[k] = (k, line_ref(TEX, i))
    for i, path in enumerate(paths, 1):
        anchors[str(i)] = (f"Ch. {i}", f"guide/{path.name}")
    for a, b in zip(starts, starts[1:] + [end]):
        anchors[f"p{a}"] = (f"paper {a}", line_ref(TEX, a, b - 1))
    proof = (ROOT / "SymmetricConjecture2.lean").read_text(encoding="utf-8").splitlines()
    used, rows = set(), []
    for (a, subject, extra), b in zip(entries, starts[1:] + [end]):
        start = int(a)
        require(lines[start-1].strip(), f"Empty first line of TeX range {a}")
        text = "\n".join(lines[start-1:b-1])
        cited = [k.strip() for s in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", text)
                 for k in s.split(",")]
        used.update(cited)
        pointers = re.findall(r"\\proofline\{(\d+)\}\{([^}]+)\}", text)
        require(len(pointers) == text.count(r"\proofline"), f"Malformed proof link in {a}")
        code = []
        for number, printed in pointers:
            n = int(number)
            require(1 <= n <= len(proof), f"Invalid Lean line {n}")
            name = printed.replace(r"\_", "_").removeprefix("CSA.")
            match = re.match(r"^(?:theorem|def|structure|lemma|abbrev)\s+(\S+)", proof[n-1])
            require(match and match[1] == name, f"Lean line {n} does not declare {name}")
            code.append(f"l{n}")
        targets = []
        for k in dict.fromkeys(cited + code + extra.split()):
            if re.fullmatch("l[0-9]+", k):
                n = int(k[1:])
                require(1 <= n <= len(proof) and proof[n-1].strip(), f"Missing proof line {n}")
                targets.append(link(f"Lean {n}", line_ref("SymmetricConjecture2.lean", n)))
            else:
                require(k in anchors, f"Unknown reference {k}")
                targets.append(link(*anchors[k]))
        require(targets, f"No evidence listed for {subject}")
        label = link(f"{a}–{b-1}", line_ref(TEX, start, b-1))
        rows.append(f"| {label} | {subject} | {' · '.join(targets)} |")
    require(set(bib) == used, f"Bibliography and citations differ by {set(bib) ^ used}")
    return rows, len(bib)


def reading(paths, blocks):
    rows, source_links, source_lines = [], [], set()
    topics = passages = units = 0
    tex = (ROOT / TEX).read_text(encoding="utf-8").splitlines()
    paper_prefix = f"{WEB}/blob/{PAPER_REV}/{TEX}#"
    for ch, path in enumerate(paths, 1):
        content = path.read_text(encoding="utf-8")
        raw = content.splitlines()
        masked = build.BLOCK.sub(lambda m: "PASSAGE" + "\n" * m[0].count("\n"), content)
        require(len(raw) == len(masked.splitlines()), "Line offset changed")
        code = {content.count("\n", 0, m.start()) + 1: m for m in build.BLOCK.finditer(content)}
        view = f"{WEB}/blob/main/guide/{path.name}?plain=1"
        stop = masked.rindex("\n\n---")
        body = masked[:stop].splitlines()
        require(path.name.startswith(f"{ch:02}-") and body[2].startswith("# "), path.name)
        rows.extend(["", f"### {ch}. " + link(body[2][2:], f"guide/{path.name}"), "",
                     "| Topic and explanation | Background | Corresponding proof or calculation |",
                     "| --- | --- | --- |"])
        sections = [i for i, t in enumerate(body, 1) if t.startswith("## ")]
        topics += len(sections)
        # Sections with a chapter introduction before the first heading get an extra entry.
        if any(t.strip() for t in body[3:sections[0]-1]):
            sections.insert(0, 3)
        for start, end in zip(sections, sections[1:] + [len(body)+1]):
            title = "Introduction" if start == 3 else raw[start-1][3:]
            first = start + 1
            background = []
            for n in range(start+1, end+1):
                line = body[n-1] if n < end else ""
                if line.startswith("**Sources**"):
                    urls = re.findall(r"\[[^]]+\]\(([^)]+)\)", line)
                    require(urls and len(urls) == line.count("](")
                            and all(u.startswith("https://") for u in urls),
                            f"Check source links in {path.name} line {n}")
                    background.append(link(f"L{n}", line_ref(view, n)))
                    for url in urls:
                        if url.startswith(WEB + "/") and TEX in url:
                            part = re.fullmatch(r"L(\d+)-L(\d+)", url.removeprefix(paper_prefix))
                            require(part and 1 <= int(part[1]) <= int(part[2]) <= len(tex),
                                    f"Invalid paper revision or lines at {path.name} line {n}")
                            require(tex[int(part[1])-1].strip(), f"Empty paper reference in {url}")
                    source_links.extend(urls)
                    source_lines.add((ch, n))
                if n != end and n not in code:
                    continue
                prose = [i for i in range(first, n) if body[i-1].strip()
                         and not body[i-1].startswith("**Sources**")]
                if n == end and not prose:
                    continue
                require(prose and background, f"Missing exposition or sources in {path.name} at {n}")
                span = str(prose[0]) if len(prose) == 1 else f"{prose[0]}–{prose[-1]}"
                label = link(f"{title} · {span}", line_ref(view, prose[0], prose[-1]))
                if n in code:
                    tag, name, lo, hi, url, _ = code[n].groups()
                    require(blocks[passages][5] == url, f"Out of order passage at {n}")
                    require(" · " not in tag and "|" not in tag, tag)
                    short = {"SymmetricConjecture2": "Lean", "DeepMindStatement": "Statement",
                             "DeepMindBridge": "Bridge"}[name]
                    evidence = link(f"{short} {lo}–{hi}", url) + " · " + tag
                    passages += 1
                else:
                    evidence = ("Paper derivation and cited tools" if ch > 7
                                else "Definitions, worked steps or concluding explanation")
                rows.append(f"| {label} | {' · '.join(background)} | {evidence} |")
                units += 1
                first = n + 1
            require(background, f"Section without a source in {path.name} at {start}")
    require(passages == len(blocks), "Some Lean blocks have no explanation")
    require(len(source_lines) == sum(p.read_text(encoding="utf-8").count("**Sources**") for p in paths),
            "Some source lines have no index entry")
    return rows, topics, units, len(source_lines), len(source_links), len(set(source_links))


def index():
    paths = sorted(HERE.glob("[0-9][0-9]-*.md"))
    _, blocks = build.passages()
    paper, nrefs = article(paths)
    guide, topics, units, strips, links, unique = reading(paths, blocks)
    nlines = sum(b[4] - b[3] + 1 for b in blocks)
    intro = f"""# Sources and proof references

[README](README.md) · [Paper](paper/causal-attention.pdf) · [Reading guide](guide/README.md) · [Verification](verification.txt) · [Independent checks](AUDIT.md)

Use the [paper table](#paper) to find the support for a result. The [guide tables](#guide) pair each explanation with the source lines that support it. A reference to earlier work credits that result or method. A reference to this project's own proof identifies where to check a deduction, example or calculation.

## What the comparison establishes

- Karagodin, Polyanskiy and Rigollet prove almost-sure consensus for identity values in [Theorem 4.1, p. 4](https://arxiv.org/pdf/2411.04990#page=4), with [$d\\ge 2$ explicit in Lean](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/Papers/arxiv_2411_04990/GlobalCollapse.lean#L1161-L1168). [Conjecture 2, p. 5](https://arxiv.org/pdf/2411.04990#page=5) says “normalized $L$-component”. We use [DeepMind’s interpretation, item 9](https://github.com/google-deepmind/formal-papers-2024/blob/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2411.04990/README.md#L85-L86) for the projection and [exclude zero in the strict inequality](DeepMindStatement.lean#L73-L74).
- Yi gives the first-token formula in [Lemma 2.1](https://arxiv.org/pdf/2611.39030#page=4), the hypotheses in [§6](https://arxiv.org/pdf/2611.39030#page=10), and instability and fixed-prefix results in [Theorems 6.2–6.3](https://arxiv.org/pdf/2611.39030#page=11). [Theorems 6.4 and 6.5](https://arxiv.org/pdf/2611.39030#page=12) cover the common half-space test, almost-sure convergence for $n\\le m$ and the one-dimensional complement. Yi explicitly distinguishes fixed and moving predecessors, writing “The frozen prefix is an idealization of the moving prefix”. [Lemma B.1](https://arxiv.org/pdf/2611.39030#page=15) is the capture input. Given convergence, [Proposition 6.6](https://arxiv.org/pdf/2611.39030#page=12) gives exponential bounds below both decay scales. The [vector limit](guide/09-spacing.md) is a separate assertion.
- The [earlier formal work](README.md#relation-to-prior-work) proves a [dichotomy for the projected direction](https://github.com/fxeqxmulfx/transformer/blob/9cda45b7fb29ec7a11673868aa22d850bc908b98/src/Transformer/Causal/Section4_NegativeLeadingBranch.lean#L89-L117) and [instability conditional on a full nonconsensus limit](https://github.com/fxeqxmulfx/transformer/blob/9cda45b7fb29ec7a11673868aa22d850bc908b98/src/Transformer/Causal/Section4_SubspaceLimitInstability.lean#L83-L112). The [remaining branch]({ARTIFACTS["fx"][1]}) concerns $n>m$.
- Our [negative-side limit proof](guide/04-limits.md) handles multiple lower eigenvalue groups with a moving prefix. The [volume argument](guide/05-volume.md) and [product step](guide/06-consensus.md) give the almost-sure result for every fixed symmetric value matrix satisfying the hypotheses, including $n>m$ and $d-m\\ge2$ without the half-space test. The [numerical illustration](experiments/results.txt) is a diagnostic only.
- [DeepMind’s original statement](DeepMindStatement.lean#L66-L86), [the added premise](DeepMindStatement.lean#L89-L110), the [transferred proof](DeepMindBridge.lean#L90-L115) and [earlier formal special cases]({ARTIFACTS["fx"][1]}) have different roles. See the [version and statement comparison](third_party/README.md). The [remaining results](guide/08-dimension.md) on dimension, [spacing](guide/09-spacing.md) and [periodic groups](guide/10-periods.md) have mathematical proofs only.

The comparison is limited to the sources and revisions cited here, reviewed through 21 December 2026. A bibliographic search cannot certify absolute priority. The unrestricted nonsymmetric conjecture remains outside the verified statement.

## Paper

The first column partitions the [LaTeX source]({TEX}) from the abstract through the last example into {len(paper)} passages. Reference names open the corresponding bibliography entries with the original links. “Lean” points to a declaration in the core proof. “Paper” points to the supporting derivation. A chapter link opens the expanded explanation. All {nrefs} bibliography entries are used.

| Lines | Claim or step | Sources and supporting arguments |
| --- | --- | --- |"""
    reading_intro = f"""## Guide

The {topics} numbered topics and their introductions are divided into {units} passages. The first column opens the explanation in GitHub’s source view. Background links open the relevant **Sources** lines within that topic. These {strips} source lists contain {links} links to {unique} distinct targets. Citations within a topic carry forward to its later steps. The third column links to the exact code of the [checked revision]({WEB}/tree/{build.REV}) where there is a Lean counterpart.

The {len(blocks)} formal passages cover all {nlines:,} lines of the three mathematical source files, including definitions and comments. The [replay utility](ReplayProof.lean) is verification infrastructure. Standard background theorems are stated with sources. Algebraic identities, examples and deductions developed here are supported by their displayed steps or corresponding source code.

## How to check the index

Run `python3 guide/check_sources.py` from the repository root. It checks the paired snippets against the source, the presence of explanations and source lists, bibliography keys, declaration names at linked Lean lines, the expected revision and line ranges of guide citations to the paper, and the generated tables. After editing the paper, review the boundaries and descriptions in [the script](guide/check_sources.py) before running it with `--write`. The checks concern coverage and consistency. They cannot decide whether a reference entails a claim or whether every reader will find a step clear."""
    print(f"{len(paper)} paper ranges, {nrefs} references, {topics} guide topics, "
          f"{units} guide passages, {strips} lists, {links} links to {unique} targets")
    guide_intro, checks = reading_intro.split("## How to check the index")
    return "\n".join([intro, *paper, "", guide_intro.rstrip(), *guide, "", "## How to check the index" + checks]) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate SOURCES.md")
    args = parser.parse_args()
    expected = index()
    if args.write:
        OUT.write_text(expected, encoding="utf-8")
    elif not OUT.is_file() or OUT.read_text(encoding="utf-8") != expected:
        raise SystemExit("SOURCES.md needs review. Run guide/check_sources.py --write after review.")
    print("Source index matches the paper, guide and paired code.")

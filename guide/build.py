"""Check all displayed Lean passages and build the linked reading edition."""
from __future__ import annotations

import os
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FILES = ("SymmetricConjecture2", "DeepMindStatement", "DeepMindBridge")
REV = "f3f0450742c90333135340a37d10726942c03bc9"
WEB = "https://github.com/BurnyCoder/deep-learning-theory-symmetric-causal-attention-consensus-theorem"
BLOCK = re.compile(
    r"<details>\n<summary>Lean 4 · ([^\n]+?) · (\w+)\.lean (\d+)–(\d+)</summary>\n\n"
    r"\[View this passage in the checked source\]\(([^)]+)\)\n\n"
    r"```lean\n(.*?)\n```\n\n</details>", re.S)


def passages():
    src = {k: (ROOT / (k + ".lean")).read_text(encoding="utf-8").splitlines() for k in FILES}
    coverage = {k: Counter() for k in FILES}
    blocks, chapters = [], []
    for file in sorted(HERE.glob("[0-9][0-9]-*.md")):
        text = file.read_text(encoding="utf-8").split("\n\n", 1)[1].rsplit("\n\n---", 1)[0]
        ch = int(file.name[:2])

        def check(m):
            title, name, lo, hi, url, code = m.groups()
            a, b = int(lo), int(hi)
            expected = f"{WEB}/blob/{REV}/{name}.lean#L{a}-L{b}"
            if url != expected or code != "\n".join(src[name][a-1:b]):
                raise ValueError(f"{name} {a}-{b} differs from the checked source or its link")
            coverage[name].update(range(a, b+1))
            blocks.append((ch, title, name, a, b, url, src[name][a-1:b]))
            return f"PASSAGE{len(blocks)}END"

        prose = BLOCK.sub(check, text)
        if "<details>" in prose or "```lean" in prose:
            raise ValueError(f"Unmatched Lean block in {file}")
        chapters.append(prose)
    for name in FILES:
        if coverage[name] != Counter(range(1, len(src[name])+1)):
            raise ValueError(f"Missing, duplicated or invalid lines in {name}")
        print(f"{name}: all {len(src[name])} lines reproduced exactly once")
    print(f"{len(chapters)} chapters and {len(blocks)} passages")
    return chapters, blocks


def typeset(tmp, chapters, blocks):
    document = (HERE / "layout.tex").read_text(encoding="utf-8")
    symbols = dict(zip("¬ικμωᵐᶠ•ℝ←→↔∀∂∃∧∨≃⊓⟨⟩⟪⟫𝓝𝓟",
        r"\neg \iota \kappa \mu \omega {}^m {}^f \bullet \mathbb{R} \leftarrow \to \leftrightarrow \forall \partial \exists \wedge \vee \simeq \sqcap \langle \rangle \langle\!\langle \rangle\!\rangle \mathcal{N} \mathcal{P}".split(), strict=True))

    def marker(m):
        key = int(m.group(1))
        ch, title, name, a, b, url, _ = blocks[key-1]
        letter = ("", "S", "B")[FILES.index(name)]
        return (r"\leanpart{" + str(key) + "}{" + letter + str(a) + "--" + str(b)
                + "}{" + title + "}{" + url.replace("#", r"\#") + "}")

    for md in chapters:
        tex = subprocess.run(["pandoc", "-f", "markdown-auto_identifiers", "-t", "latex",
                              "--wrap=none"], input=md, capture_output=True, check=True, text=True).stdout
        tex = re.sub(r"PASSAGE(\d+)END", marker, tex)
        tex = re.sub(r"^\\textbf\{Sources\} · (.+)$",
                     lambda m: r"\refstrip{Sources\enspace " + m[1] + "}", tex, flags=re.M)
        tex = tex.replace(r"\subsection{", r"\Needspace{7\baselineskip}\subsection{")
        for char, repl in symbols.items():
            tex = tex.replace(char, r"\ensuremath{" + repl + "}")
        document += "\n\\clearpage\n" + tex
    document += "\n\\end{document}\n"
    (tmp / "reader.tex").write_text(document, encoding="utf-8")
    for run in range(3):
        build = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-file-line-error",
                                "-halt-on-error", "reader.tex"], cwd=tmp, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
        if build.returncode:
            raise RuntimeError(build.stdout.decode(errors="replace")[-1250:])
    log = (tmp / "reader.log").read_text(errors="replace")
    bad = re.findall(r"^.*(?:LaTeX Warning|Package .* Warning|Missing character|Overfull).*$", log, re.M)
    if bad:
        raise ValueError("\n".join(bad))


def finish(tmp, blocks):
    import fitz
    from reportlab.lib.colors import HexColor
    from reportlab.lib.pagesizes import A4
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.pdfgen.canvas import Canvas

    doc = fitz.open(tmp / "reader.pdf")
    first = len(doc)
    toc = doc.get_toc()
    chapter_titles = {i: row[1] for i, row in enumerate(toc, 1)}
    toc.append([1, "Lean 4 source passages", first+1])
    origins = {}
    for page in doc:
        for link in page.get_links():
            if link.get("uri", "").startswith("https://guide.invalid/"):
                key = int(link["uri"].split("/")[-1])
                assert key not in origins
                origins[key] = (page.number, link)
    assert set(origins) == set(range(1, len(blocks)+1))
    fonts = Path(os.environ.get("GUIDE_FONTS", "/usr/share/fonts/truetype"))
    for name, path in (("Code", "dejavu/DejaVuSansMono"),
                       ("Math", "noto/NotoSansMath-Regular"),
                       ("Extra", "noto/NotoSansCanadianAboriginal-Regular")):
        pdfmetrics.registerFont(TTFont(name, str(fonts / (path + ".ttf"))))
    glyphs = {"𝓝": "Math", "𝓟": "Math", "ᗮ": "Extra"}
    w, h = A4
    out = Canvas(str(tmp / "sources.pdf"), pagesize=A4, invariant=1, pageCompression=1)
    ink, gray, teal, pale, black = map(HexColor,
        ("#183650", "#485E6F", "#006660", "#E6F3F0", "#15273B"))
    jumps, back = {}, []
    current = None
    y = h

    def begin(ch, name):
        nonlocal current, y
        if current:
            out.showPage()
        page = first + out.getPageNumber() - 1
        if not current or ch != current[0]:
            toc.append([2, f"{ch}. {chapter_titles[ch]}", page+1])
        current = (ch, name)
        out.setFillColor(ink)
        out.setFont("Helvetica-Bold", 9.5)
        out.drawString(36, h-33, f"LEAN 4     /     CHAPTER {ch}")
        out.setFillColor(teal)
        out.drawRightString(w-36, h-33, name + ".lean")
        out.setStrokeColor(HexColor("#BBCECF"))
        out.line(36, h-41, w-36, h-41)
        out.setFont("Helvetica", 9.5)
        out.drawString(36, 27, "Contents")
        back.append((page, fitz.Rect(34, h-39, 82, h-20), 0, 0))
        out.setFillColor(gray)
        out.drawCentredString(w/2, 27, chapter_titles[ch])
        out.drawRightString(w-36, 27, str(page+1))
        y = 52

    def heading(key, title, continued=False):
        nonlocal y
        page = first + out.getPageNumber() - 1
        if not continued:
            jumps[key] = (page, y)
            toc.append([3, title, page+1])
        origin, link = origins[key]
        out.setFillColor(pale)
        out.rect(36, h-y-19, w-72, 19, stroke=0, fill=1)
        out.setFillColor(ink)
        out.setFont("Helvetica-Bold", 9.25)
        out.drawString(43, h-y-13, title + ("  (continued)" if continued else ""))
        out.setFillColor(teal)
        out.setFont("Helvetica", 9.25)
        out.drawRightString(w-44, h-y-13, f"Back to p. {origin+1}")
        back.append((page, fitz.Rect(36, y, w-36, y+19), origin,
                     max(0, link["from"].y0-240)))
        y += 32

    for key, (ch, title, name, start, end, url, lines) in enumerate(blocks, 1):
        pitch = {1: 9.7, 3: 10.1}.get(ch, 10.45)
        if current != (ch, name) or y + 32 + pitch * min(4, len(lines)) > h-43:
            begin(ch, name)
        heading(key, title)
        for number, line in enumerate(lines, start):
            # A visual wrap preserves every character. The margin gives source line numbers.
            parts = []
            remaining = line
            while len(remaining) > 101:
                cut = remaining.rfind(" ", 63, 101)
                cut = 100 if cut < 0 else cut + 1
                parts.append(remaining[:cut])
                remaining = "    " + remaining[cut:]
            parts.append(remaining)
            if y + (len(parts)-1)*pitch > h-46:
                begin(ch, name)
                heading(key, title, continued=True)
            out.setFillColor(gray)
            out.setFont("Helvetica", 7.7)
            out.drawRightString(59, h-y, str(number))
            color = (gray if line.lstrip().startswith(("--", "/-", "* ", "-/"))
                     else teal if line.startswith(("def ", "lemma ", "theorem ", "structure ",
                                                   "namespace ", "abbrev ", "noncomputable "))
                     else black)
            for part in parts:
                out.setFillColor(color)
                size = 8.05
                x = 68
                for run in re.split(r"([𝓝𝓟ᗮ])", part):
                    if run:
                        font = glyphs.get(run, "Code")
                        out.setFont(font, size)
                        out.drawString(x, h-y, run)
                        x += pdfmetrics.stringWidth(run, font, size)
                assert x < w-28, (x, part)
                y += pitch
        y += 3
    out.save()
    with fitz.open(tmp / "sources.pdf") as code:
        # Some ReportLab versions emit non-BMP characters directly in the ToUnicode
        # table. Encode these as UTF-16 surrogate pairs for search and copy.
        for xref in range(1, code.xref_length()):
            if code.xref_is_stream(xref):
                data = code.xref_stream(xref)
                if data and b"beginbfchar" in data:
                    fixed = data
                    for char in "𝓝𝓟":
                        fixed = re.sub(b"<%X>" % ord(char),
                                       b"<" + char.encode("utf-16be").hex().upper().encode() + b">",
                                       fixed, flags=re.I)
                    if fixed != data:
                        code.update_stream(xref, fixed)
        doc.insert_pdf(code)
    for key, (origin, link) in origins.items():
        page = doc[origin]
        index, top = jumps[key]
        rect = link["from"]
        assert rect.x1 < 422
        page.delete_link(link)
        page.insert_text((427, rect.y1-2), f"p. {index+1}", fontsize=8.5, fontname="helv",
                         color=(0, .4, .376))
        page.insert_link(dict(kind=fitz.LINK_GOTO, page=index, to=fitz.Point(0, top-6),
                              **{"from": fitz.Rect(rect.x0, rect.y0, 456, rect.y1)}))
    for page, rect, target, top in back:
        doc[page].insert_link(dict(kind=fitz.LINK_GOTO, page=target, to=fitz.Point(0, top),
                                   **{"from": rect}))
    doc.set_toc(toc)
    output = HERE / "consensus-guide.pdf"
    doc.save(output, garbage=4, deflate=True)
    doc.close()
    with fitz.open(output) as final:
        targets = Counter((p.number, a["page"]) for p in final for a in p.get_links()
                          if a["kind"] == fitz.LINK_GOTO)
        for key, (origin, _) in origins.items():
            dest = jumps[key][0]
            assert targets[origin, dest] and targets[dest, origin]
        assert all("guide.invalid" not in a.get("uri", "") for p in final for a in p.get_links())
        print(f"{output.name}: {first} reading pages + {len(final)-first} source pages")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--pdf"]):
        raise SystemExit("usage: python3 guide/build.py [--pdf]")
    chapters, blocks = passages()
    if "--pdf" in sys.argv:
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            typeset(folder, chapters, blocks)
            finish(folder, blocks)

"""Check this project's Markdown links, line references and PDF navigation offline.

Run from the root with PyMuPDF installed. Supply --mathlib DIR to also check
citations against a local checkout of the Mathlib revision in lake-manifest.json.
The test uses local files even for project permalinks. It cannot certify that a
server is reachable or that a historical file is identical to the current copy.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

import fitz

from build import HERE, ROOT, WEB


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=None)
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def check_location(file, fragment, pdfs):
    require(file.is_file(), f"Missing file {file}")
    if not fragment:
        return
    if match := re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment):
        a, b = int(match[1]), int(match[2] or match[1])
        require(1 <= a <= b <= len(lines(file)), f"Invalid lines {file}#{fragment}")
    elif match := re.fullmatch(r"page=(\d+)", fragment):
        require(file in pdfs and 1 <= int(match[1]) <= len(pdfs[file]),
                f"Invalid page {file}#{fragment}")
    else:
        # Only the simple English section headings used for navigation here.
        headings = {re.sub(r"[^\w -]", "", row.lstrip("# ").lower()).replace(" ", "-")
                    for row in lines(file) if row.startswith("#")}
        require(fragment in headings, f"Missing heading {file}#{fragment}")


def check(mathlib):
    article = ROOT / "paper/causal-attention.pdf"
    guide = HERE / "consensus-guide.pdf"
    pdfs = {file: fitz.open(file) for file in (article, guide)}
    web = set()
    local = set()
    expected = set()
    chapters = set(HERE.glob("[0-9][0-9]-*.md"))
    for doc in [ROOT / "README.md", ROOT / "SOURCES.md", ROOT / "AUDIT.md",
                ROOT / "third_party/README.md", HERE / "README.md", *sorted(chapters)]:
        for target in re.findall(r"\]\(([^)]+)\)", doc.read_text(encoding="utf-8")):
            url = urlsplit(target)
            if url.scheme:
                require(url.scheme == "https" and url.netloc, f"Unexpected URL {target}")
                web.add(target)
                if doc in chapters:
                    expected.add(target)
            else:
                file = (doc.parent / unquote(url.path)).resolve() if url.path else doc
                local.add((file, unquote(url.fragment)))
    for file, pdf in pdfs.items():
        links = [link for page in pdf for link in page.get_links()]
        for link in links:
            if "page" in link:
                require(0 <= link["page"] < len(pdf), f"Invalid destination in {file}")
        urls = {link["uri"] for link in links if "uri" in link}
        web.update(urls)
        if file == guide:
            require(expected <= urls, f"Links missing in PDF: {sorted(expected - urls)}")
            toc = [page for level, _, page in pdf.get_toc() if level == 1]
            index = (HERE / "README.md").read_text(encoding="utf-8")
            pages = [int(x) for x in re.findall(r"\| (\d+) \|$", index, re.M)]
            start = re.search(r"starting on page (\d+)", index)
            require(start and toc == pages + [int(start[1])] and len(pages) == len(chapters),
                    "Guide page numbers disagree with the PDF bookmarks")
        print(f"{file.name}: {len(pdf)} pages, {len(links)} link annotations")
    print(f"Guide: {len(expected)} distinct chapter URLs present in the PDF")
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    revision = next(p["rev"] for p in packages if p["name"] == "mathlib")
    prefix = "https://github.com/leanprover-community/mathlib4/blob/"
    citations = set()
    for target in web:
        url = urlsplit(target)
        if target.startswith(WEB + "/blob/"):
            _, path = target[len(WEB + "/blob/"):].split("/", 1)
            local.add((ROOT / unquote(urlsplit(path).path), unquote(url.fragment)))
        elif target.startswith(prefix):
            rev, path = target[len(prefix):].split("/", 1)
            require(rev == revision, f"Unpinned Mathlib reference {target}")
            citations.add((unquote(urlsplit(path).path), unquote(url.fragment)))
    for file, fragment in sorted(local):
        check_location(file, fragment, pdfs)
    print(f"Checked {len(local)} distinct local destinations including project URLs")
    if mathlib:
        for path, fragment in sorted(citations):
            check_location(mathlib / path, fragment, pdfs)
        print(f"Checked {len(citations)} Mathlib references against {mathlib}")
    else:
        print("Mathlib revision in links checked. Supply --mathlib DIR to check files and lines.")
    for pdf in pdfs.values():
        pdf.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path)
    check(parser.parse_args().mathlib)

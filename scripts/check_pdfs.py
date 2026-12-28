"""Rebuild v4.0.0 and inspect the native PDF 1.5 layout emitted by Tectonic 0.17."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from uuid import uuid4
import zlib

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
PAGES = 32
RELEASE_EPOCH = "1798502400"  # 2026-12-29 00:00 UTC
TRAILER_ID = re.compile(rb"/ID\[<[a-f0-9]{32}><[a-f0-9]{32}>\]")
PROBLEMS = re.compile(r"warning:|fatal error|missing character:|multiply defined|rerun to get|duplicate ignored|(?:LaTeX|Package \S+|Class \S+) Warning|Overfull|Underfull|already defined|duplicate (?:anchor|destination)|undefined (?:references|citations)|^!|\berror:|destination with the same identifier", re.I)
EDITIONS = ("main", "tlms-submission")
AUTHOR = "omoriray"
TITLE = "Extremal divisor-product indices, additive transfers and density phase transitions"


def extract(path):
    # Read xdvipdfmx's Flate streams and indexed object streams. Reject
    # other layouts rather than falling back to a signature-only check.
    data = path.read_bytes()
    assert data.startswith(b"%PDF-1.5") and data.rstrip().endswith(b"%%EOF")
    objects, streams = {}, {}
    for m in re.finditer(rb"(?m)^(\d+) 0 obj\n(.*?)\nstream\n", data):
        header = m[2]
        length = int(re.search(rb"/Length (\d+)", header)[1])
        body = zlib.decompress(data[m.end():m.end()+length])
        if b"/Type/ObjStm" in header:
            first = int(re.search(rb"/First (\d+)", header)[1])
            index = list(map(int, body[:first].split()))
            for i in range(0, len(index), 2):
                end = first + index[i+3] if i+3 < len(index) else len(body)
                objects[index[i]] = body[first+index[i+1]:end].strip()
        else:
            streams[int(m[1])] = body

    def ref(obj, key):
        return int(re.search(rb"/" + key + rb" (\d+) 0 R", obj)[1])

    def leaves(node):
        obj = objects[node]
        kids = re.search(rb"/Kids\[(.*?)\]", obj)
        if kids:
            for child in re.findall(rb"(\d+) 0 R", kids[1]):
                yield from leaves(int(child))
        else:
            yield node

    catalog, = (o for o in objects.values() if b"/Type/Catalog" in o)
    info, = (o for o in objects.values() if b"/Author<" in o)
    for field, expected in [(b"Author", AUTHOR), (b"Title", TITLE),
                            (b"Subject", "Preprint v4.0.0, December 29, 2026")]:
        encoded = re.search(rb"/" + field + rb"<([a-f0-9]+)>", info)[1]
        assert bytes.fromhex(encoded.decode()).decode("utf-16") == expected, field
    assert b"/CreationDate(D:20261229000000" in info
    root = ref(catalog, b"Pages")
    pages = list(leaves(root))
    assert len(set(pages)) == len(pages) == PAGES
    assert int(re.search(rb"/Count (\d+)", objects[root])[1]) == PAGES
    names = ref(objects[ref(catalog, b"Names")], b"Dests")
    targets = {}
    for leaf in leaves(names):
        pairs = re.findall(rb"\(([^()]+)\)(\d+) 0 R", objects[leaf])
        assert pairs
        for key, dst in pairs:
            assert key not in targets, ("duplicate destination", key)
            page = int(re.match(rb"\[(\d+) 0 R/XYZ ", objects[int(dst)])[1])
            targets[key] = pages.index(page)
    links = [re.search(rb"/GoTo/D\(([^()]+)\)", obj)[1]
             for obj in objects.values() if b"/GoTo" in obj]
    assert links and set(links) <= targets.keys()
    assert all(targets[f"page.{i}".encode()] == i-1 for i in range(1, PAGES+1))
    uris = sorted(re.findall(rb"/URI\((https://[^)]+)\)", b"\n".join(objects.values())))
    assert uris == [b"https://arxiv.org/abs/1204.0379",
                    b"https://sites.ualberta.ca/~karpenko/publ/csug22.pdf"]

    # Decode Latin Modern prose with the embedded Unicode maps. Compare
    # the entire page commands too, including Type 1 math and positioning.
    texts, commands = [], []
    for page in pages:
        obj = objects[page]
        content = streams[int(re.search(rb"/Contents\[(\d+) 0 R\]", obj)[1])]
        commands.append(content)
        fonts = objects[ref(obj, b"Resources")]
        text = []
        for font, block in re.findall(rb"/(F\d+) [\d.]+ Tf(.*?)(?=/F\d+ |$)", content, re.S):
            face = objects[ref(fonts, font)]
            if b"/Identity-H" not in face:
                continue
            cmap = streams[ref(face, b"ToUnicode")]
            codes = {int(a, 16): bytes.fromhex(b.decode()).decode("utf-16-be")
                     for a, b in re.findall(rb"(?m)^<(\w{4})> <(\w+)>$", cmap)}
            for run in re.findall(rb"<([a-f0-9]+)>", block):
                text.extend(codes[int(run[i:i+4], 16)] for i in range(0, len(run), 4))
        texts.append("".join(text))
        assert len(texts[-1]) > 300 and "??" not in texts[-1], page
    assert AUTHOR.upper() + "Abstract." in texts[0]
    assert "December29,2026(v4.0.0)" in texts[0]
    assert re.findall(r"Theorem([A-Z])\([A-Z]", "".join(texts)) == list("ABC")
    assert "References" in texts[-1] and "[5]" in texts[-1] and len(texts[-1]) > 1200
    return texts, commands, targets, links, uris


def compile_edition(name):
    # Use inherited workspace permissions on Windows (Python 3.13 mkdtemp sets 0700).
    folder = ROOT / (".build-" + uuid4().hex)
    folder.mkdir()
    try:
        tex = name + ".tex"
        shutil.copyfile(PAPER / tex, folder / tex)
        env = dict(os.environ, SOURCE_DATE_EPOCH=RELEASE_EPOCH)
        cmd = ["tectonic", "--keep-logs"]
        if os.name == "nt":
            (folder / "fonts.conf").write_text(
                "<fontconfig><dir>C:/Windows/Fonts</dir><cachedir>.</cachedir></fontconfig>",
                encoding="ascii")
            env.update(FONTCONFIG_FILE="fonts.conf", FONTCONFIG_PATH=".")
            cmd.append("--only-cached")
        log = folder / (name + ".build.log")
        with log.open("wb") as output:
            result = subprocess.run(cmd + [tex], cwd=folder, env=env,
                                    stdout=output, stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text("utf8"), file=sys.stderr)
            result.check_returncode()
        tex_log = (folder / (name + ".log")).read_text("ascii")
        for line in (tex_log + "\n" + log.read_text("utf8")).splitlines():
            assert not PROBLEMS.search(line), line
        assert f"({PAGES} pages," in tex_log
        pdf = name + ".pdf"
        fresh = extract(folder / pdf)
        print(f"PASS Tectonic {pdf}: {PAGES} pages, {len(fresh[2])} destinations, "
              f"{len(fresh[3])} internal links/bookmarks, clean logs")
        return (folder / pdf).read_bytes(), fresh
    finally:
        for item in folder.iterdir():
            item.unlink()
        folder.rmdir()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="replace PDFs after log and PDF checks")
    options = parser.parse_args()
    # xdvipdfmx includes the job name in the trailer ID. Check both builds
    # before distributing a single verified byte stream under both names.
    assert (PAPER / "main.tex").read_bytes() == (PAPER / "tlms-submission.tex").read_bytes()
    builds = [compile_edition(name) for name in EDITIONS]
    canonical, layout = builds[0]
    for data, fresh in builds:
        assert layout == fresh, "Different edition layouts or links"
        assert len(TRAILER_ID.findall(data)) == 1
        assert TRAILER_ID.sub(b"", data) == TRAILER_ID.sub(b"", canonical)
    paths = [PAPER / (name + ".pdf") for name in EDITIONS]
    if options.build:
        paths[0].write_bytes(canonical)
        shutil.copyfile(*paths)
    for path in paths:
        assert extract(path) == layout, f"Stale or inconsistent PDF: {path}"
    assert paths[0].read_bytes() == paths[1].read_bytes()
    print("SHA-256:", sha256(paths[0].read_bytes()).hexdigest())
    print("PASS both PDFs match independent rebuilds and are byte-identical")

"""Offline consistency checks for the launch site. No third-party dependencies."""

import json
import re
from hashlib import sha256
from html.parser import HTMLParser
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
DATA = SITE / "data"
REPO = "https://github.com/DanielleFong/hyperlean/blob/main/"


def require(ok, problem):
    if not ok:
        raise ValueError(problem)


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.path = path
        self.ids = set()
        self.urls = []
        self.title = False
        self.feed(path.read_text())

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if tag == "title":
            self.title = True
        if tag == "a" and "href" in attr:
            self.urls.append(attr["href"])
        if tag in {"img", "script"} and "src" in attr:
            self.urls.append(attr["src"])
        if "id" in attr:
            anchor = attr["id"]
            require(anchor not in self.ids, f"{self.path} repeats {anchor}")
            self.ids.add(anchor)


def check_pages():
    pages = {p: Page(p) for p in SITE.rglob("*.html")}
    for path, page in pages.items():
        require(page.title, f"Missing title on {path}")
        for url in page.urls:
            if url.startswith(REPO):
                require((ROOT / url[len(REPO) :].split("#")[0]).exists(), url)
                continue
            if not url.startswith(("/", "#")):
                continue
            asset, _, fragment = url.partition("#")
            target = SITE / asset.lstrip("/") if asset else path
            if target.is_dir():
                target = target / "index.html"
            require(target.is_file(), url)
            if fragment and target in pages:
                require(fragment in pages[target].ids, url)
    notes = pages[SITE / "methods/index.html"].ids
    require(
        {x for x in notes if x.startswith("note-")}
        == {f"note-{i:02d}" for i in range(1, 33)},
        "Wrong method inventory",
    )
    print(f"Checked {len(pages)} pages, 32 notes and all static project links.")


def read(name):
    return json.loads((DATA / name).read_text())


def check_results():
    full = read("matched.json")["cases"]
    scores = read("scores.json")
    sources = read("sources.json")
    repeats = [
        json.loads(line)
        for line in (DATA / "release-replay.jsonl").read_text().splitlines()
    ]
    require(
        set(full) == set(scores) == set(sources) == {r["label"] for r in repeats},
        "Missing case",
    )
    require(
        sum(c["declarations"] for c in full.values()) == 465358, "Check corpus size"
    )
    require(sum(c["bytes"] for c in full.values()) == 8246412047, "Wrong total bytes")
    home = (SITE / "index.html").read_text()
    for name, case in full.items():
        rows = case["rows"]
        require(
            len(rows) == 8 and all(r["exit"] == 0 and r["threads"] == 14 for r in rows),
            f"Run count, exit or worker mismatch for {name}",
        )
        require(
            [r["label"] for r in rows[:4]] == [r["label"] for r in rows[4:][::-1]],
            "Expected reversed trial order",
        )
        times = {}
        for label in ("HyperLean", "slean", "slean PGO", "nano-lean"):
            pair = [r for r in rows if r["label"] == label]
            require(len(pair) == 2 and pair[0]["binary"] == pair[1]["binary"], label)
            times[label] = median(r["wallNs"] for r in pair) / 1e9
        require(times == scores[name]["seconds"], f"Stale medians for {name}")
        gain = case["stockWall"] / times["HyperLean"]
        require(f"{gain:.1f}<em>×" in home, f"Wrong headline for {name}")
        verify = next(r for r in repeats if r["label"] == name)
        require(
            verify["sha256"] == case["sha256"]
            and verify["result"]["records"] == case["records"]
            and verify["result"]["ok"]
            and verify["result"]["status"] == "ready",
            name,
        )
        require(
            all(
                r["binary"] == verify["binary"]
                for r in rows
                if r["label"] == "HyperLean"
            ),
            "Release binary changed",
        )
        resident = read(f"resident-{name}.json")
        require(
            resident["source"] == case["sha256"]
            and resident["singleFlightChecks"] == 1
            and resident["sharedSameRequest"] == 31
            and resident["refused"] == [259, 781],
            "Resident result drift",
        )
    data = (SITE / "compare/index.html").read_text()
    embedded = json.loads(
        re.search('<script id="data" type="application/json">(.*?)</script>', data)[1]
    )
    require(
        embedded["receipts"]["matched.json"]
        == sha256((DATA / "matched.json").read_bytes()).hexdigest(),
        "Explorer uses a different input",
    )
    print(
        "Checked 24 matched runs, three release replays and three resident measurements."
    )


if __name__ == "__main__":
    check_pages()
    check_results()

"""Every theorem that docs/results.md names exists in the file it names."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FILE = re.compile(r"`((?:HumanTime|Shufflemath|Earlier)/[\w/]+\.lean)`")


def path(name):
    return ROOT / ("Shufflemath/" + name if name.startswith("HumanTime") else name)


class TestResultsPage(unittest.TestCase):
    def test_names(self):
        text = (ROOT / "docs/results.md").read_text()
        for name in FILE.findall(text):
            self.assertTrue(path(name).is_file(), name)
        checked = 0
        prices = path("HumanTime/HeadlineFactors.lean").read_text()
        for line in text.splitlines():
            if not line.startswith("|"):
                continue
            files = [path(f).read_text() for f in FILE.findall(line)] or [prices]
            for name in re.findall(r"`([A-Za-z][\w.]*_[\w.]*)`", FILE.sub("", line)):
                self.assertTrue(any(re.search(rf"^theorem {re.escape(name)}\b", t, re.M) for t in files), name)
                checked += 1
        self.assertGreater(checked, 20)

    def test_sources(self):
        keys = set(re.findall(r"^@\w+\{(\w+),", (ROOT / "references.bib").read_text(), re.M))
        for key in re.findall(r"`([a-z]+\d{4}\w+)`", (ROOT / "docs/results.md").read_text()):
            self.assertIn(key, keys)

    def test_links(self):
        for doc in ("README.md", "docs/results.md", "docs/README.md", "docs/how-to-shuffle.md", "docs/big-piles.md"):
            for link in re.findall(r"\]\((?!http)([^)#]+)", (ROOT / doc).read_text()):
                self.assertTrue(((ROOT / doc).parent / link).exists(), f"{doc}: {link}")

    def test_definitions(self):
        """What the main results rest on can be read without the rest of the library."""
        text = (ROOT / "Shufflemath/Definitions.lean").read_text()
        for name in re.findall(r"^(?:public )?import (\S+)", text, re.M):
            self.assertTrue(name.startswith("Mathlib."), name)


if __name__ == "__main__":
    unittest.main()

"""Link WP 42's theorem index and standalone kernel receipts to local sources."""
import csv
import re
import unittest
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

from verify import HERE, PIN, PROOFS, SOURCES, closure, digest, paths


RECORDS = HERE / "records" / "general"


def index(filename):
    with (RECORDS / filename).open(encoding="utf-8") as f:
        return [(row["module"], row["declaration"]) for row in csv.DictReader(f, delimiter="\t")]


def anchors(path):
    return re.findall(r"^#print axioms (\S+)$", path.read_text(encoding="utf-8"), re.MULTILINE)


class GeneralRecords(unittest.TestCase):
    def test_exact_coverage(self):
        imports, _ = closure((RECORDS / "roots.txt").read_text().split())
        modules = [src for src in SOURCES.glob("General*.lean")]
        self.assertTrue(modules)
        self.assertLessEqual({src.stem for src in modules}, set(imports))
        for table, files in [
            ("claims.tsv", modules),
            ("examples.tsv", list((HERE / "examples").glob("general_*.lean"))),
        ]:
            expected = [(src.stem, name) for src in files for name in anchors(src)]
            self.assertTrue(expected)
            self.assertEqual(len(expected), len(set(expected)), table)
            self.assertCountEqual(index(table), expected, table)

    def test_companions(self):
        # verify_example.py gives every independent source the same module
        # name in a private project. Reproduce that naming for the digest.
        folder = RECORDS / "companions"
        apps = {path.stem for path in (HERE / "examples").glob("general_*.lean")}
        self.assertEqual(apps, {p.stem for p in folder.glob("*.txt")})
        self.assertTrue(apps)
        for app in sorted(apps):
            with self.subTest(app=app), TemporaryDirectory() as tmp:
                src = HERE / "examples" / (app + ".lean")
                imports = re.findall(r"^import (\S+)$", src.read_text(encoding="utf-8"), re.MULTILINE)
                local, _ = closure(imports)
                self.assertNotIn("CheckedExample", local)
                root = Path(tmp)
                (root / "formal").mkdir()
                for path in paths(local):
                    copyfile(PROOFS / path, root / path)
                copyfile(src, root / "formal" / "CheckedExample.lean")
                names = sorted(local + ["CheckedExample"])
                lines = (folder / (app + ".txt")).read_text(encoding="utf-8").splitlines()
                self.assertEqual(len(lines), 7)
                self.assertEqual(lines[0], "source-sha256 " + digest(names, root))
                self.assertTrue(lines[1].startswith("Lean (version 4.19.0,"))
                self.assertEqual(lines[2], "mathlib " + PIN)
                count = sum(len(anchors(root / "formal" / (name + ".lean"))) for name in names)
                self.assertEqual(lines[3], "Named source theorems " + str(count))
                self.assertEqual(set(re.findall(r"[\w.]+", lines[4])),
                                 {"AXIOMS", "propext", "Quot.sound", "Classical.choice"})
                stats = re.fullmatch(r"AUDIT modules=(\d+) safe=(\d+) theorems=(\d+) "
                                     r"skipped_nonproofs=\d+ identical_theorem_copies=\d+", lines[5])
                self.assertIsNotNone(stats)
                self.assertEqual(int(stats[1]), len(names))
                self.assertTrue(0 < count <= int(stats[3]) <= int(stats[2]))
                self.assertEqual(lines[6], "KERNEL " + lines[5][6:])


if __name__ == "__main__":
    unittest.main()

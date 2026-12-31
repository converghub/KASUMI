"""Link the theorem indices and standalone kernel receipts of WPs 42 and 43 to local sources."""
import csv
import re
import unittest
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

from verify import HERE, PIN, PROOFS, SOURCES, closure, digest, paths


def index(filename):
    with filename.open(encoding="utf-8") as f:
        return [(row["module"], row["declaration"]) for row in csv.DictReader(f, delimiter="\t")]


def anchors(path):
    return re.findall(r"^#print axioms (\S+)$", path.read_text(encoding="utf-8"), re.MULTILINE)


class ArticleChecks:
    @property
    def records(self):
        return HERE / "records" / self.article

    def test_exact_coverage(self):
        imports, _ = closure((self.records / "roots.txt").read_text().split())
        modules = [src for src in SOURCES.glob(self.article.capitalize() + "*.lean")]
        self.assertTrue(modules)
        self.assertLessEqual({src.stem for src in modules}, set(imports))
        for table, files in [
            ("claims.tsv", modules),
            ("examples.tsv", list((HERE / "examples").glob(self.article + "_*.lean"))),
        ]:
            expected = [(src.stem, name) for src in files for name in anchors(src)]
            self.assertTrue(expected)
            self.assertEqual(len(expected), len(set(expected)), table)
            self.assertCountEqual(index(self.records / table), expected, table)

    def test_companions(self):
        # verify_example.py gives every independent source the same module
        # name in a private project. Reproduce that naming for the digest.
        folder = self.records / "companions"
        apps = {path.stem for path in (HERE / "examples").glob(self.article + "_*.lean")}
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
                self.check_audit(folder / (app + ".txt"), names, root)

    def check_audit(self, filename, names, root):
        lines = filename.read_text(encoding="utf-8").splitlines()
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


class GeneralRecords(ArticleChecks, unittest.TestCase):
    article = "general"


class EvolveRecords(ArticleChecks, unittest.TestCase):
    article = "evolve"

    def test_generated_grid(self):
        from examples import evolve
        from verify_evolve import snapshot

        with (self.records / "grid.csv").open(encoding="utf-8", newline="") as f:
            example = evolve.lean_case(*evolve.grid(f))
        self.assertEqual(example, (self.records / "case.lean").read_text(encoding="utf-8"))
        with TemporaryDirectory() as tmp:
            project = Path(tmp)
            key = snapshot(example, project)
            root = project / "proofs"
            names = sorted(p.stem for p in (root / "formal").glob("*.lean"))
            self.assertIn("CertifiedGrid", names)
            self.assertIn("evolve_shear", names)
            self.assertIn("evolve_grid", names)
            self.assertEqual(key, digest(names, root))
            self.check_audit(self.records / "grid-audit.txt", names, root)


if __name__ == "__main__":
    unittest.main()

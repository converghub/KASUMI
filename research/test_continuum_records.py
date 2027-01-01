"""Tie the two proof closures, claim index and numerical fixture to their receipts."""
import gzip
import hashlib
import io
import json
import re
import shlex
import sys
import unittest
from contextlib import redirect_stdout
from decimal import ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
from unittest.mock import patch

import replay_grid
from examples import continuum_budget as budget
from test_general_records import AuditReceipt, anchors, index
from verify import HERE, PIN, PROOFS, paths
from verify_continuum import APP, snapshot
from verify_example import sources


GRID = HERE / "records" / "grid_solution"
RESULT = HERE / "records" / "continuum_result"
ARCHIVE = GRID / "coupled-grid.txt.gz"


class ContinuumChecks(AuditReceipt, unittest.TestCase):
    def test_replayed_closures(self):
        for record in (GRID, RESULT):
            with self.subTest(record=record.name), TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "formal").mkdir()
                local, _, examples = sources(record.name)
                for path in paths(local):
                    copyfile(PROOFS / path, root / path)
                names = list(local)
                for name, data in examples.items():
                    module = "CheckedExample" if name == record.name else name
                    (root / "formal" / (module + ".lean")).write_bytes(data)
                    names.append(module)
                self.check_audit(record / "audit.txt", sorted(names), root)

    def test_rational_application_replay(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            modules, _, _ = snapshot(root)
            self.check_audit(RESULT / "audit.txt", modules, root)
            lines = (RESULT / "archive-audit.txt").read_text().splitlines()
            self.assertEqual(lines[7:], [
                f"Reused {len(modules)} local modules before full replay",
                "recheck-sha256 " + hashlib.sha256((HERE / "recheck.py").read_bytes()).hexdigest(),
            ])
            audit = root / "full.txt"
            audit.write_text("\n".join(lines[:7]) + "\n")
            self.check_audit(audit, sorted(modules + [APP]), root)

    def test_proof_index(self):
        modules = sources(RESULT.name)[2]
        self.assertTrue(set(sources(GRID.name)[2]) <= set(modules))
        coverage = []
        for module, data in modules.items():
            if not module.startswith("continuum_"):
                continue
            names = anchors(HERE / "examples" / (module + ".lean"))
            self.assertTrue(names)
            declared = re.findall(r"^(?:theorem|lemma) (\S+)", data.decode(), re.M)
            self.assertCountEqual(declared, [name.split(".")[-1] for name in names])
            coverage.extend((module, name) for name in names)
        self.assertEqual(len(coverage), 112)
        coverage.extend((APP, name) for name in anchors(HERE / (APP + ".lean")))
        self.assertCountEqual(coverage, index(RESULT / "claims.tsv"))
        self.assertEqual(len(coverage), len(set(name for _, name in coverage)))
        self.assertEqual(len(coverage), 114)
        manuscript = (HERE / "papers" / "continuum_result.typ").read_text()
        claims = re.findall(r'^#verified\(([^)]*)\)', manuscript, re.M)
        cited = {name for group in claims for name in re.findall(r'"([^"]+)"', group)}
        self.assertIn("from_archive", cited)
        self.assertLessEqual(cited, {name.rsplit(".", 1)[-1] for _, name in coverage})
        self.assertIn(("continuum_transfer", "Kasumi.Grid.Transfer.every"), coverage)
        self.assertIn(("continuum_barrier", "Kasumi.Onset.Barrier.no_recovery"), coverage)

    def test_benchmark_arguments(self):
        # No Lean installation is required here. The full invocation is also
        # exercised by the CAE check-coupled-lean target.
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "case with spaces.txt"
            path.write_text("fixture")
            retained = ("digest", Path(tmp))
            for flags in ([], ["--benchmark"]):
                with (
                    self.subTest(flags=flags),
                    patch.object(sys, "argv", ["replay_grid.py", *flags, str(path)]),
                    patch.object(replay_grid, "BUILD", Path(tmp)),
                    patch.object(replay_grid, "sources", return_value=()),
                    patch.object(replay_grid, "obtain", return_value=(Path(tmp), retained)),
                    patch.object(replay_grid, "snapshot", return_value=retained),
                    patch.object(replay_grid, "subprocess") as commands,
                    redirect_stdout(io.StringIO()),
                ):
                    commands.check_output.return_value = PIN
                    replay_grid.main()
                    commands.run.assert_called_once()
                    args = commands.run.call_args.args[0]
                    script = args[args.index("-c") + 1]
                    # Stop Lean's option parser before forwarding the program arguments.
                    self.assertEqual(shlex.split(script.splitlines()[-1])[-3:], ["--run", "--", "$@"])
                    self.assertEqual(args[-1 - len(flags):], [*flags, str(path.resolve())])
                    self.assertTrue(commands.run.call_args.kwargs["check"])

    def test_frame_widths_and_sign_threshold(self):
        values, bars = budget.frame(96)
        threshold = values[5] - (bars[6] - bars[7])
        self.assertTrue(Fraction("4.151e-8") < threshold < Fraction("4.152e-8"))
        for shift in (-1, 0, 1):
            cost = threshold + shift * Fraction("1e-16")
            prices = (cost / 5,) * 5
            result = budget.exported(bars, prices)
            self.assertEqual(result[:5], prices)
            self.assertEqual(result[5] - values[5], shift * Fraction("1e-16"))
            self.assertEqual(result[6:], bars[6:])
        for price in ((), (-1, 0, 0, 0, 0)):
            with self.assertRaises(ValueError):
                budget.exported(bars, price)
        for step in (-1, 97):
            with self.assertRaises(ValueError):
                budget.frame(step)
        for args, label in (([], "Fixed grid only"), (["--widths"] + ["0"] * 5, "unverified")):
            with patch.object(sys, "argv", ["budget", *args]), redirect_stdout(io.StringIO()) as out:
                budget.main()
            self.assertIn(label, out.getvalue())

    def test_recorded_endpoints(self):
        table = (GRID / "README.md").read_text()
        rows = [line.split("|")[1:4] for line in table.splitlines() if line.startswith("| ")][2:]
        names = ["衝撃波", "気液抵抗", "流体粘性", "固体粘性", "固体界面すべり",
                 "面積積分差", "時間離散化差", "反復停止差"]
        self.assertEqual([r[0].strip() for r in rows], names)
        values, bars = budget.frame(96)
        for i, (_, left, right) in enumerate(rows):
            lo = values[i] if i == 0 else values[i] - bars[i]
            hi = values[i] + bars[i]
            self.assertLessEqual(Fraction(left.strip()), lo)
            self.assertGreaterEqual(Fraction(right.strip()), hi)
            self.assertEqual(Fraction(left.strip()), Fraction(budget.decimal(lo, ROUND_FLOOR)))
            self.assertEqual(Fraction(right.strip()), Fraction(budget.decimal(hi, ROUND_CEILING)))

    def test_grid_evidence(self):
        for line in (GRID / "sources.sha256").read_text().splitlines():
            sha, rel = line.split("  ")
            self.assertEqual(hashlib.sha256((GRID / rel).read_bytes()).hexdigest(), sha, rel)
        data = gzip.decompress(ARCHIVE.read_bytes())
        signature = hashlib.sha256(data).hexdigest()
        report = json.loads((GRID / "comparison.json").read_text())
        self.assertEqual(report["archive_sha256"], signature)
        self.assertTrue(report["arrival_exact_projection"])
        self.assertEqual(report["arrival"]["time"], "5560/12579")
        self.assertEqual(len(report["max_channel_ratio"]), 8)
        for value in report["max_channel_ratio"].values():
            self.assertTrue(0 <= value <= 1)
        for motion in report["motion"].values():
            for value in motion["max_ratio_dv"]:
                self.assertTrue(0 <= value <= 1)
        log = (GRID / "replay.txt").read_text().splitlines()
        self.assertEqual(log[0].split()[-1], (GRID / "audit.txt").read_text().splitlines()[0].split()[-1])
        self.assertEqual(log[-2], f"Grid archive {signature} coupled-grid.txt")
        self.assertIn("4110 rational outputs", log[-3])
        checked = json.loads(log[-1])
        for key in ("same_sources", "passed", "lean_grid", "lean_benchmark"):
            self.assertIs(checked[key], True)
        lines = data.splitlines()
        self.assertEqual(lines[0], b"KASUMI-GRID 4")
        self.assertEqual(lines[1].split()[:5], [b"12", b"96", b"9648", b"23109", b"1704"])
        for line in lines[-97:]:
            row = list(map(Fraction, line.decode().split()))
            self.assertEqual(len(row), 42)
            self.assertTrue(all(x >= 0 for x in row[:5] + row[8:16]))
            self.assertEqual(sum(row[:5]), row[16])
            self.assertEqual(sum(row[:8]), row[18])
            self.assertGreaterEqual(row[14], row[15])
            for center, radius in zip(row[:8], row[8:16], strict=True):
                self.assertLessEqual(Fraction(budget.decimal(center - radius, ROUND_FLOOR)),
                                     center - radius)
                self.assertGreaterEqual(Fraction(budget.decimal(center + radius, ROUND_CEILING)),
                                        center + radius)
        self.assertTrue(all(x > 0 for x in row[:5]))
        self.assertLess(row[6] + row[14], 0)
        self.assertLess(abs(row[7]), row[15])


if __name__ == "__main__":
    unittest.main()

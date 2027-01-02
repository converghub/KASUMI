"""Link the theorem indices and standalone kernel receipts of WPs 42 onward to local sources."""
import csv
import re
import unittest
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
from unittest.mock import patch

from verify import HERE, PIN, PROOFS, SOURCES, closure, digest, paths
from verify_example import main as verify_example, sources


def index(filename):
    with filename.open(encoding="utf-8") as f:
        return [(row["module"], row["declaration"]) for row in csv.DictReader(f, delimiter="\t")]


def anchors(path):
    return re.findall(r"^#print axioms (\S+)$", path.read_text(encoding="utf-8"), re.MULTILINE)


class AuditReceipt:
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


class ArticleChecks(AuditReceipt):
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


class StandaloneArticle(AuditReceipt):
    """Check the entry and its exact chain of local example imports."""

    @property
    def records(self):
        return HERE / "records" / self.chain[0]

    def test_exact_coverage(self):
        article = self.chain[0]
        entry = HERE / "examples" / (article + ".lean")
        names = anchors(entry)
        self.assertTrue(names)
        self.assertEqual(len(names), len(set(names)))
        self.assertCountEqual(index(self.records / "claims.tsv"), [(article, n) for n in names])
        declared = re.findall(r"^(?:theorem|lemma) (\S+)", entry.read_text(), re.MULTILINE)
        self.assertCountEqual(declared, [n.rsplit(".", 1)[-1] for n in names])

    def test_imported_example(self):
        # Read each link independently of verify_example.sources. Only the
        # entry point is renamed in the isolated project used for replay.
        files = HERE / "examples"
        expected = {}
        for i, name in enumerate(self.chain):
            data = (files / (name + ".lean")).read_bytes()
            expected[name] = data
            imports = re.findall(r"^import (\S+)$", data.decode(), re.MULTILINE)
            if i + 1 < len(self.chain):
                local = [n for n in imports if not n.startswith("Mathlib.")]
                self.assertEqual(local, [self.chain[i + 1]])
            else:
                formal, _ = closure(imports)

        entry = self.chain[0]
        found = sources(entry)
        self.assertEqual(found, (formal, digest(formal), expected))
        self.assertEqual(list(found[2]), list(reversed(self.chain)))
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "formal").mkdir()
            for path in paths(formal):
                copyfile(PROOFS / path, root / path)
            for name, data in expected.items():
                module = "CheckedExample" if name == entry else name
                (root / "formal" / (module + ".lean")).write_bytes(data)
            names = sorted(formal + ["CheckedExample", *self.chain[1:]])
            self.check_audit(self.records / "audit.txt", names, root)


class KineticRecords(StandaloneArticle, unittest.TestCase):
    chain = ("kinetic", "evolve_feedback")


class EulerRecords(StandaloneArticle, unittest.TestCase):
    chain = ("euler", "kinetic", "evolve_feedback")


class ExchangeRecords(StandaloneArticle, unittest.TestCase):
    chain = ("exchange",)


class GraphArticle(AuditReceipt):
    """Check every edge of the local example graph and its topological replay order."""

    paper = None
    marker = "verified"

    @property
    def records(self):
        return HERE / "records" / self.entry

    def test_exact_coverage(self):
        owned = []
        for module in self.graph:
            src = HERE / "examples" / (module + ".lean")
            names = anchors(src)
            self.assertTrue(names)
            self.assertEqual(len(names), len(set(names)))
            declared = re.findall(r"^(?:theorem|lemma) (\S+)", src.read_text(), re.MULTILINE)
            self.assertCountEqual(declared, [n.rsplit(".", 1)[-1] for n in names])
            if module not in self.reused:
                owned.extend((module, name) for name in names)
        self.assertTrue(owned)
        self.assertLessEqual(self.reused, set(self.graph) - {self.entry})
        self.assertCountEqual(index(self.records / "claims.tsv"), owned)
        self.assertEqual(len(owned), self.new_count)
        src = (HERE / "papers" / ((self.paper or self.entry) + ".typ")).read_text()
        cites = re.findall(r"^#" + re.escape(self.marker) + r"\(([^)]*)\)", src, re.MULTILINE)
        self.assertTrue(cites)
        short = {name.rsplit(".", 1)[-1] for _, name in owned}
        for line in cites:
            names = re.findall(r'"([^"]+)"', line)
            self.assertTrue(names)
            self.assertLessEqual(set(names), short)

    def test_imported_examples(self):
        files = {p.stem: p for p in (HERE / "examples").glob("*.lean")}
        expected = {}
        imports = set()
        for name, dependencies in self.graph.items():
            data = files[name].read_bytes()
            deps = re.findall(r"^import (\S+)$", data.decode(), re.MULTILINE)
            self.assertEqual([d for d in deps if d in files], list(dependencies), name)
            self.assertLessEqual(set(dependencies), set(expected), name)
            imports.update(d for d in deps if d not in files)
            expected[name] = data
        formal, _ = closure(imports)
        found = sources(self.entry)
        self.assertEqual(found, (formal, digest(formal), expected))
        self.assertEqual(list(found[2]), list(expected))
        self.assertEqual(list(expected)[-1], self.entry)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "formal").mkdir()
            for path in paths(formal):
                copyfile(PROOFS / path, root / path)
            names = list(formal)
            for name, data in expected.items():
                module = "CheckedExample" if name == self.entry else name
                (root / "formal" / (module + ".lean")).write_bytes(data)
                names.append(module)
            self.check_audit(self.records / "audit.txt", sorted(names), root)


class ValidationRecords(GraphArticle, unittest.TestCase):
    entry = "validation"
    graph = {
        "balance_rows": (),
        "heat_rows": ("balance_rows",),
        "moving_error": (),
        "heat_error": (),
        "general_mask": (),
        entry: ("balance_rows", "heat_rows", "moving_error", "heat_error", "general_mask"),
    }
    reused = {"general_mask"}
    new_count = 254


class OnsetRecords(GraphArticle, unittest.TestCase):
    entry = "onset"
    graph = {
        "general_link": (),
        "carrier": (),
        "positive_slide": ("general_link", "carrier"),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "evolve_shear": (),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "onset_entropy": ("onset_base",),
        "onset_readout": ("onset_entropy",),
        "onset_noise": ("onset_readout",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        entry: ("onset_noise", "onset_slab"),
    }
    reused = {"general_link", "evolve_shear"}
    new_count = 529


class DriveReportRecords(GraphArticle, unittest.TestCase):
    entry = "drive_report"
    graph = {
        "general_link": (),
        "carrier": (),
        "positive_slide": ("general_link", "carrier"),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "evolve_shear": (),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "moving_error": (),
        "drive_regular": ("onset_base", "moving_error"),
        "drive_field": ("drive_regular",),
        "drive": (),
        "drive_pressure": ("drive_field", "drive"),
        "drive_pressure_fit": ("drive_pressure",),
        "drive_joint": ("drive",),
        "drive_cert": ("drive_joint",),
        "balance_rows": (),
        "heat_rows": ("balance_rows",),
        "heat_error": (),
        "general_mask": (),
        "validation": ("balance_rows", "heat_rows", "moving_error", "heat_error", "general_mask"),
        "onset_entropy": ("onset_base",),
        "onset_readout": ("onset_entropy",),
        "onset_noise": ("onset_readout",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        "onset": ("onset_noise", "onset_slab"),
        "drive_solution": ("drive_pressure", "drive_cert", "validation", "drive", "onset"),
        "drive_motion": ("drive_solution",),
        entry: ("drive_pressure_fit", "drive_motion"),
    }
    reused = {
        "general_link", "carrier", "positive_slide", "trigger", "ignition", "evolve_shear",
        "ignition_fit", "contact_values", "ignition_cells", "onset_base", "moving_error",
        "balance_rows", "heat_rows", "heat_error", "general_mask", "validation", "onset_entropy",
        "onset_readout", "onset_noise", "onset_bounds", "onset_slab", "onset",
    }
    new_count = 340


class TransportReportRecords(GraphArticle, unittest.TestCase):
    entry = "transport_report"
    graph = {
        "carrier": (),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "transport_bound": ("trigger", "carrier"),
        "transport_limit": ("transport_bound", "ignition"),
        "transport_scale": ("transport_limit",),
        "transport_transition": ("transport_scale",),
        "transport_plateau": ("transport_transition",),
        "transport_envelope": ("transport_plateau",),
        "transport_components": ("ignition_cells", "transport_envelope"),
        "transport_onset": ("transport_limit",),
        "smooth_wait": (),
        "transport_selector": ("smooth_wait", "transport_limit"),
        "transport_shadow": ("transport_components", "transport_onset", "transport_selector"),
        "general_link": (),
        "positive_slide": ("general_link", "carrier"),
        "evolve_shear": (),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "onset_entropy": ("onset_base",),
        "onset_readout": ("onset_entropy",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        "transport_grid": ("transport_envelope",),
        "transport_pair": ("transport_components", "onset_slab", "transport_grid"),
        "transport_signed": ("transport_shadow", "transport_pair"),
        "transport_crease": ("transport_components", "onset_bounds"),
        entry: ("transport_signed", "transport_crease"),
    }
    reused = {
        "carrier", "trigger", "ignition", "ignition_fit", "contact_values", "ignition_cells",
        "general_link", "positive_slide", "evolve_shear", "onset_base", "onset_entropy",
        "onset_readout", "onset_bounds", "onset_slab",
    }
    new_count = 865


class SelectionReportRecords(GraphArticle, unittest.TestCase):
    entry = "selection_report"
    graph = {
        "seed_curve": (),
        "carrier": (),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "selection_law": ("seed_curve", "ignition"),
        "selection_classify": ("selection_law",),
        "selection_curve": ("selection_law",),
        "smooth_wait": (),
        "transport_bound": ("trigger", "carrier"),
        "transport_limit": ("transport_bound", "ignition"),
        "transport_selector": ("smooth_wait", "transport_limit"),
        "selection_weak": ("ignition",),
        "selection_paste": ("selection_classify", "selection_curve", "transport_selector",
                               "selection_weak"),
        "selection_uniform": ("selection_paste",),
        "general_link": (),
        "positive_slide": ("general_link", "carrier"),
        "evolve_shear": (),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "onset_entropy": ("onset_base",),
        "selection_entropy": ("onset_entropy",),
        "selection_weak_entropy": ("selection_entropy", "selection_weak"),
        "selection_rows": ("selection_uniform", "selection_weak_entropy"),
        "selection_weak_sign": ("selection_weak_entropy",),
        "onset_readout": ("onset_entropy",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        "selection_mixed": ("selection_rows", "selection_weak_sign", "onset_slab"),
        "transport_scale": ("transport_limit",),
        "transport_transition": ("transport_scale",),
        "transport_plateau": ("transport_transition",),
        "transport_envelope": ("transport_plateau",),
        "transport_components": ("ignition_cells", "transport_envelope"),
        "transport_crease": ("transport_components", "onset_bounds"),
        entry: ("selection_mixed", "transport_crease"),
    }
    reused = {
        "carrier", "trigger", "ignition", "smooth_wait", "transport_bound", "transport_limit",
        "transport_selector", "general_link", "positive_slide", "evolve_shear", "ignition_fit",
        "contact_values", "ignition_cells", "onset_base", "onset_entropy", "onset_readout",
        "onset_bounds", "onset_slab", "transport_scale", "transport_transition",
        "transport_plateau", "transport_envelope", "transport_components", "transport_crease",
    }
    new_count = 412


class PowerReportRecords(GraphArticle, unittest.TestCase):
    entry = "power_report"
    graph = {
        "general_link": (),
        "carrier": (),
        "positive_slide": ("general_link", "carrier"),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "evolve_shear": (),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "onset_entropy": ("onset_base",),
        "onset_readout": ("onset_entropy",),
        "onset_noise": ("onset_readout",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        "onset": ("onset_noise", "onset_slab"),
        "power_gap": ("onset_noise",),
        "seed_curve": (),
        "selection_law": ("seed_curve", "ignition"),
        "selection_classify": ("selection_law",),
        "selection_curve": ("selection_law",),
        "smooth_wait": (),
        "transport_bound": ("trigger", "carrier"),
        "transport_limit": ("transport_bound", "ignition"),
        "transport_selector": ("smooth_wait", "transport_limit"),
        "selection_weak": ("ignition",),
        "selection_paste": ("selection_classify", "selection_curve", "transport_selector",
                               "selection_weak"),
        "selection_uniform": ("selection_paste",),
        "selection_entropy": ("onset_entropy",),
        "selection_weak_entropy": ("selection_entropy", "selection_weak"),
        "selection_rows": ("selection_uniform", "selection_weak_entropy"),
        "selection_weak_sign": ("selection_weak_entropy",),
        "selection_mixed": ("selection_rows", "selection_weak_sign", "onset_slab"),
        "transport_scale": ("transport_limit",),
        "transport_transition": ("transport_scale",),
        "transport_plateau": ("transport_transition",),
        "transport_envelope": ("transport_plateau",),
        "transport_components": ("ignition_cells", "transport_envelope"),
        "transport_crease": ("transport_components", "onset_bounds"),
        "selection_report": ("selection_mixed", "transport_crease"),
        "power_fields": ("onset", "power_gap", "selection_report"),
        "power_consistency": ("power_fields",),
        "power_late": ("power_gap",),
        "power_threshold": ("power_late",),
        "power_decide_index": (),
        "power_decide_arithmetic": ("power_decide_index",),
        "power_decide_sign": ("power_decide_arithmetic",),
        "power_decide": ("power_threshold", "power_decide_sign"),
        "power_decide_search": ("power_decide",),
        "power_decide_peak": ("power_decide_search",),
        "power_decide_solver": ("power_decide",),
        "power_threshold_long": ("power_threshold",),
        "power_threshold_constant": ("power_threshold_long",),
        entry: ("power_consistency", "power_decide_peak", "power_decide_solver",
                   "power_threshold_constant"),
    }
    reused = {
        "general_link", "carrier", "positive_slide", "trigger", "ignition", "evolve_shear",
        "ignition_fit", "contact_values", "ignition_cells", "onset_base", "onset_entropy",
        "onset_readout", "onset_noise", "onset_bounds", "onset_slab", "onset", "seed_curve",
        "selection_law", "selection_classify", "selection_curve", "smooth_wait",
        "transport_bound", "transport_limit", "transport_selector", "selection_weak",
        "selection_paste", "selection_uniform", "selection_entropy", "selection_weak_entropy",
        "selection_rows", "selection_weak_sign", "selection_mixed", "transport_scale",
        "transport_transition", "transport_plateau", "transport_envelope", "transport_components",
        "transport_crease", "selection_report",
    }
    new_count = 541


class WaveReportRecords(GraphArticle, unittest.TestCase):
    entry = "wave_report"
    graph = {
        "general_link": (),
        "carrier": (),
        "positive_slide": ("general_link", "carrier"),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "evolve_shear": (),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "moving_error": (),
        "drive_regular": ("onset_base", "moving_error"),
        "drive_field": ("drive_regular",),
        "drive": (),
        "drive_pressure": ("drive_field", "drive"),
        "drive_joint": ("drive",),
        "drive_cert": ("drive_joint",),
        "balance_rows": (),
        "heat_rows": ("balance_rows",),
        "heat_error": (),
        "general_mask": (),
        "validation": ("balance_rows", "heat_rows", "moving_error", "heat_error", "general_mask"),
        "onset_entropy": ("onset_base",),
        "onset_readout": ("onset_entropy",),
        "onset_noise": ("onset_readout",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        "onset": ("onset_noise", "onset_slab"),
        "drive_solution": ("drive_pressure", "drive_cert", "validation", "drive", "onset"),
        "drive_motion": ("drive_solution",),
        "wave_heat_window": ("drive_motion",),
        "wave_heat_profile": ("wave_heat_window",),
        "wave_heat_bulk": ("wave_heat_profile",),
        "wave_heat_closed": ("wave_heat_bulk",),
        "wave_heat": ("wave_heat_closed",),
        "wave_heat_rational": ("wave_heat",),
        "wave_volume": ("drive_pressure", "wave_heat_rational"),
        "wave_bound_algebra": ("drive_motion",),
        "wave_bound_gas": ("wave_bound_algebra",),
        "wave_bound_carriers": ("wave_bound_gas",),
        "wave_bound_network": ("wave_bound_carriers",),
        "wave_bound": ("wave_bound_network",),
        "wave_bound_delta": ("wave_bound",),
        "wave_bound_spread": ("wave_bound_delta",),
        "wave_fields": ("wave_heat_rational", "wave_bound_spread", "wave_volume"),
        "wave_align": ("wave_volume", "wave_fields"),
        entry: ("wave_align", "wave_fields"),
    }
    reused = {
        "general_link", "carrier", "positive_slide", "trigger", "ignition", "evolve_shear",
        "ignition_fit", "contact_values", "ignition_cells", "onset_base", "moving_error",
        "drive_regular", "drive_field", "drive", "drive_pressure", "drive_joint", "drive_cert",
        "balance_rows", "heat_rows", "heat_error", "general_mask", "validation", "onset_entropy",
        "onset_readout", "onset_noise", "onset_bounds", "onset_slab", "onset", "drive_solution",
        "drive_motion",
    }
    new_count = 481


class QuadReportRecords(GraphArticle, unittest.TestCase):
    entry = "quad_report"
    graph = {
        "general_link": (),
        "carrier": (),
        "positive_slide": ("general_link", "carrier"),
        "trigger": (),
        "ignition": ("carrier", "trigger"),
        "evolve_shear": (),
        "ignition_fit": ("ignition",),
        "contact_values": (),
        "ignition_cells": ("ignition_fit", "contact_values"),
        "onset_base": ("positive_slide", "ignition", "evolve_shear", "ignition_cells"),
        "moving_error": (),
        "drive_regular": ("onset_base", "moving_error"),
        "drive_field": ("drive_regular",),
        "drive": (),
        "drive_pressure": ("drive_field", "drive"),
        "drive_joint": ("drive",),
        "drive_cert": ("drive_joint",),
        "balance_rows": (),
        "heat_rows": ("balance_rows",),
        "heat_error": (),
        "general_mask": (),
        "validation": ("balance_rows", "heat_rows", "moving_error", "heat_error", "general_mask"),
        "onset_entropy": ("onset_base",),
        "onset_readout": ("onset_entropy",),
        "onset_noise": ("onset_readout",),
        "onset_bounds": ("onset_base",),
        "onset_slab": ("onset_readout", "onset_bounds", "onset_entropy"),
        "onset": ("onset_noise", "onset_slab"),
        "drive_solution": ("drive_pressure", "drive_cert", "validation", "drive", "onset"),
        "drive_motion": ("drive_solution",),
        "wave_heat_window": ("drive_motion",),
        "wave_heat_profile": ("wave_heat_window",),
        "wave_heat_bulk": ("wave_heat_profile",),
        "wave_heat_closed": ("wave_heat_bulk",),
        "wave_heat": ("wave_heat_closed",),
        "wave_heat_rational": ("wave_heat",),
        "quad_cube": (),
        "quad_window_factor": ("wave_heat_rational", "quad_cube"),
        "quad_window": ("quad_window_factor",),
        "quad_window_exact": ("quad_window",),
        "quad_window_moments": ("quad_window_exact",),
        "quad_window_sheet": ("quad_window_moments",),
        "quad_window_bulk": ("quad_window_sheet",),
        "quad_window_growth": ("quad_window_bulk",),
        "quad_window_drag": ("quad_window_growth",),
        "quad_window_ledger": ("quad_window_drag",),
        "quad_numeric_common": (),
        "quad_numeric_series": ("quad_numeric_common",),
        "quad_numeric_exp": ("quad_numeric_series",),
        "wave_volume": ("drive_pressure", "wave_heat_rational"),
        "wave_bound_algebra": ("drive_motion",),
        "wave_bound_gas": ("wave_bound_algebra",),
        "wave_bound_carriers": ("wave_bound_gas",),
        "wave_bound_network": ("wave_bound_carriers",),
        "wave_bound": ("wave_bound_network",),
        "wave_bound_delta": ("wave_bound",),
        "wave_bound_spread": ("wave_bound_delta",),
        "wave_fields": ("wave_heat_rational", "wave_bound_spread", "wave_volume"),
        "wave_align": ("wave_volume", "wave_fields"),
        "wave_report": ("wave_align", "wave_fields"),
        "quad_cube_optimal": ("quad_cube",),
        "quad_cube_graph": ("quad_cube", "quad_cube_optimal"),
        "quad_cube_bounded": ("quad_cube_optimal", "quad_cube_graph"),
        "quad_identity": ("wave_report", "quad_cube_bounded"),
        "quad_sensitivity": ("quad_identity",),
        "quad_account": ("quad_sensitivity",),
        "quad_moment": ("quad_window_moments", "quad_numeric_exp", "quad_account"),
        "quad_numeric_odd": ("quad_numeric_common",),
        "quad_numeric_angle": ("quad_numeric_odd",),
        "quad_samples": ("quad_moment", "quad_numeric_angle", "quad_window"),
        "quad_plan": ("quad_samples",),
        "quad_dual": ("quad_window_ledger", "quad_plan"),
        "quad_numeric_plan": ("quad_numeric_exp",),
        "quad_numeric": ("quad_numeric_plan", "quad_numeric_angle"),
        "quad_gram": ("quad_dual", "quad_numeric"),
        "quad_fast": ("quad_gram",),
        "quad_allocate_greedy": ("quad_numeric",),
        "quad_allocate_price": ("quad_allocate_greedy",),
        "quad_allocate_threshold": ("quad_allocate_price",),
        "quad_allocate": ("quad_allocate_threshold",),
        "quad_solve": ("quad_fast", "quad_allocate"),
        "quad_start": ("drive",),
        "quad_newton": ("drive",),
        "quad_refine": ("quad_start", "quad_newton", "quad_numeric"),
        "quad_packet": ("quad_solve", "quad_refine"),
        entry: ("quad_packet",),
    }
    reused = {
        "general_link", "carrier", "positive_slide", "trigger", "ignition", "evolve_shear",
        "ignition_fit", "contact_values", "ignition_cells", "onset_base", "moving_error",
        "drive_regular", "drive_field", "drive", "drive_pressure", "drive_joint", "drive_cert",
        "balance_rows", "heat_rows", "heat_error", "general_mask", "validation", "onset_entropy",
        "onset_readout", "onset_noise", "onset_bounds", "onset_slab", "onset", "drive_solution",
        "drive_motion", "wave_heat_window", "wave_heat_profile", "wave_heat_bulk",
        "wave_heat_closed", "wave_heat", "wave_heat_rational", "wave_volume",
        "wave_bound_algebra", "wave_bound_gas", "wave_bound_carriers", "wave_bound_network",
        "wave_bound", "wave_bound_delta", "wave_bound_spread", "wave_fields", "wave_align",
        "wave_report",
    }
    new_count = 755


class ExampleImports(unittest.TestCase):
    def test_reject_changed_dependency_and_stale_result(self):
        with TemporaryDirectory() as tmp, patch("verify_example.HERE", Path(tmp)):
            files = Path(tmp) / "examples"
            files.mkdir()
            copyfile(HERE / "verify.py", Path(tmp) / "verify.py")
            (files / "entry.lean").write_text("import helper\n")
            helper = files / "helper.lean"
            helper.write_text("import EvolveMotion3D\n")

            def replay(*args, cwd, **kwargs):
                # Simulate the interval between the snapshot and the receipt check.
                result = cwd / "records" / "example" / "audit.txt"
                result.write_text("source-sha256 stale\n")
                if change:
                    helper.write_text("-- changed during replay\n")

            for change, message in [(False, "replayed sources differ"), (True, "source changed")]:
                with patch("sys.argv", ["verify_example.py", "entry"]), \
                        patch("verify_example.subprocess.run", replay), \
                        self.assertRaisesRegex(RuntimeError, message):
                    verify_example()

    def test_transitive_changes_and_collisions(self):
        with TemporaryDirectory() as tmp, patch("verify_example.HERE", Path(tmp)):
            files = Path(tmp) / "examples"
            files.mkdir()
            (files / "entry.lean").write_text("import first\nimport shared\n")
            (files / "first.lean").write_text("import shared\n")
            shared = files / "shared.lean"
            shared.write_text("import EvolveMotion3D\n")
            before = sources("entry")
            self.assertEqual(set(before[2]), {"entry", "first", "shared"})
            self.assertEqual(before[0], closure(["EvolveMotion3D"])[0])
            shared.write_text("import EvolveMotion3D\n-- changed\n")
            self.assertNotEqual(sources("entry"), before)
            shared.write_text("import entry\n")
            with self.assertRaisesRegex(ValueError, "cyclic example import"):
                sources("entry")
            for module in ("CheckedExample", "EvolveMotion3D"):
                shared.write_text(f"import {module}\n")
                (files / (module + ".lean")).write_text("")
                with self.assertRaisesRegex(ValueError, "module name collision"):
                    sources("entry")


if __name__ == "__main__":
    unittest.main()

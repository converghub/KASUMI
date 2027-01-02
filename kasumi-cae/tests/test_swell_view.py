"""Show the formal endpoint comparison only for the verified tuple."""

import copy
import json
import unittest

from solvers import swell, swell_view


def presentation(data):
    source = swell_view.page(data)
    return json.JSONDecoder().raw_decode(source.split("const run=", 1)[1])[0]


class View(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = swell.run()

    def test_fixed_snapshot(self):
        plot = presentation(self.data)
        self.assertTrue(plot["checked"])
        self.assertEqual(len(plot["frames"]), 65)
        self.assertEqual(plot["sample"]["shock"], ["0.4791", "0.5217"])

    def test_unverified_snapshots(self):
        for key in swell.KEYS[:11]:
            changed = copy.deepcopy(self.data)
            changed["frames"][-1][key] += 0.000001
            self.assertFalse(presentation(changed)["checked"])
        self.assertFalse(presentation(swell.run(mach=1.5))["checked"])

    def test_unknown_source(self):
        for invalid in ("</script>", False, float("inf")):
            changed = copy.deepcopy(self.data)
            changed["frames"][3]["b"] = invalid
            with self.assertRaises(ValueError):
                presentation(changed)
        changed = copy.deepcopy(self.data)
        changed["frames"][1]["time"] = 0
        with self.assertRaises(ValueError):
            presentation(changed)

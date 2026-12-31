"""Exercise audit failures in a small, isolated copy of the research tree."""
import re
import subprocess
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
from unittest.mock import patch

from verify import AUDIT, HERE, replay_stack


@unittest.skipUnless(sys.platform in ('darwin', 'linux'), 'POSIX stack limits')
class ReplayStackTests(unittest.TestCase):
    def test_main_thread_limit(self):
        import resource

        mib = 1024 * 1024
        unlimited = resource.RLIM_INFINITY
        for soft, hard, expected in [
            (8 * mib, 64 * mib, 'ulimit -Ss 49152\n'),
            (8 * mib, unlimited, 'ulimit -Ss 49152\n'),
            (8 * mib, 16 * mib, 'ulimit -Ss 16384\n'),
            (8 * mib, 8 * mib, ''),
            (64 * mib, unlimited, ''),
            (unlimited, unlimited, ''),
        ]:
            mock_limit = patch('resource.getrlimit', return_value=(soft, hard))
            with self.subTest(soft=soft, hard=hard), mock_limit as limits:
                self.assertEqual(replay_stack(), expected)
                limits.assert_called_once_with(resource.RLIMIT_STACK)


class AggregateAuditTests(unittest.TestCase):
    def setUp(self):
        # Use a real one-module audit as both an article and the entire corpus.
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.here = Path(tmp.name)
        self.article = self.here/'records'/'folded-wall'
        self.aggregate = self.here/'records'/'all'/'audit.txt'
        self.source = self.here/'proofs'/'formal'/'FoldedWall.lean'
        self.article.mkdir(parents=True)
        self.aggregate.parent.mkdir()
        self.source.parent.mkdir(parents=True)
        for name in ('check_records.py', 'verify.py', 'recheck.py'):
            copyfile(HERE/name, self.here/name)
        for name in AUDIT:
            copyfile(HERE/'proofs'/name, self.here/'proofs'/name)
        copyfile(HERE/'proofs'/'formal'/self.source.name, self.source)
        for name in ('audit.txt', 'roots.txt'):
            copyfile(HERE/'records'/self.article.name/name, self.article/name)
        copyfile(self.article/'audit.txt', self.aggregate)

    def check(self, error=None):
        result = subprocess.run([sys.executable, '-B', '-W', 'error', 'check_records.py'],
                                check=False, cwd=self.here, capture_output=True, text=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('ValueError: '+error, result.stderr)

    def test_aggregate_without_roots(self):
        self.check()
        self.aggregate.unlink()
        self.check('Missing aggregate audit')

    def test_coverage_requires_an_article_receipt(self):
        (self.article/'audit.txt').unlink()
        self.check('Audit coverage mismatch: FoldedWall')
        copyfile(self.article/'roots.txt', self.aggregate.parent/'roots.txt')
        self.check('Audit coverage mismatch: FoldedWall')

    def test_inconsistent_totals(self):
        original = self.aggregate.read_text()
        self.aggregate.write_text(original.replace('KERNEL modules=', 'KERNEL modules=0'))
        self.check('all kernel')
        self.aggregate.write_text(re.sub(r'theorems=\d+', 'theorems=0', original))
        self.check('all theorem counts')

    def test_stale_sources(self):
        self.source.write_text(self.source.read_text()+'\n-- changed after replay\n')
        self.check('folded-wall source fingerprint')
        (self.article/'audit.txt').unlink()
        self.check('all source fingerprint')

    def test_reuse_driver(self):
        driver = self.here/'recheck.py'
        base = '\n'.join(self.aggregate.read_text().splitlines()[:7])+'\n'
        self.aggregate.write_text(base+'Reused 1 local modules before full replay\n'
                                  +'recheck-sha256 '+sha256(driver.read_bytes()).hexdigest()+'\n')
        self.check()
        driver.write_text(driver.read_text()+'\n# changed after replay\n')
        self.check('all recheck driver')


if __name__ == '__main__':
    unittest.main()

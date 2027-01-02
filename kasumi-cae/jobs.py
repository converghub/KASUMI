"""FIFO of local computations. One worker process group per calculation."""

import fcntl
import os
import secrets
import signal
import subprocess
import sys
import threading
from collections import deque
from datetime import datetime
from pathlib import Path

import project as pr


def change(folder, state, message):
    pr.store(
        folder / "progress.json",
        {"state": state, "message": message, "fraction": 0, "at": pr.now()},
    )


def fresh_id():
    return datetime.now().strftime("%Y%m%d-%H%M%S-") + secrets.token_hex(6)


def row(folder):
    cfg = pr.load(folder / "case.json")
    if "parameters" in cfg:
        cfg["parameters"] = pr.saved_parameters(cfg["model"], cfg["parameters"])
    progress = pr.load(folder / "progress.json")
    item = dict(id=folder.name, case=cfg, **progress)
    if item["state"] == "done":
        report = pr.load(folder / "report.json")
        item.update({k: report[k] for k in ("elapsed", "quality", "primary")})
        item["cells"] = next((m[3] for m in report["metrics"] if m[0] == "cells"), None)
        item["preview"] = (folder / ".preview.jpg").is_file()
    return item


class Jobs:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.root.mkdir(parents=True, mode=0o700, exist_ok=True)
        self.lockfile = (self.root / ".kasumi.lock").open("a")
        try:
            fcntl.flock(self.lockfile, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            self.lockfile.close()
            raise RuntimeError(
                "同じ保存先を使用している画面があります。先に閉じてください。"
            ) from exc
        self.queue = deque()
        self.running = None
        self.history = {}
        self.lock = threading.RLock()
        self.stopped = threading.Event()
        for folder in self.root.iterdir():
            if (
                not pr.ID.fullmatch(folder.name)
                or folder.is_symlink()
                or not folder.is_dir()
            ):
                continue
            try:
                status = row(folder)
                if status["state"] in ("running", "queued"):
                    change(folder, "cancelled", "前回の終了で中断")
                    status = row(folder)
                self.history[folder.name] = status
            except (KeyError, OSError, ValueError, TypeError):
                print("読み込めない記録", folder.name, file=sys.stderr)
        self.thread = threading.Thread(target=self._loop, name="scheduler", daemon=True)
        self.thread.start()

    def path(self, name, done=False):
        with self.lock:
            if (
                not isinstance(name, str)
                or name not in self.history
                or not pr.ID.fullmatch(name)
            ):
                raise ValueError("解析が見つかりません。")
            folder = self.root / name
            if folder.is_symlink() or (done and self.history[name]["state"] != "done"):
                raise ValueError("完了した解析を選択してください。")
            return folder

    def rows(self):
        with self.lock:
            records = self.history.copy()
            if self.running:
                folder, _ = self.running
                # Only _finish() publishes a final state after the process exits.
                p = pr.load(folder / "progress.json")
                records[folder.name] = dict(records[folder.name], **p)
                records[folder.name]["state"] = "running"
            return sorted(
                records.values(),
                key=lambda r: (r["case"]["created"], r["id"]),
                reverse=True,
            )

    def add(self, req, blob):
        if not isinstance(req, dict):
            raise TypeError("解析設定を確認してください。")
        model, label = req.get("model"), req.get("label", "")
        params = pr.checked(model, req.get("parameters"))
        suffix = req.get("suffix", "")
        if req.get("reuse"):
            if blob:
                raise ValueError("使用する形状は一つだけ選択できます。")
            previous = self.path(req["reuse"])
            suffix, blob = pr.read_geometry(previous, pr.load(previous / "case.json"))
        pr.geometry(params, suffix, blob)
        steps = req.get("series")
        batch = None
        all_cases = [params]
        if steps is not None:
            if (
                not isinstance(steps, list)
                or len(steps) != 3
                or any(type(v) != int for v in steps)
                or not steps[0] < steps[1] < steps[2]
            ):
                raise ValueError("分割数は小さい順に3段階の整数で指定してください。")
            key = pr.SPECS[model]["refine"]
            all_cases = [pr.checked(model, params | {key: v}) for v in steps]
            batch = fresh_id()
        result = []
        with self.lock:
            if self.stopped.is_set() or len(self.queue) + len(all_cases) > 12:
                raise ValueError("計算待ちがあります。終了後にもう一度お試しください。")
            for i, p in enumerate(all_cases):
                folder = self.root / fresh_id()
                study = {"id": batch, "index": i, "steps": steps} if batch else None
                pr.create(folder, model, p, label, suffix, blob, study)
                change(folder, "queued", "計算待ち")
                self.history[folder.name] = row(folder)
                self.queue.append(folder)
                result.append(folder.name)
        return result

    def cancel(self, name):
        with self.lock:
            folder = self.path(name)
            if folder in self.queue:
                self.queue.remove(folder)
                change(folder, "cancelled", "待機を解除しました")
                self.history[name] = row(folder)
            elif self.running and self.running[0] == folder:
                child = self.running[1]
                if child.poll() is None:
                    self._terminate(child)
                    self._finish(True)
                else:
                    self._finish(False)

    def remove(self, name):
        """Set a finished record aside. The folder stays intact on disk."""
        with self.lock:
            folder = self.path(name)
            if folder in self.queue or (self.running and self.running[0] == folder):
                raise ValueError("計算中の記録です。先に中止してください。")
            aside = self.root / "Removed"
            aside.mkdir(mode=0o700, exist_ok=True)
            folder.rename(aside / name)
            del self.history[name]

    def restore(self, name):
        with self.lock:
            if not isinstance(name, str) or not pr.ID.fullmatch(name):
                raise ValueError("解析が見つかりません。")
            source = self.root / "Removed" / name
            if source.is_symlink() or not source.is_dir() or name in self.history:
                raise ValueError("元に戻せる記録がありません。")
            source.rename(self.root / name)
            self.history[name] = row(self.root / name)

    @staticmethod
    def _terminate(child):
        for sig in (signal.SIGTERM, signal.SIGKILL):
            try:
                os.killpg(child.pid, sig)
                child.wait(timeout=1.5)
            except ProcessLookupError:
                child.wait()
            except subprocess.TimeoutExpired:
                continue
            break

    def _finish(self, cancelled):
        folder, child = self.running
        progress = pr.load(folder / "progress.json")
        if cancelled:
            change(folder, "cancelled", "計算を中止しました")
        elif progress["state"] != "error" and (
            child.returncode not in (0, 1)
            or progress["state"] != "done"
            or not (folder / "receipt.json").is_file()
        ):
            change(
                folder,
                "error",
                f"計算を完了できませんでした（終了コード {child.returncode}）。形状と格子を確認してください。",
            )
        self.running = None
        self.history[folder.name] = row(folder)

    def _loop(self):
        while not self.stopped.wait(0.12):
            with self.lock:
                if self.running and self.running[1].poll() is not None:
                    self._finish(False)
                if not self.running and self.queue and not self.stopped.is_set():
                    folder = self.queue.popleft()
                    change(folder, "running", "ソルバーを準備")
                    self.history[folder.name] = row(folder)
                    try:
                        with (folder / "solver.log").open("wb") as log:
                            child = subprocess.Popen(
                                [
                                    sys.executable,
                                    str(pr.ROOT / "cae.py"),
                                    "worker",
                                    str(folder),
                                ],
                                start_new_session=True,
                                cwd=pr.ROOT,
                                stdout=log,
                                stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL,
                            )
                        self.running = folder, child
                    except OSError as exc:
                        change(folder, "error", f"起動できませんでした（{exc.errno}）")
                        self.history[folder.name] = row(folder)

    def close(self):
        self.stopped.set()
        self.thread.join()
        with self.lock:
            for folder in list(self.queue):
                self.cancel(folder.name)
            if self.running:
                self.cancel(self.running[0].name)
        self.lockfile.close()

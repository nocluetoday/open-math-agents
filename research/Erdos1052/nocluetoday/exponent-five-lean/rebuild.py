"""Rebuild the multi-module formal proof for the exponent-five case."""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


ROOT = Path(__file__).resolve().parent
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, help="prepared formal-conjectures checkout")
    parser.add_argument("--project", type=Path, help="open-math-agents checkout containing .oma/formal-conjectures")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--build-dir", type=Path, default=Path("lean-build"))
    parser.add_argument("--target", default="ExponentFive")
    parser.add_argument("--check-inputs", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    spec = json.loads((ROOT / "sources.json").read_text())
    sources: dict[str, Path] = {}
    for name, entry in spec.items():
        path = ROOT / entry["file"]
        if not path.is_file() or digest(path) != entry["sha256"]:
            raise SystemExit(f"Source missing or different: {path}")
        sources[name] = path
    if args.target not in sources:
        parser.error(f"unknown target {args.target}")
    if args.check_inputs:
        print(f"Verified source hashes for {len(sources)} modules")
        return

    project = args.project.resolve() if args.project else None
    fc = args.fc.resolve() if args.fc else (project / ".oma/formal-conjectures" if project else None)
    if fc is None:
        parser.error("provide --fc or --project")
    revision = subprocess.check_output(["git", "-C", str(fc), "rev-parse", "HEAD"], text=True).strip()
    if revision != FC_COMMIT or (fc / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit("Use the pinned formal-conjectures commit and Lean toolchain in the README.")

    fingerprint = digest(ROOT / "sources.json")[:16]
    build = args.build_dir.resolve() / fingerprint
    staged = build / "src"
    objects = build / "objects"
    logs = build / "logs"
    logs.mkdir(parents=True, exist_ok=True)

    dependencies: dict[str, set[str]] = {}
    staged_files: dict[str, Path] = {}
    requested: set[str] = set()

    def collect(name: str) -> None:
        if name in requested:
            return
        requested.add(name)
        path = sources[name]
        imports = re.findall(r"^import\s+(\S+)", path.read_text(), re.MULTILINE)
        dependencies[name] = {item for item in imports if item in sources}
        destination = staged / (name.replace(".", "/") + ".lean")
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
        staged_files[name] = destination
        for dependency in dependencies[name]:
            collect(dependency)

    collect(args.target)
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_PATH=str(objects))
    elan_home = (project / ".oma/elan") if project else (fc.parent / "elan")
    if elan_home.is_dir():
        env["ELAN_HOME"] = str(elan_home)
    subprocess.run(["lake", "-d", str(fc), "build", "FormalConjectures.ErdosProblems.«1052»"], env=env, check=True)

    def compile_module(name: str) -> None:
        obj = objects / (name.replace(".", "/") + ".olean")
        stamp = obj.with_suffix(".sha256")
        if obj.is_file() and stamp.is_file() and stamp.read_text().strip() == digest(obj):
            return
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (name.replace("/", ".") + ".log")
        with log.open("w") as stream:
            process = subprocess.run(
                ["lake", "-d", str(fc), "env", "lean", "-R", str(staged), "-j", "1", "-o", str(obj), str(staged_files[name])],
                stdout=stream,
                stderr=subprocess.STDOUT,
                env=env,
            )
        if process.returncode or not obj.is_file():
            raise RuntimeError(f"{name} failed. See {log}")
        stamp.write_text(digest(obj) + "\n")

    pending = set(requested)
    done: set[str] = set()
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            ready = sorted(name for name in pending if dependencies[name] <= done)
            for name in ready[: args.jobs - len(running)]:
                pending.remove(name)
                running[pool.submit(compile_module, name)] = name
            if not running:
                raise RuntimeError("cyclic or missing local import")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                future.result()
                done.add(name)
                print(f"{len(done)}/{len(requested)} {name}", flush=True)

    audit = logs / (args.target.replace("/", ".") + ".log")
    if args.target == "ExponentFive":
        text = audit.read_text()
        match = re.search(r"'FiveClosure\.exponent_five_excluded' depends on axioms: \[([^\]]*)\]", text)
        if not match:
            raise SystemExit(f"Missing final axiom audit in {audit}")
        actual = {item.strip() for item in match.group(1).split(",") if item.strip()}
        if not actual <= ALLOWED_AXIOMS:
            raise SystemExit(f"Unexpected final axioms: {sorted(actual)}")
        print("FiveClosure.exponent_five_excluded accepted with axioms", sorted(actual))


if __name__ == "__main__":
    main()

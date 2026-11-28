"""Build the pinned upstream modules and local Lean proof, reusing dependencies."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
DEPS = ROOT / ".es7-lean-deps"
UPSTREAM = DEPS / "es7_es8_bounds_81_319_v1" / "formal" / "sources"
MATHLIB = DEPS / "mathlib"
OUTPUT = DEPS / "olean"
LOCAL = ROOT / "lean79"
WINDOWS_TOOLCHAIN = DEPS / "lean-4.32.0-rc1-windows" / "bin" / "lean.exe"
PINNED_MATHLIB = "360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56"
PINNED_LEAN = "b4812ae53eea93439ad5dce5a5c26591c31cb697"


def source(module):
    path = Path(*module.split(".")).with_suffix(".lean")
    if (LOCAL / path).is_file():
        return LOCAL, path
    if (UPSTREAM / path).is_file():
        return UPSTREAM, path
    return None


def imports(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            match = re.match(r"^(?:(?:public|meta) )*import +([\w.]+)", line)
            if match:
                yield match[1]
            elif line.strip() and not line.startswith(("--", "module")):
                break


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=WINDOWS_TOOLCHAIN)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--lean-threads", type=int, help="limit threads in each Lean process")
    parser.add_argument("--memory-mib", type=int, help="limit Lean allocations per process in MiB")
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    for name in ("jobs", "lean_threads", "memory_mib"):
        value = getattr(args, name)
        if value is not None and value < 1:
            parser.error(f"--{name.replace('_', '-')} must be positive")
    lean = args.lean.resolve(strict=True)
    lean_options = []
    if args.lean_threads is not None:
        lean_options.append(f"--threads={args.lean_threads}")
    if args.memory_mib is not None:
        lean_options.append(f"--memory={args.memory_mib}")
    version = subprocess.check_output([str(lean), "--version"], text=True)
    if PINNED_LEAN not in version:
        raise SystemExit(f"Expected Lean commit {PINNED_LEAN}, found {version.strip()}")
    mathlib_revision = subprocess.check_output(
        ["git", "-C", str(MATHLIB), "rev-parse", "HEAD"], text=True
    ).strip()
    if mathlib_revision != PINNED_MATHLIB:
        raise SystemExit(f"Expected mathlib {PINNED_MATHLIB}, found {mathlib_revision}")
    dependency_paths = [MATHLIB / ".lake" / "build" / "lib" / "lean"]
    dependency_paths.extend(sorted((MATHLIB / ".lake" / "packages").glob("*/.lake/build/lib/lean")))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(path) for path in [OUTPUT, *dependency_paths])
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    modules = {}
    graph = TopologicalSorter()

    def register(module):
        if module in modules:
            return
        location = source(module)
        if location is None:
            raise SystemExit(f"Unknown project module {module}")
        modules[module] = location
        root, relative = location
        dependencies = [dep for dep in imports(root / relative) if source(dep) is not None]
        for dep in dependencies:
            register(dep)
        graph.add(module, *dependencies)

    def build(module):
        root, relative = modules[module]
        src = root / relative
        deps = [
            (OUTPUT / modules[dep][1].with_suffix(".olean")).stat().st_mtime_ns
            for dep in imports(src) if dep in modules
        ]
        if root == LOCAL:
            inputs = re.findall(r'\binclude_str\s+"([^"\r\n]+)"', src.read_text(encoding="utf-8"))
            deps.extend((src.parent / name).stat().st_mtime_ns for name in inputs)
        out = OUTPUT / relative.with_suffix(".olean")
        newest_input = max(src.stat().st_mtime_ns, *deps) if deps else src.stat().st_mtime_ns
        if not out.exists() or out.stat().st_mtime_ns < newest_input:
            out.parent.mkdir(parents=True, exist_ok=True)
            print(f"Checking {module}", flush=True)
            result = subprocess.run(
                [str(lean), *lean_options, f"--root={root}", "-o", str(out), str(src)],
                cwd=root, env=env,
            )
            if result.returncode:
                raise SystemExit(result.returncode)
    for target in args.modules:
        register(target)
    graph.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        active = {}
        while graph.is_active():
            for module in graph.get_ready():
                active[workers.submit(build, module)] = module
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for result in finished:
                result.result()
                graph.done(active.pop(result))


if __name__ == "__main__":
    main()

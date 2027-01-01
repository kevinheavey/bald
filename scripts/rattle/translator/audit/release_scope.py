"""Measure one library and its exact Cargo closure inside a complete release capture."""
from collections import Counter, deque
import json
from pathlib import Path
import sys

from release_delta import BINDINGS, BLOCKED, FAIL, PASS, capture


def paths(graph, root):
    """One reproducible shortest path per package, even for a diamond."""
    if root not in graph:
        raise ValueError(f"no such package in this release graph: {root}")
    routes = {root: [root]}
    pending = deque([root])
    while pending:
        name = pending.popleft()
        for dep in sorted(graph[name]):
            if dep not in routes:
                routes[dep] = [*routes[name], dep]
                pending.append(dep)
    return routes


def closure(run, root):
    """Use the same validated graph, probes and source records as the release comparison."""
    graph, stages = run["graph"], run["stages"]
    routes = paths(graph, root)
    selected = set(routes)
    libraries = selected & run["passed"]
    bindings = {k: stages[k]["stage"] for k in selected if stages[k]["stage"] in BINDINGS}
    failed = {k for k in selected if stages[k]["stage"] in FAIL}
    blocked = {k: stages[k]["known_blockers"] for k in selected if stages[k]["stage"] in BLOCKED}
    if (sum(map(len, (libraries, bindings, failed, blocked))) != len(selected)
            or set(stages[root]["known_blockers"]) != failed):
        raise ValueError("inconsistent dependency closure")
    if root in bindings:
        raise ValueError("a declaration provider cannot be a translated root")
    counts = Counter(n for deps in blocked.values() for n in deps)
    sole = Counter(deps[0] for deps in blocked.values() if len(deps) == 1)
    failures = {
        k: dict(stage=stages[k]["stage"], path=routes[k], blocked_dependents=counts[k],
                sole_known_blocker_for=sole[k])
        for k in failed
    }
    own = run["identity"]["sources"]
    workspace = {k for k in selected if not own[k][0]}
    ready = root in libraries and libraries | set(bindings) == selected
    return dict(
        scope="Selected release graph. MIR for a declaration provider covers only its generated interface.",
        run=run["summary"]["run"], bald_revision=run["summary"]["bald_revision"],
        translator=run["summary"]["translator"], root=root, status=stages[root]["stage"],
        all_libraries_passed_mir=ready, all_packages_passed_mir=libraries == selected,
        selected=len(selected), passed_mir=len(libraries), workspace_passed=len(workspace & libraries),
        external_passed=len(libraries - workspace), direct_failures=len(failed), dependency_blocked=len(blocked),
        bindings=bindings, manual=sorted(libraries & run["manual"]), foreign_edits=sorted(libraries & run["foreign"]),
        direct_dependencies={k: stages[k] for k in graph[root]},
        failures=failures, blocked=blocked, passed=sorted(libraries),
    )


def main(path, root):
    report = closure(capture(Path(path).resolve(strict=True)), root)
    print(json.dumps(report, indent=2, sort_keys=True))
    if not report["all_libraries_passed_mir"] or report["manual"]:
        raise SystemExit("the requested library closure has failures, blocked libraries or manual translations")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: release_scope.py RELEASE_DIRECTORY PACKAGE")
    main(*sys.argv[1:])

#!/usr/bin/env python3
"""Build the interactive proof graph for the published IMO 2025 P1 Sunny Lines proof.

The graph is built from the assembled Lean proof in `lean/main.lean`:

- one node per top-level theorem/lemma/definition in `lean/main.lean`
- `sunny_classification` is marked as the verified target
- with `--extract-lean-uses`, exact `uses` edges extracted by Lean from
  elaborated declaration types and proof terms (dashboard-style Lean uses)
- with `--extract-lean-uses`, Lean-checked `requires-all` certified relations
  from `scripts/lean_relations.json` and `scripts/lean_relation_certificates.lean`
- without Lean extraction, approximate `reference` edges from source identifier
  scanning remain available as a local fallback
- source file and line metadata for direct GitHub links
- route notes transcribed from the README proof route

The development snapshot files in `lean/*.lean` are not imported by
`lean/main.lean`, so they are not duplicated as separate graph nodes. They are
the source snapshots from which `main.lean` was assembled and are still
available in the repository.

Usage:
  python3 scripts/build_proof_graph.py --output-dir graph --extract-lean-uses --lean-project lean
  python3 scripts/build_proof_graph.py --output-dir graph
"""
from __future__ import annotations

import argparse
import collections
import datetime
import hashlib
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
REPOSITORY = "test1-deepthought/simp.AI-IMO-2025-p1"
TARGET_NAME = "sunny_classification"

DECLARATION_RE = re.compile(
    r"(?m)^[ \t]*(?:private[ \t]+)?(theorem|lemma|def)[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
IDENTIFIER_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
STRING_RE = re.compile(r'"(?:\\.|[^"\\\n])*"')

ROUTE_NOTES = {
    "hvd_card": "Line bookkeeping: sunny and non-sunny line count decomposition h+v+d = n-k.",
    "two_sunny_obstruction": "Obstruction helper for the k = 2 case.",
    "two_sunny_general": "Shows k = 2 is impossible for every n >= 3 via the three staircase points.",
    "sunny_cell_bound": "A sunny line carries at most (k+1)/2 cells of the residual triangle.",
    "cell_level_obstruction": "The extreme cell (k-2,1) is impossible by level monotonicity along its line.",
    "forward_small": "Shows k <= 3 using the residual triangle and sunny-line cell bounds.",
    "zero_sunny_cover": "Explicit cover with k = 0 sunny lines.",
    "saturated_axis_cover": "Explicit cover with k = 1 sunny line.",
    "three_sunny_cover": "Explicit cover with k = 3 sunny lines.",
    "sunny_sufficient": "Assembles the explicit 0-, 1- and 3-sunny-line covers.",
    TARGET_NAME: "Final classification: the admissible numbers of sunny lines are exactly k in {0,1,3}.",
}


def mask_lean(text: str) -> str:
    """Remove Lean comments and string literals before extracting identifier references."""
    out: list[str] = []
    i = 0
    depth = 0
    line_comment = False
    length = len(text)
    while i < length:
        if line_comment:
            if text[i] == "\n":
                line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
                out.append("  ")
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
                out.append("  ")
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            out.append("  ")
        elif text.startswith("--", i):
            line_comment = True
            i += 2
            out.append("  ")
        elif text[i] == '"':
            match = STRING_RE.match(text, i)
            if match:
                out.append(" " * len(match.group(0)))
                i = match.end()
            else:
                out.append(" ")
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")


def declaration_names(repo_root: Path) -> list[str]:
    main_path = repo_root / "lean/main.lean"
    if not main_path.is_file():
        raise SystemExit(f"Missing assembled Lean proof: {main_path}")
    return [match.group(2) for match in DECLARATION_RE.finditer(main_path.read_text(encoding="utf-8"))]


def load_lean_relations() -> list[dict[str, Any]]:
    path = Path(__file__).resolve().parent / "lean_relations.json"
    if not path.is_file():
        return []
    data = json.loads(path.read_text(encoding="utf-8"))
    relations = data.get("relations", []) if isinstance(data, dict) else []
    if not isinstance(relations, list):
        raise SystemExit(f"Invalid relation specification: {path}")
    return [relation for relation in relations if isinstance(relation, dict)]


def extract_lean_uses(repo_root: Path, lean_project: Path, names: list[str]) -> dict[str, dict[str, Any]]:
    """Run Lean on main.lean with a small metaprogram to extract exact direct uses."""
    if not lean_project.is_dir():
        raise SystemExit(f"Lean project directory not found: {lean_project}")
    script_dir = Path(__file__).resolve().parent
    template_path = script_dir / "lean_uses_extractor.lean"
    if not template_path.is_file():
        raise SystemExit(f"Missing Lean extractor template: {template_path}")
    main_path = repo_root / "lean/main.lean"
    main_text = main_path.read_text(encoding="utf-8")
    body = "\n".join(
        line for line in main_text.splitlines()
        if not re.match(r"^\s*import\s+", line)
    )
    targets = ", ".join(f"`{name}" for name in names)
    extractor = template_path.read_text(encoding="utf-8").replace("__TARGET_NAMES__", targets)
    certificate_path = script_dir / "lean_relation_certificates.lean"
    certificates = certificate_path.read_text(encoding="utf-8") if certificate_path.is_file() else ""
    source = f"import Mathlib\nimport Lean\n\n{body}\n\n{certificates}\n\n{extractor}\n"
    temporary: Path | None = None
    try:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as handle:
            handle.write(source)
            temporary = Path(handle.name)
        completed = subprocess.run(
            ["lake", "env", "lean", str(temporary)],
            cwd=str(lean_project),
            text=True,
            capture_output=True,
            timeout=600,
        )
    except subprocess.TimeoutExpired as error:
        raise SystemExit(f"Lean use extraction timed out after {error.timeout}s") from error
    except OSError as error:
        raise SystemExit(f"Could not run Lean use extraction: {error}") from error
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    if completed.returncode != 0:
        detail = (completed.stderr or completed.stdout or "Lean use extraction failed").strip()
        raise SystemExit(f"Lean use extraction failed (exit {completed.returncode}):\n{detail[-4000:]}")
    marker = re.search(r"SIMP_LEAN_USES:(\{.*\})", completed.stdout)
    if not marker:
        detail = (completed.stdout or completed.stderr or "").strip()
        raise SystemExit(f"Lean use extraction produced no SIMP_LEAN_USES payload:\n{detail[-4000:]}")
    payload = json.loads(marker.group(1))
    rows: dict[str, dict[str, Any]] = {}
    for row in payload.get("declarations", []):
        if not isinstance(row, dict) or not isinstance(row.get("name"), str):
            continue
        rows[row["name"]] = {
            "uses": sorted({str(value) for value in row.get("uses", []) if isinstance(value, str)}),
            "axioms": [str(value) for value in row.get("axioms", []) if isinstance(value, str)],
            "hasSorry": row.get("hasSorry") is True,
        }
    missing = [name for name in names if name not in rows]
    if missing:
        raise SystemExit("Lean use extraction did not return declarations: " + ", ".join(missing))
    return rows


def build_graph(
    repo_root: Path,
    exact_uses: dict[str, dict[str, Any]] | None = None,
    relations: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    main_path = repo_root / "lean/main.lean"
    if not main_path.is_file():
        raise SystemExit(f"Missing assembled Lean proof: {main_path}")
    raw_bytes = main_path.read_bytes()
    main_text = raw_bytes.decode("utf-8")
    main_sha = hashlib.sha256(raw_bytes).hexdigest()

    matches = list(DECLARATION_RE.finditer(main_text))
    declarations: list[dict[str, Any]] = []
    for index, match in enumerate(matches):
        start = match.start()
        end = matches[index + 1].start() if index + 1 < len(matches) else len(main_text)
        raw = main_text[start:end]
        kind, name = match.group(1), match.group(2)
        statement = raw.split(":=", 1)[0].strip()
        line = main_text.count("\n", 0, start) + 1
        declarations.append({
            "kind": kind,
            "name": name,
            "raw": raw,
            "statement": statement,
            "line": line,
        })

    if not declarations:
        raise SystemExit(f"No top-level Lean declarations found in {main_path}")
    names = {entry["name"] for entry in declarations}
    if TARGET_NAME not in names:
        raise SystemExit(f"Target declaration {TARGET_NAME} not found in {main_path}")

    nodes: dict[str, dict[str, Any]] = {}
    for entry in declarations:
        name = entry["name"]
        node: dict[str, Any] = {
            "id": name,
            "label": name,
            "status": "verified",
            "statement": entry["statement"],
            "file": "lean/main.lean",
            "declaration": name,
            "line": entry["line"],
            "sha256": hashlib.sha256(entry["statement"].encode("utf-8")).hexdigest(),
            "source_sha256": main_sha,
        }
        if entry["kind"] == "def":
            node["role"] = "definition"
        if name == TARGET_NAME:
            node["target"] = True
            node["role"] = "target"
        if name in ROUTE_NOTES:
            node["use"] = ROUTE_NOTES[name]
        if exact_uses and name in exact_uses:
            lean_info = exact_uses[name]
            if lean_info.get("hasSorry"):
                node["status"] = "pending"
                node["hasSorry"] = True
            if lean_info.get("axioms"):
                node["axioms"] = lean_info["axioms"]
        nodes[name] = node

    edges: dict[tuple[str, str, str], dict[str, Any]] = {}

    def add_edge(source: str, target: str, kind: str, **extra: Any) -> None:
        if not source or not target or source == target or source not in nodes or target not in nodes:
            return
        key = (source, target, kind)
        edge: dict[str, Any] = {"source": source, "target": target, "kind": kind}
        edge.update({key_: value for key_, value in extra.items() if value is not None})
        edges[key] = edge

    reference_edges = 0
    uses_edges = 0
    relation_edges = 0
    verified_relations: list[dict[str, Any]] = []
    if exact_uses is not None:
        for entry in declarations:
            name = entry["name"]
            for other in exact_uses.get(name, {}).get("uses", []):
                if other not in names or other == name:
                    continue
                before = len(edges)
                add_edge(other, name, "uses", extracted="lean")
                if len(edges) > before:
                    uses_edges += 1
        for relation in relations or []:
            relation_id = str(relation.get("id") or "")
            relation_kind = str(relation.get("kind") or "relation")
            conclusion = str(relation.get("conclusion") or "")
            evidence = str(relation.get("evidence") or "")
            premises = [str(premise) for premise in relation.get("premises", []) if str(premise)]
            if not relation_id or not conclusion or not premises or not evidence:
                raise SystemExit(f"Invalid relation entry: {relation}")
            missing = [name for name in [conclusion, *premises] if name not in nodes]
            if missing:
                raise SystemExit(f"Relation {relation_id} references unknown declarations: {', '.join(missing)}")
            for premise in premises:
                before = len(edges)
                add_edge(
                    premise,
                    conclusion,
                    "relation",
                    relationKind=relation_kind,
                    relationId=relation_id,
                    relationStatus="verified",
                    evidenceTheorem=evidence,
                )
                if len(edges) > before:
                    relation_edges += 1
            verified_relations.append({
                "id": relation_id,
                "kind": relation_kind,
                "premises": premises,
                "conclusion": conclusion,
                "evidenceTheorem": evidence,
                "status": "verified",
            })
    else:
        for entry in declarations:
            name = entry["name"]
            masked = mask_lean(entry["raw"])
            referenced = sorted({
                token for token in IDENTIFIER_RE.findall(masked)
                if token in names and token != name
            })
            for other in referenced:
                before = len(edges)
                add_edge(other, name, "reference", approximate=True)
                if len(edges) > before:
                    reference_edges += 1

    node_list = [nodes[name] for name in sorted(nodes, key=lambda value: (nodes[value].get("status") != "verified", value))]
    edge_order = {"parent": 0, "dependsOn": 1, "certificate": 2, "uses": 3, "reference": 4, "relation": 5}
    edge_list = sorted(
        edges.values(),
        key=lambda edge: (edge_order.get(edge["kind"], 9), edge["source"], edge["target"]),
    )
    target_node = nodes[TARGET_NAME]
    target_verified = target_node["status"] == "verified"
    counts = {
        "total": len(node_list),
        "verified": sum(1 for node in node_list if node["status"] == "verified"),
        "pending": sum(1 for node in node_list if node["status"] == "pending"),
        "refuted": sum(1 for node in node_list if node["status"] == "refuted"),
        "superseded": sum(1 for node in node_list if node["status"] == "superseded"),
        "relations": len(verified_relations),
        "parentEdges": 0,
        "usesEdges": uses_edges,
        "relationEdges": relation_edges,
        "edges": len(edge_list),
        "referenceEdges": reference_edges,
    }
    now = datetime.datetime.now().astimezone()
    extracted_local = f"{now.day} {now.strftime('%B %Y at %H:%M %Z')}"
    extracted_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    snapshot_id = f"main-{main_sha[:8]}"
    snapshot = {
        "snapshot_id": snapshot_id,
        "extracted_at_utc": extracted_utc,
        "extracted_local": extracted_local,
        "source_run": "lean/main.lean",
        "source_sha256": main_sha,
        "goals": counts["total"],
        "verified": counts["verified"],
        "pending": counts["pending"],
        "relations": counts["relations"],
        "target_approved": True,
        "target_verified": target_verified,
        "target_refuted": False,
        "edge_source": "lean-environment" if exact_uses is not None else "source-scan",
    }
    current = {
        "id": "current",
        "label": f"Current proof · main.lean · {main_sha[:8]}",
        "created_at": extracted_utc,
        "updated_at": extracted_utc,
        "snapshot_id": snapshot_id,
        "source_run": "lean/main.lean",
        "counts": counts,
        "file": "proof-graph.json",
        "current": True,
    }
    return {
        "schema": 1,
        "generated_at": extracted_utc,
        "repository": REPOSITORY,
        "snapshot": snapshot,
        "lineage": {"latest_snapshot_id": snapshot_id, "runs": 1, "seeds": 0},
        "target": {
            "name": TARGET_NAME,
            "statement": target_node["statement"],
            "approved": True,
            "verified": target_verified,
            "refuted": False,
            "node": target_node,
        },
        "edge_source": "lean-environment" if exact_uses is not None else "source-scan",
        "plan_updated_at": extracted_utc,
        "created_at": extracted_utc,
        "counts": counts,
        "frontier": {"open_goals": [], "target_connected": [], "negative_routes": []},
        "audit": {"selected": None, "passed": None, "failed": None, "generated_at": None},
        "nodes": node_list,
        "edges": edge_list,
        "relations": verified_relations,
        "runs": [current],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", default=str(ROOT))
    parser.add_argument("--output-dir", default=str(ROOT / "graph"))
    parser.add_argument(
        "--extract-lean-uses",
        action="store_true",
        help="run Lean on lean/main.lean to extract exact elaborated direct uses",
    )
    parser.add_argument(
        "--lean-project",
        default=None,
        help="Lake project directory for Lean extraction (default: <repo-root>/lean)",
    )
    args = parser.parse_args()
    repo_root = Path(args.repo_root).resolve()
    output_dir = Path(args.output_dir).resolve()
    exact_uses = None
    relations: list[dict[str, Any]] | None = None
    if args.extract_lean_uses:
        lean_project = Path(args.lean_project).resolve() if args.lean_project else repo_root / "lean"
        exact_uses = extract_lean_uses(repo_root, lean_project, declaration_names(repo_root))
        relations = load_lean_relations()
    graph = build_graph(repo_root, exact_uses, relations)
    write_json(output_dir / "proof-graph.json", graph)
    edge_summary = (
        f"{graph['counts']['usesEdges']} Lean-use"
        if exact_uses is not None
        else f"{graph['counts']['referenceEdges']} source-reference"
    )
    print(
        f"Wrote {output_dir / 'proof-graph.json'}: "
        f"{graph['counts']['total']} nodes, {graph['counts']['edges']} edges "
        f"({edge_summary}, {graph['counts']['relations']} certified relations), {len(graph['runs'])} runs"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

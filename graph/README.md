# Sunny Lines proof graph

Interactive graph of the verified Lean proof of **IMO 2025 Problem 1 (Sunny Lines)**.

The graph is generated from the assembled proof in `lean/main.lean` by
`scripts/build_proof_graph.py`.

It contains:

- one node for every top-level theorem, lemma and definition in `lean/main.lean`
- `sunny_classification` as the verified target
- **Lean use** edges extracted by Lean from the elaborated declaration types and
  proof terms (`scripts/lean_uses_extractor.lean`) — exact direct constant uses
  restricted to declarations in the graph
- **Certified relations** from `scripts/lean_relations.json`, verified by Lean
  assembling `scripts/lean_relation_certificates.lean` against `main.lean`:
  - `zero_sunny_cover`, `saturated_axis_cover`, `three_sunny_cover` ⇒
    `sunny_sufficient` (`requires-all`)
  - `forward_small`, `two_sunny_general`, `sunny_sufficient` ⇒
    `sunny_classification` (`requires-all`)
- source file and line links into `lean/main.lean`
- proof-route notes from the repository README
- the assembled proof route, with `Proof view` (layered) and `Force overview` modes

The individual `lean/*.lean` files are development snapshots and are not
imported by `main.lean`; they are not duplicated as separate graph nodes.

If `build_proof_graph.py` is run without `--extract-lean-uses`, it falls back to
approximate lexical `reference` edges. The Pages workflow always runs Lean
extraction and relation-certificate verification.

Generated data files (`proof-graph.json` and any `runs/` directory) are ignored
by git and rebuilt in the workflow. The workflow deploys the viewer to GitHub
Pages under `/graph/`.

Local build:

```bash
python3 scripts/build_proof_graph.py --output-dir graph
python3 -m http.server 8765 --directory graph
```

For exact Lean edges locally, run the generator from a built Lean/Mathlib
project:

```bash
python3 scripts/build_proof_graph.py --output-dir graph --extract-lean-uses --lean-project lean
```

Open `http://127.0.0.1:8765/`.

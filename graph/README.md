# Sunny Lines proof graph

Interactive graph of the verified Lean proof of **IMO 2025 Problem 1 (Sunny Lines)**.

The graph is generated from the assembled proof in `lean/main.lean` by
`scripts/build_proof_graph.py`.

It contains:

- one node for every top-level theorem, lemma and definition in `lean/main.lean`
- `sunny_classification` as the verified target
- approximate source-reference edges extracted from Lean declarations
- source file and line links into `lean/main.lean`
- proof-route notes from the repository README
- the assembled proof route, with `Proof view` (layered) and `Force overview` modes

The individual `lean/*.lean` files are development snapshots and are not
imported by `main.lean`; they are not duplicated as separate graph nodes.

Generated data files (`proof-graph.json` and any `runs/` directory) are ignored
by git and rebuilt in the workflow. The workflow deploys the viewer to GitHub
Pages under `/graph/`.

Local build:

```bash
python3 scripts/build_proof_graph.py --output-dir graph
python3 -m http.server 8765 --directory graph
```

Open `http://127.0.0.1:8765/`.

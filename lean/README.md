# Lean project

This directory contains the Lean 4 source for the sunny-lines proof.

Pinned environment:

- Lean: `v4.37.0-rc1` (`lean-toolchain`)
- Mathlib: commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`lakefile.toml`, `lake-manifest.json`)

From this directory, build the assembled proof:

```sh
lake exe cache get   # download prebuilt Mathlib oleans; or run `lake build Mathlib`
lake env lean main.lean
```

Expect three `push_neg` deprecation warnings and no errors. The final theorem is `sunny_classification` in `main.lean`.

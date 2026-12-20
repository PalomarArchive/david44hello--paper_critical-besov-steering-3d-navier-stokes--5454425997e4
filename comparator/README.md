# Lake Comparator Check

To run Lake Comparator against the frozen `comparator/Challenge.lean` and `comparator/comparator.json` on Linux (with `bwrap` / bubblewrap installed):

1. Stage a clean single-project comparison directory containing the contents of `lean/` (keeping `lean/lake-manifest.json` and `lean/lean-toolchain`), and overlay `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` alongside `CriticalBesovNS.lean`. Lake resolves dependencies from the pinned manifest automatically (on an offline machine with a read-only `v4.35.0` package pool, hard-link `.lake/packages` with `cp -al`).
2. From that staged project directory, run `lake comparator` (or `lake comparator --config comparator.json`) in standard mode and with `--paranoid`. To run the standalone `nanoda 0.4.32` external kernel, copy `comparator.json` to a separate config file, set `"enable_nanoda": false`, and add `"external_kernels": { "nanoda": ["<path-to-nanoda_bin>"] }`, then run `lake comparator --config <nanoda-config>.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

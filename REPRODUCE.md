# Verification and provenance

The compilation target is `EFX4.lean`. Use a fresh extraction with no project `.olean` files. Keep the byte contents of the data files unchanged. No proof script is an executable file in the checker. Lean reads strings and applies the proved checker to the resulting objects.

## A normal Lean installation

Use Lean `v4.19.0` and Mathlib `v4.19.0`. The files `lean-toolchain` and `lakefile.toml` request those versions. From the directory containing this file run

```text
lake update
lake exe cache get
lake build
```

Alternatively, after fetching the Mathlib dependencies, use Python 3.9 or newer to invoke Lean on each local source with a fresh output directory. This makes a local file hash check first, limits the number of simultaneous compiler processes, and prints the final theorems' axiom reports. It uses only the Python standard library.

```text
lake env python -B -S -E audit.py --jobs 4
```

With the matching `lean` executable on `PATH` and matching Mathlib and dependency output directories in `LEAN_PATH`, use the same command without `lake env`. In a small-memory environment use `--jobs 1`. The compiler default thread stack is enlarged for the large proof of statement 469.

## Existing review workstation

The review machine has a separate local toolchain directory containing `lean-4.19.0-windows/bin/lean.exe` and `mathlib4-4.19.0` with Mathlib's cached modules. If the extracted `EFX4_Lean` directory sits inside `output` in the original workspace, the following command uses that installation without network access.

```text
py -3 -B -S -E audit.py --dependencies ../../tmp --jobs 6
```

The script creates a temporary directory under the project for all local outputs and removes it upon completion. It never removes the toolchain or Mathlib dependencies. To check only the published file hashes use `python -B -S -E audit.py --hash-only`.

## Interpretation

Check for the final declaration `Fair.four_agent_efx` and the stronger `Fair.four_agent_efx_seated`. No assumed bound on goods appears. Their only extra axiom beyond the usual three is `Lean.ofReduceBool`. The mathematical statement and proof of the abstract reader do not invoke any external arithmetic solver.

The full run includes all 484 catalog entries. In the intermediate exact certificate there are 8,461 arithmetic queries with 8,820 queried formulas, 133,201 arithmetic conflicts and 1,170,792 resolution steps. The Lean translation shares names within each declaration and removes unreferenced initial clauses. These counts describe the input rather than an extra assumption imposed on the checker.

Recompile from a fresh directory whenever modifying any data. This avoids any reliance on an incremental build tool detecting changes inside `include_str`.

## Optional provenance check

The files in `conversion` were used to construct the data, separately from Lean compilation. To regenerate them in a copy, put the contents of the companion `EFX4_exact.zip` in a sibling of `conversion` named `exact` so that `exact/kernel.py` and `exact/rules.py` are present. The input SHA-256 hashes are

```text
edffd468ef6ae363d5d9670b0f6603fd930ff8b2d8ad57b7dcc8fd5fa350c66a  efx4_proof.json.gz
6e9d5e696c2357ae4d0510e19eef9f0721f06c38482612049751a085058ebbea  integer_steps.json.gz
```

Run `python -B -S -E conversion/proofs.py` and compare the files in `conversion/data` with `EFX4/data`. The conversion relies on the syntax in the companion Python project. All numbers, terms, and script instructions it writes are treated as untrusted by the Lean proof. `conversion/batches.py` shows the partition into 19 ranges. The packaged sources add the `EFX4.` module path to local imports.

Because the catalog is interpreted by a proved checker, its reading and translation can be audited separately from the final target. The main semantic check is `Fair.Four.entry` for `catalog[470]?` in `EFX4/Target.lean`.

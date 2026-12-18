# Provenance of these files

The Lean sources were written by the authors and delivered as the archive
`Lean-proofs-v6.zip`, SHA-256
`ef4cb0d3aadcfce0d8aab3ff0245cb1024353fb0de732ea78c64af50539883aa`. They accompany
version 2 of the paper. This directory earlier held only the `GroupSteiner`
library, from an older archive, as the companion to version 1.

## What was imported

The whole Lake project of the archive, byte for byte:

- `GroupSteiner.lean` and the 102 modules under `GroupSteiner/` (Part I).
- `DirectedSteiner.lean` and the 618 modules under `DirectedSteiner/` (Parts II
  and III and the appendices), including two directories of adapted third-party
  code, each with its own licence:
  - `DirectedSteiner/Ragavan/`: 52 modules adapted from Seyoon Ragavan's
    formalization of a design theorem,
    [design-pir-quasipolylog at 6203cfa](https://github.com/sragavan99/design-pir-quasipolylog/tree/6203cfaf4395ca8766fccf9d39d126dfcd861de9),
    under the MIT licence in that directory. `verify_upstream.py` there compares
    them with an independent checkout of the original.
  - `DirectedSteiner/Lifting/`: 14 modules adapted from the CslibFrontier
    formalization of the Garg–Göös–Kamath–Sokolov lifting theorem,
    [cslib-frontier at 7c25159](https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf),
    under the Apache 2.0 licence, with the `NOTICE` and `PROVENANCE.md` in that
    directory.
- The 18 audit files under `Checks/`, `lean-toolchain`, `lake-manifest.json` and
  `.gitignore`.

Two files are not the archive's. `lakefile.toml` is the archive's file with the
audit files declared as a third library, so that `lake build` builds them too and
nothing escapes it. `Checks.lean` imports the 18 audit files and exists only for
that purpose; the archive runs them one by one instead.

Left out: the archive's own README (its section map is superseded by
`docs/paper-map.md`), its verification script `verify.py`, the checksum file
`Checks/Frozen.sha256`, the frozen assignment templates and logs under `freeze/`
and `audit/`, and `upstream/`, a reference copy of Ragavan's original modules.

## What was verified at import

- Every imported file matches the archive's own manifest `Checks/Frozen.sha256`:
  748 of 748 entries.
- The sources contain no occurrence of `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `native_decide` or `extern`.
- All 720 library modules are reachable from `GroupSteiner.lean` and
  `DirectedSteiner.lean`, following both `import` and the module system's
  `public import`. `GroupSteiner` imports only Mathlib and itself;
  `DirectedSteiner` imports `GroupSteiner.Main` in one place,
  `DirectedSteiner/Lower/GroupNetwork.lean`.
- `lake build` with Lean 4.37.0 and the dependency commits recorded in
  `lake-manifest.json` completed successfully: 8,619 jobs, no error, no warning,
  no `sorry`.
- The 18 audit files print the kernel axioms of 1,092 declarations in 1,093
  queries. The only axioms reported are `propext`, `Classical.choice` and
  `Quot.sound`.

## Compared with the previous import

In the 102 modules of `GroupSteiner`, 34 files differ from the version imported
earlier. All 416 declarations in those files were compared: no statement changed.
The differences are proofs and syntax adjusted for the move from Lean 4.32.2 to
4.37.0. The numbering of the paper did change between its two versions; see the
statement map.

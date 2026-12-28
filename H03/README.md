# Helly balls — H03 local review package

This is an unpublished extension for review. The two explicit thresholds are in H03.lean. Both specialize OrderAudit.threshold with the same local order and either a prescribed or an unrestricted global conclusion. Threshold.lean gives the chord-order equivalence and a majority argument on a family of 4d−4 balls. The formal obstruction only requires closed hits on tests of size at most 2d−2. The layer construction on 2d−1 balls and the direct strict ordered reading of the mirror construction in the paper are separate written proofs. Bridge.lean checks the unordered formulation on finite sets of centres.

## Rebuild

Use a fresh extraction, Python 3.11 or later with assertions enabled, Git, and the pinned Lean 4.38.0-rc1 distribution including lean, leanexport and leanchecker. The driver uses one Lean process at a time and two worker threads. It does not use the old projects. It creates a unique check-* subdirectory, including the export and logs. Allow at least 1 GB of free space plus the Mathlib cache. Commands below assume Windows PowerShell.

With a prepared dependency cache, set HELLY_PACKAGES to the absolute directory containing the nine Git checkouts listed in lock.json, with compiled .lake/build/lib/lean directories for all imported dependencies (Cli may be source only). Otherwise, with elan and Lake installed, the intended dependency setup in this directory is

    lake update
    lake exe cache get

This optional network setup was not exercised in this review. The default package directory is .lake/packages here. The build checks all nine Git heads against lock.json. Use HELLY_BIN for a nondefault directory containing the pinned executables. Do not use optimized Python.

    python -B -X utf8 run.py

To add the external con-ron checker, place it in HELLY_BIN or set HELLY_RON to the executable path, then use this command instead

    python -B -X utf8 run.py --ron

The script compiles 43 modules in isolation, checks axiom lists, exports all targets together, replays the export, and traces declaration dependencies. Read H03.log, Threshold.log, Bridge.log, proof-closures.json, commands.jsonl and passed.json in the new directory. The shared export is a common trust boundary. Cached dependencies and the checkers themselves are not rebuilt. Inspect the mathematical definitions too. SHA256SUMS covers the input files and excludes itself.

## Provenance and scope

* The 40 original modules are from MercuryOM, helly-line-transversals-unit-balls, v1.0, commit b7cd503c2c722dd3fafe8151c2d463307fb461b4, Lean-v1.0. The list shared.txt names the 18 modules also in geometric-permutations-of-unit-balls v1.1, commit 99423a8db5452ac84ec05579a6c57ad864fa98cd. The projects retain their existing rights and terms.
* Bridge.lean is the earlier local Trust1227 audit supplement. Threshold.lean is the Batch10-1228 local extension, adapting three voting lemmas from Vote.lean. H03.lean presents two corollaries with explicit conclusions. The alternative upper bounds and the majority-based ordered lower bound use the four-ball exclusion and both certificate trees. The original unordered lower bound does not.
* The driver and inventory adapt the Trust1227 and Batch10-1228 audit routines. The research, formal proofs, implementation, checks and exposition involved AI assistance, including Codex for the local extension and integration. This local package awaits independent review. It does not certify the paper's topological argument or establish priority. No redistribution permission is added.


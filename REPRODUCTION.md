# Reproducing the checks

**Chain covers in powers of finite graded posets** · Nicholas Beauchamp · v1

[Classification.lean](physical/Classification.lean) states the criterion and its consequences. [Classified.lean](physical/Classified.lean) proves the two equivalences exported together. The separate gap statements, including the obstruction from branching, can be checked in the source build. The article explains the Boolean correspondence and gives a twelve-state example by hand.

The Lean build checks 278 modules and 1,151 requested axiom reports. The portable proof contains the two ratio equivalences. See the full build for the separate gap results. The mathematical target of the portable check is `Review.classified`. Compare the [printed declarations](evidence/export/readback.txt) with the stated result, including the order of quantifiers. The [tool record](evidence/export/tools.json) fixes the exporter and checker revisions.

## Verify the files and the exported proof

Use a clean directory with Python 3.11 or later. The [release](https://github.com/OneMoreCupOfCoffee/graded-chain-covers/releases/tag/v1) lists the SHA-256 of each asset in SHA256SUMS.txt. Extract the archive ending in `-lean-supplement.zip` for the proof replay. The repository contains the sources and check records. Only the release supplement includes the large file `evidence/export/proof.ndjson`.

From the extracted root run the following commands, replacing PATH_TO_NANODA with the absolute path to a trusted checker. The first command also works from a clean clone. Run it before creating any new files in the tree.

~~~text
python -I -B verify.py audit
python -I -B verify.py nanoda PATH_TO_NANODA
~~~

To build [Nanoda](https://github.com/ammkrn/nanoda_lib) separately, use Git, Rust and Cargo outside the source directory.

~~~text
git clone https://github.com/ammkrn/nanoda_lib.git nanoda
git -C nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --release --locked --manifest-path nanoda/Cargo.toml
~~~

The binary is `nanoda/target/release/nanoda_bin`, with an additional .exe extension on Windows. Allow disk space for a temporary copy of the proof. Lean and Mathlib are unnecessary for this step.

The [replay script](physical/criterion/portable.py) compares checksums and printed declarations. The recorded [Nanoda result](evidence/export/nanoda.log) reads “Checked 31223 declarations with no errors”. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The script changes the final theorem’s proof to its type in a temporary copy. The checker should accept the original and reject the copy with a type comparison error. Investigate any other cause of rejection.

The [Lean4Lean record](evidence/export/lean4lean.log) comes from a separate replay. The two tools count different objects and the sets of dependencies overlap. The totals cannot be added.

## Finite examples

Run `python -B physical/check-criterion.py --check` to compare the recorded finite cases. These checks illustrate the interval criterion. They cannot establish its asymptotic implications.

## Rebuild from Lean sources

Set CUBE_LEAN and CUBE_CHECKER to absolute paths for Lean 4.34.0 and its
leanchecker. Point CUBE_MATHLIB to a built Mathlib checkout at [the recorded revision](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435) with dependencies available under .lake. Use an unused output directory.

~~~text
python -B physical/criterion/rebuild.py ../graded-replay
~~~

Compare the new final.json with [checked.json](physical/criterion/checked.json), in particular
the source hashes, axiom reports and kernel replay inventory. Time and build paths
can differ. The compiler, Mathlib, host tools and built objects are external. Use the entry point in physical/criterion/rebuild.py to select the classification theorem.

## Regenerate the export and checks

Use the clean revisions pinned in [tools.json](evidence/export/tools.json).
Set CUBE_TOOLCHAIN to the parent of the following checkout directories. Build
lean4export in exporter with lake build lean4export and nanoda_lib in nanoda
with cargo build --release --locked. Copy [CriterionDriver.lean](physical/criterion/CriterionDriver.lean)
and [criterion.toml](physical/criterion/criterion.toml) into lean4lean and run
lake -f criterion.toml build criterioncheck there. Then run from the extracted root.

~~~text
python -B physical/criterion/export.py ../graded-replay ../graded-recheck
~~~

The second directory must be new. The [export receipts](evidence/export/hashes.json)
record the previous check. Independent mathematical review and the question of
priority remain separate from these local checks.

## Interpreting the checks

The local checks depend on the stated compiler, libraries and checker implementations. A proof replay cannot establish mathematical priority or confirm that every explanatory step in the article accurately describes the formal proof. For a reproduction report, include the platform, source digest, tool versions, commands and first discrepancy or final result.

Nicholas Beauchamp directed the extension of the Boolean problem and requested formal verification. OpenAI Codex developed the criterion, construction and converse, wrote the proofs and software, checked the literature and drafted and revised the paper. Anthropic Claude gave feedback on earlier work in the project.

The text is primarily AI-generated. At release, the contributor reported that no part of the mathematical contribution had been both checked and understood by a human. All reported proof checks are local. Independent reproduction, specialist review and assessment of priority remain open.

The portable export includes declarations from Lean, Mathlib and their dependencies. The [notices directory](notices/) gives the corresponding third-party terms and source revisions.

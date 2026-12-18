# Chain covers in powers of finite graded posets

Nicholas Beauchamp · [ORCID](https://orcid.org/0009-0003-4940-3863) · Preprint v1 · 18 December 2026

[Read the paper](paper/graded-chain-covers.pdf) · [LaTeX source](paper/main.tex) · [Download the release](https://github.com/OneMoreCupOfCoffee/graded-chain-covers/releases/tag/v1) · [Reproduce the checks](REPRODUCTION.md)

Suppose a history must pass through several prescribed states in order. Counting requests at one fixed sequence of ranks gives a lower bound on the number of histories. When does that bound predict the answer to vanishing relative error?

For powers of a fixed nontrivial finite bounded graded poset and a fixed number of checkpoints, a finite flow test decides the question. For two checkpoints, test intervals touching the bottom or top. For three or more, test every interval. For states given by the completed tasks of a prerequisite order, the ratio tends to one exactly when the tasks form a disjoint union of chains.

The [companion Boolean paper](https://github.com/OneMoreCupOfCoffee/boolean-chain-covers/releases/tag/v1) proves the two-element case by a direct argument. Both papers address the same limit in that case.

## What Lean checks

[Classification.lean](physical/Classification.lean) states the criterion and its consequences. [Classified.lean](physical/Classified.lean) proves the two equivalences exported together. The separate gap statements, including the obstruction from branching, can be checked in the source build. The article explains the Boolean correspondence and gives a twelve-state example by hand.

The portable proof starts at `Review.classified`. Compare the [printed declarations](evidence/export/readback.txt) with the theorem in the paper. Each target must be read with its definitions and quantifiers.

## Checking the release

Use Python 3.11 or later in a clean copy of this repository.

~~~text
python -I -B verify.py audit
~~~

The audit checks file digests. For proof replay, download the [Lean supplement](https://github.com/OneMoreCupOfCoffee/graded-chain-covers/releases/download/v1/graded-chain-covers-lean-supplement.zip), extract it and follow the [reproduction guide](REPRODUCTION.md). The release includes a separate PDF, TeX source and SHA-256 checksums. To compile the paper locally, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in the paper directory.

## Research contributions

Nicholas Beauchamp directed the extension of the Boolean problem and requested formal verification. OpenAI Codex developed the criterion, construction and converse, wrote the proofs and software, checked the literature and drafted and revised the paper. Anthropic Claude gave feedback on earlier work in the project.

The text is primarily AI-generated. At release, the contributor reported that no part of the mathematical contribution had been both checked and understood by a human. All reported proof checks are local. Independent reproduction, specialist review and assessment of priority remain open.

See the [citation metadata](CITATION.cff) and [third-party notices](notices/).

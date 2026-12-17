# Structural Detectability in Read-Once Boolean Trees: Lean Proof Artifact

Alankar Sukhdev Singh Khara, Natural Philosophy Research Centre, British Columbia, Canada.

This repository accompanies the author's manuscript *Structural Detectability in Read-Once Boolean Trees: When Separate Fault Coverage Guarantees Mixed Fault Detection*. It contains a reproducible Lean formalization and independent finite regression scripts, not the manuscript itself.

## What was verified

All seven numbered mathematical results have Lean formalizations. They include the exact test counts for signed, stuck-at, and mixed faults; the minimum four-input separation and its extension to every greater arity; and the structural criterion for when separate fault coverage guarantees mixed coverage. See the [claim register](CLAIMS.md) for the theorem mapping, examples, finite counts, and scope boundaries.

The supported model uses fixed trees of Boolean AND and OR gates with independent inputs and disjoint sibling supports. The formalization does not assert novelty, journal acceptance, or correctness of a deployed parser or agent. The question of the least failing suite for an arbitrary fork remains open.

## Reproduce

Use Lean 4.8.0 and Python 3.12 on a Unix-like system. The proof modules use the standard Lean distribution, not Mathlib. The test scripts use only Python's standard library.

    sha256sum -c SHA256SUMS
    sh check-core.sh full > run.log
    python3 check-results.py run.log

GitHub Actions runs the same steps, including a clean Lean build. The audit checks the principal theorem dependencies and permits only Lean's standard propext, Classical.choice and Quot.sound. The script rejects proof placeholders and native compiler-based proof shortcuts. The Python checks separately replay the finite experiments.

## Citation and attribution

Cite the archived [v1.0.0 proof artifact, DOI 10.5281/zenodo.25317698](https://doi.org/10.5281/zenodo.25317698), or see the [GitHub release](https://github.com/alankarkhara/Boolean-Tree-Detectability-Proofs/releases/tag/v1.0.0) and [CITATION.cff](CITATION.cff). This DOI identifies the software archive, not the manuscript. The conceptual contribution and mathematical formulation are the author's. The manuscript discloses AI assistance with formalization and implementation; the attached proof code is intended to be checked by the Lean kernel.

See the [public Lean proof archive index](PROOF-ARCHIVES.md) for the three graph-coloring proof artifacts.

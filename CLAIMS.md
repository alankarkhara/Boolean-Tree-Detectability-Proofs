# IEEE manuscript mathematical claim register

Scope: *Structural Detectability in Read-Once Boolean Trees: When Separate Fault Coverage Guarantees Mixed Fault Detection*, by Alankar S. S. Khara. This is a proof companion; the manuscript is not included. A checked declaration verifies the stated mathematics in the specified model, not toolchain performance, priority, outside citations, or peer review.

| Submitted claim | Lean result | Interpretation |
|---|---|---|
| Theorem 1: exact joint minimum and independent positive/negative lower bounds | `optimal`, `mixedOptimal`, `signedLabelMinimum`, `mixedLabelMinimum`, `oneSuiteAttainsBoth` | One optimal suite works for signed and mixed families; (P+Q\le n+1). |
| Lemmas 2–3: uniqueness of signed labelling; separating-suite lower bounds | `unique`, `lower`, `jointLower` | Fixed placement and read-once disjointness for semantic uniqueness. |
| Corollary 4: exact stuck-at minimum | `stuckLower`, `stuckOptimal` | Includes both per-output lower bounds even with only detection in the definition. |
| Lemma 5: hitting-set characterization | `finiteHittingCriterion`, `outputRequirement` | Constant root cuts represent the two output classes. |
| Theorem 6: every (n\ge4) admits a gap with (n+1) tests | `theoremSix` | Original rival semantics, with rows pairwise distinct on the used input coordinates. |
| Four-input witness, exactly three missed mixed behaviors, and smallest possible gap | `signedPass`, `stuckPass`, `miss`, `exactThreeMissedBehaviors`, `smallestSeparation` | No gap below four inputs or with at most four rows at four inputs. Checked through canonicalization, rival and suite reflection, and pure kernel evaluation. Distinct missed behaviors are represented by distinct masks. |
| Worked suites; specific omitted fault witnesses | `signedMissSuiteValid`, `stuckMissSuiteValid`, `anchoredFourRobust`, `exampleSignedMissesStuck`, `exampleStuckMissesSigned`, `fiveAltDisagreement`, `mixedCoverageMonotone` | Detection predicates and exact guard disagreements, not merely concrete evaluations. |
| Exact minimum-suite count table | `FourCube.twoInputMinSuiteCounts`, `FourCube.fourInputMinSuiteCounts`, `FourCube.maskSelection` | Counts (3,1,1,1) and (36,18,4,4) in the normalized finite suite enumerator; selected-row list length and four-bit semantic check are proved separately. |
| Theorem 7: separate coverage, fork-freedom, and equality at (n+1) | `theoremSeven`, `scanDecidesReuse`, `fourLeafGapIffAlternating` | Same finite suites and rival relations as the submitted statement. |
| Counts and fork recognition, and size of explicit test matrix | `Fused.scanCounts`, `Fused.scanCountBound`, `Fused.scanVisits`, `Fused.scanStackDepth`, `Fused.flagsCorrect`, `Fused.optimalMatrixBits` | Measures one visit per tree node, (2n-1) visits, stack depth (h), (n(P+Q)) Boolean entries. Not a wall-clock or bit-operation claim. |
| Figure 2: unstructured observation lower bound | `unlimitedRivalBound` | All (2^n) assignments needed against arbitrary functions; a pointwise-flipped function witnesses any missing assignment. |
| Section IX: ordered references, optimal-size distributions, fork populations, distinct signed/mixed rivals | `referenceCountsReported`, `orderedMinimaReported`, `orderedForkPopulation`, `signedRivalCountsReported`, `mixedRivalTotalsReported`, `manuscriptRivalGrandTotals` | Semantic classification proves the distinctness/counting formulas. The separate Python tests still reproduce the original execution records. |
| Section IX: repeated-variable lower bound | `repeatedVariableLower` | Explicit signed occurrence edits plus counting; a different family where read-once disjointness fails. |
| Section X: abstract guard example | `sclGuardDisagreements`, `fiveAltDisagreement`, `anchoredFourRobust` | Both opposite decision errors and the distinction made by the four-row suite are checked. Does not certify a deployed parser or agent. |

The proof project does not prove bibliographic or novelty statements, establish actual historical execution records by theorem proving, or solve the general least-witness problem which the paper explicitly leaves open. The example-suite count tables are finite computations; the methods in the source distinguish logical reflection from numerical enumeration. The proof companion is not a preprint, an editorial decision, or an endorsement by IEEE or arXiv.

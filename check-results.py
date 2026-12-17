from pathlib import Path
import re
import sys
s=Path(sys.argv[1]).read_text()
expected=['Constructed witnesses verified: 382','6 1344 348 profiles','5 224 32 tables+profiles','Lean (version 4.8.0', 'CORE PASS','6 82','7 308',
'1 1 1 Counter({(2, 2): 1})','2 2 14 Counter({(3, 3): 2})',
'3 8 248 Counter({(4, 4): 8})','4 40 5080 Counter({(5, 5): 38, (4, 4): 2})',
'5 224 114464 Counter({(6, 6): 192, (5, 5): 32})',
'total mixed comparisons 363165','[3, 1, 1, 1]','[36, 18, 4, 4]',
'Five-row example, remaining undetected mixed functions: 3',
"4 {'trees': 40, 'trees_with_gap': 2, 'subsets': 100680}"]
for k in ('lower','jointLower','semanticLower','optimal','mixedOptimal','signedPass','stuckPass','miss','forkCount','safeTree','narrow','universal','theoremSeven'):
 expected.append("'E58."+k+"' depends on axioms:")
for k in expected:
 if k not in s:raise SystemExit('Missing expected output: '+k)
if any(k in s for k in ['sorryAx','error:','FOUND','Traceback']):raise SystemExit('Failure present')
for name in ('E58.stuckLower','E58.stuckOptimal','E58.signedLabelMinimum',
 'E58.mixedLabelMinimum','E58.oneSuiteAttainsBoth','E58.finiteHittingCriterion',
 'E58.outputRequirement','E58.scanDecidesReuse','E58.scanCostExact',
 'E58.scanLinearVisits','E58.theoremSix','E58.noGapAtMostThree',
 'E58.fourLeafForkShape','E58.fourLeafGapNeedsFour','E58.fourLeafGapIffAlternating','E58.renameSuiteIffs','E58.repeatedVariableLower',
 'E58.FourCube.fourCubeAndNoSmallGap','E58.FourCube.fourCubeOrNoSmallGap','E58.FourCube.fourCubeMissesExactlyThree','E58.anchoredFourRobust',
 'E58.fiveAltDisagreement','E58.signedMissSuiteValid','E58.stuckMissSuiteValid',
 'E58.sclGuardDisagreements','E58.cubeRowWorld','E58.cubeLeafMask','E58.cubeGateMask','E58.cubeNegMask',
 'E58.suiteMaskExists','E58.rowMaskExists','E58.maskDisagreementZero','E58.maskSeen',
 'E58.cubeTablesSound','E58.cubeTablesComplete','E58.cubeMaskBound','E58.cubeMaskUnique',
 'E58.fourLeafNoSmallGapOfCanonical','E58.noFourLeafGapWithAtMostFourRows',
 'E58.maskCheckStatement','E58.smallestSeparation','E58.exactThreeMissedBehaviors',
 'E58.referenceCountsReported','E58.signedRivalCountsReported','E58.mixedRivalTotalsReported',
 'E58.manuscriptRivalGrandTotals','E58.orderedRefsForkTest','E58.orderedForkPopulation',
 'E58.orderedMinimaReported','E58.Fused.scanCounts','E58.Fused.scanVisits','E58.Fused.scanStackDepth','E58.Fused.flagsCorrect','E58.Fused.optimalMatrixBits',
 'E58.unlimitedRivalBound','E58.mixedCoverageMonotone',
 'E58.FourCube.twoInputMinSuiteCounts','E58.FourCube.fourInputMinSuiteCounts','E58.FourCube.maskSelection'):
    if not re.search(r"^'" + re.escape(name) + r"' (depends on axioms:|does not depend on any axioms)", s, re.M):
        raise SystemExit('Missing claim audit: ' + name)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in s.splitlines():
    if 'depends on axioms:' not in line:
        continue
    match = re.fullmatch(r".*depends on axioms:\s*\[(.*?)\]", line)
    if not match:
        raise SystemExit('Could not parse axiom audit: ' + line)
    deps = {x.strip() for x in match[1].split(',') if x.strip()}
    if deps - allowed:
        raise SystemExit('Unexpected proof dependency: ' + line)
print('Expected results confirmed')

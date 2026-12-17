import FiniteMinimum
namespace E58
open FourCube

theorem noMaskGaps (b : Bool) : failures b = [] := by
  cases b
  · exact fourCubeOrNoSmallGap
  · exact fourCubeAndNoSmallGap

theorem noFourLeafGapWithAtMostFourRows (t : T) (fr : free t) (ht : leaves t = 4)
    (s : List W) (hsz : s.length ≤ 4) (hv : valid t s) (hk : stuckDetects t s) :
    robust t s :=
  noFourLeafGapWithAtMostFourRowsOfMasks noMaskGaps t fr ht s hsz hv hk

theorem smallestSeparation (t : T) (fr : free t) (ht : leaves t ≤ 4)
    (s : List W) (hv : valid t s) (hk : stuckDetects t s) (bad : ¬ robust t s) :
    leaves t = 4 ∧ 5 ≤ s.length :=
  smallestSeparationOfMasks noMaskGaps t fr ht s hv hk bad

#print axioms E58.noFourLeafGapWithAtMostFourRows
#print axioms E58.smallestSeparation
end E58

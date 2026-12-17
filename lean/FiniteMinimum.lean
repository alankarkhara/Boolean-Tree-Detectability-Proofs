import SuiteMasks
import CubeRivals
import FourNormalize
namespace E58
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000
open FourCube
open T

def admitsChoice (m : Mode) (t : T) (s : List W) : Prop :=
  ∀ f, CubeChoice m t f → (∀ w ∈ s, ev t w = f w) → ∀ w, ev t w = f w

theorem listLabelPresent (t : T) (s : List W) (b : Bool) :
    0 < n s t b ↔ ∃ w ∈ s, ev t w = b := by
  constructor
  · intro h
    unfold n at h
    cases eq : List.filter (fun w => ev t w == b) s with
    | nil => simp [eq] at h
    | cons w r =>
      have hw : w ∈ List.filter (fun w => ev t w == b) s := by simp [eq]
      have h' := List.mem_filter.mp hw
      exact ⟨w,h'.1,(eq_of_beq h'.2)⟩
  · rintro ⟨w, hw, hb⟩
    exact posLab hw hb

theorem maskCheckStatement (t : T) (s : List W) (d y : Nat) (m : Mode)
    (ht : cubeTree t) (drep : RepresentsSuite d s)
    (yBound : y < 65536) (yRep : realizesOnCube y (ev t)) :
    passes y d (cubeTables m t) = true ↔
      0 < n s t true ∧ 0 < n s t false ∧ admitsChoice m t s := by
  have yW (w : W) := cubeRealizesWorld (cubeRefChoice t ht) ht yRep w
  have seenTrue : d &&& y ≠ 0 ↔ 0 < n s t true := by
    rw [maskSeen drep, listLabelPresent]
    simp only [yW]
  have seenFalse : d &&& FourCube.neg y ≠ 0 ↔ 0 < n s t false := by
    rw [maskSeen drep, listLabelPresent]
    have e (w : W) : (FourCube.neg y).testBit (cubeRow w) = true ↔ ev t w = false := by
      change (y ^^^ 65535).testBit (cubeRow w) = true ↔ _
      rw [cubeNegMask _ _ (cubeRowLt w), yW]
      cases ev t w <;> decide
    simp only [e]
  simp only [passes, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    beq_iff_eq, bne_iff_ne, seenTrue, seenFalse]
  constructor
  · rintro ⟨⟨pos, nega⟩, checked⟩
    refine ⟨pos, nega, ?_⟩
    intro f hf agree w
    obtain ⟨a, am, bits⟩ := cubeTablesComplete hf ht
    have fW (x : W) := cubeRealizesWorld hf ht bits x
    have z : ((a ^^^ y) &&& d) = 0 :=
      (maskDisagreementZero drep).mpr (fun x hx => (fW x).trans ((agree x hx).symm.trans (yW x).symm))
    rcases checked a am with he | hz
    · exact (yW w).symm.trans ((congrArg (fun j : Nat => j.testBit (cubeRow w)) he).symm.trans (fW w))
    · exact False.elim (hz z)
  · rintro ⟨pos, nega, checked⟩
    refine ⟨⟨pos,nega⟩,?_⟩
    intro a am
    by_cases hz : ((a ^^^ y) &&& d) = 0
    · left
      obtain ⟨f, hf, bits⟩ := cubeTablesSound m t ht am
      have fW (x : W) := cubeRealizesWorld hf ht bits x
      have e := (maskDisagreementZero drep).mp hz
      have eq := checked f hf (fun x hx => (yW x).symm.trans ((e x hx).symm.trans (fW x)))
      exact boundedMaskEq (cubeMaskBound m t ht am) yBound
        (fun r hr => (bits r hr).trans ((eq (cubeWorld r)).symm.trans (yRep r hr).symm))
    · exact Or.inr hz

theorem canonicalRefRealizes (b : Bool) :
    let y := (FourCube.tables .reference b).head!
    y < 65536 ∧ realizesOnCube y (ev (normalizedFork b)) := by
  have ht := normalizedForkCube b
  obtain ⟨a, ha, rep⟩ := cubeTablesComplete (cubeRefChoice (normalizedFork b) ht) ht
  have hb := cubeMaskBound .reference _ ht ha
  have h : a = (FourCube.tables .reference b).head! := by
    rw [normalizedForkTables] at ha
    have single : (FourCube.tables .reference b).length = 1 := by cases b <;> decide
    revert ha single
    generalize FourCube.tables .reference b = ls
    intro ha single
    cases ls with
    | nil => simp at ha
    | cons hd tl =>
      have et : tl = [] := List.length_eq_zero.mp (by simp at single; omega)
      subst tl
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using ha
  simpa only [h] using And.intro hb rep

theorem canonicalNoSmallGapOfMasks (noGaps : ∀ b, failures b = []) (b : Bool) (s : List W) (sz : s.length ≤ 4)
    (hv : valid (canonicalAlternating b) s) (hk : stuckDetects (canonicalAlternating b) s) :
    robust (canonicalAlternating b) s := by
  change valid (normalizedFork b) s at hv
  change stuckDetects (normalizedFork b) s at hk
  change robust (normalizedFork b) s
  let y := (FourCube.tables .reference b).head!
  let t := normalizedFork b
  have ht := normalizedForkCube b
  obtain ⟨yB, yR⟩ := canonicalRefRealizes b
  obtain ⟨d, dm, _, dr⟩ := rowMaskExists s sz
  have c (m : Mode) :
      passes y d (FourCube.tables m b) = true ↔
        0 < n s t true ∧ 0 < n s t false ∧ admitsChoice m t s := by
    rw [← normalizedForkTables]
    exact maskCheckStatement _ _ _ _ _ ht dr yB yR
  have signed : passes y d (FourCube.tables .signed b) = true := by
    apply (c _).mpr
    refine ⟨hv.1,hv.2.1,?_⟩
    intro f fch
    obtain ⟨u, hu, rfl⟩ := choiceSigned fch
    exact hv.2.2 u hu
  have stuck : passes y d (FourCube.tables .stuck b) = true :=
    (c _).mpr ⟨hv.1,hv.2.1,fun f fch => hk f (choiceStuck fch)⟩
  have good : passes y d (FourCube.tables .mixed b) = true := by
    cases he : passes y d (FourCube.tables .mixed b)
    · exfalso
      have a : d ∈ failures b := by
        apply List.mem_filter.mpr
        refine ⟨dm, ?_⟩
        change (passes y d (FourCube.tables .signed b) && passes y d (FourCube.tables .stuck b) && !(passes y d (FourCube.tables .mixed b))) = true
        rw [signed, stuck, he]; rfl
      simp [noGaps b] at a
    · rfl
  obtain ⟨pos, neg',mixed⟩ := (c _).mp good
  exact ⟨pos, neg', fun f hf => mixed f (mixedChoice hf ht)⟩

theorem noFourLeafGapWithAtMostFourRowsOfMasks (noGaps : ∀ b, failures b = []) (t : T) (fr : free t) (ht : leaves t = 4)
    (s : List W) (hsz : s.length ≤ 4) (hv : valid t s) (hk : stuckDetects t s) :
    robust t s :=
  fourLeafNoSmallGapOfCanonical (canonicalNoSmallGapOfMasks noGaps) t fr ht s hsz hv hk

theorem smallestSeparationOfMasks (noGaps : ∀ b, failures b = []) (t : T) (fr : free t) (ht : leaves t ≤ 4)
    (s : List W) (hv : valid t s) (hk : stuckDetects t s) (bad : ¬ robust t s) :
    leaves t = 4 ∧ 5 ≤ s.length := by
  have notSmall : ¬ leaves t ≤ 3 := fun h => bad (noGapAtMostThree t fr h s hv hk)
  have e : leaves t = 4 := by omega
  refine ⟨e, ?_⟩
  by_cases h : s.length ≤ 4
  · exact False.elim (bad (noFourLeafGapWithAtMostFourRowsOfMasks noGaps t fr e s h hv hk))
  · omega

#print axioms E58.maskCheckStatement
#print axioms E58.canonicalNoSmallGapOfMasks
#print axioms E58.noFourLeafGapWithAtMostFourRowsOfMasks
#print axioms E58.smallestSeparationOfMasks
end E58

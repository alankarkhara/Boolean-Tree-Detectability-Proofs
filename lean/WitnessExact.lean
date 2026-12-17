import FiniteMinimum

namespace E58
open FourCube

theorem witnessMaskRepresents : RepresentsSuite witnessSuite five := by
  intro r
  have eq : (∃ w ∈ five, cubeRow w = r) ↔ r = 8 ∨ r = 2 ∨ r = 6 ∨ r = 13 ∨ r = 11 := by
    simp [five, cubeRow, world, eq_comm]
  rw [eq]
  by_cases hr : r < 16
  · have he : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have p : 2^16 ≤ 2^r := Nat.pow_le_pow_of_le_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (show witnessSuite < 2^r from Nat.lt_of_lt_of_le (by decide) p)]
    simp
    omega

/-- This is an extensional encoding, not a count of syntactic edits.
    An entry is exactly a missed inequivalent mixed behavior. -/
theorem missedFunctionsReflect (a : Nat) :
    a ∈ missedFunctions ↔ a < 65536 ∧
      ∃ f, Rival ref f ∧ realizesOnCube a f ∧
        (∀ w ∈ five, ev ref w = f w) ∧ ∃ w, ev ref w ≠ f w := by
  let y := (tables .reference true).head!
  let t := normalizedFork true
  have ht := normalizedForkCube true
  have hb : y < 65536 := (canonicalRefRealizes true).1
  have yR : realizesOnCube y (ev t) := normalizedRefHead true
  have yW (w : W) := cubeRealizesWorld (cubeRefChoice t ht) ht yR w
  have rep := witnessMaskRepresents
  change a ∈ (tables .mixed true).filter (fun f => f != y && ((f ^^^ y) &&& witnessSuite == 0)) ↔
    a < 65536 ∧ ∃ f, Rival t f ∧ realizesOnCube a f ∧
      (∀ w ∈ five, ev t w = f w) ∧ ∃ w, ev t w ≠ f w
  rw [List.mem_filter]
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨mem, neq, z⟩
    have table : a ∈ cubeTables .mixed t := mem
    have ab := cubeMaskBound .mixed t ht table
    obtain ⟨f, cf, bits⟩ := cubeTablesSound .mixed t ht table
    have fW (w : W) := cubeRealizesWorld cf ht bits w
    have matchRows := (maskDisagreementZero rep).mp z
    refine ⟨ab, f, choiceMixed cf, bits, ?_, ?_⟩
    · intro w hw
      exact (yW w).symm.trans ((matchRows w hw).symm.trans (fW w))
    · apply Classical.byContradiction
      intro nh
      apply neq
      apply boundedMaskEq ab hb
      intro i hi
      rw [bits i hi, yR i hi]
      exact (Classical.byContradiction fun e => nh ⟨cubeWorld i, e⟩ : ev t (cubeWorld i) = f (cubeWorld i)).symm
  · rintro ⟨ab, f, fr, bits, agree, w, different⟩
    have cf := mixedChoice fr ht
    obtain ⟨a', aMem, aBits⟩ := cubeTablesComplete cf ht
    have eq := cubeMaskUnique ab (cubeMaskBound .mixed t ht aMem) bits aBits
    subst a'
    have fW (x : W) := cubeRealizesWorld cf ht bits x
    refine ⟨aMem, ?_, (maskDisagreementZero rep).mpr ?_⟩
    · intro he
      apply different
      rw [← yW w, ← fW w, he]
    · intro x hx
      rw [fW x, yW x]
      exact (agree x hx).symm

theorem exactThreeMissedBehaviors :
    missedFunctions.length = 3 ∧
      ∀ a, a ∈ missedFunctions ↔ a < 65536 ∧
        ∃ f, Rival ref f ∧ realizesOnCube a f ∧
          (∀ w ∈ five, ev ref w = f w) ∧ ∃ w, ev ref w ≠ f w :=
  ⟨fourCubeMissesExactlyThree, missedFunctionsReflect⟩

#print axioms E58.witnessMaskRepresents
#print axioms E58.missedFunctionsReflect
#print axioms E58.exactThreeMissedBehaviors
end E58

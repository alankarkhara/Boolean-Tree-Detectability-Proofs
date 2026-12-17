import Gap
namespace E58
open T

def signedMissRef := node true (lit 0 true) (lit 1 true)
def signedMissSuite : List W :=
  [world true true false false, world true false false false, world false false false false]
def leftStuck (w : W) := g true true (ev (lit 1 true) w)
theorem leftStuckRival : Stuck signedMissRef leftStuck := by
  change Stuck signedMissRef (fun w => g true true (ev (lit 1 true) w))
  exact .join true (.cut _ true) (.leaf 1 true)

theorem exampleSignedMissesStuck :
    (∀ w ∈ signedMissSuite, ev signedMissRef w = leftStuck w) ∧
      ev signedMissRef (world false true false false) ≠ leftStuck (world false true false false) := by
  constructor
  · intro w hw
    simp only [signedMissSuite, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> rfl
  · decide

def stuckMissSuite : List W :=
  [world true false true false, world false true false true,
   world false false true false, world false true false false]
def signedAlt : T := node false (node true (lit 0 true) (lit 1 false))
  (node true (lit 2 false) (lit 3 true))
theorem signedAltRival : Same ref signedAlt :=
  .join true false (.join false true (.leaf _ _ _) (.leaf _ _ _))
    (.join false true (.leaf _ _ _) (.leaf _ _ _))
theorem exampleStuckMissesSigned :
    (∀ w ∈ stuckMissSuite, ev ref w = ev signedAlt w) ∧
      ev ref (world true false false false) ≠ ev signedAlt (world true false false false) := by
  constructor
  · intro w hw
    simp only [stuckMissSuite, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> rfl
  · decide

theorem sclGuardDisagreements :
    (ev ref (world true false true false) = true ∧ alt (world true false true false) = false) ∧
    (ev ref (world false true false false) = false ∧ alt (world false true false false) = true) ∧
    (world true false true false ∈ stuckMissSuite) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, List.mem_cons_self _ _⟩

theorem signedMissSuiteValid : valid signedMissRef signedMissSuite := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro u hu h w
    have p := h (world true true false false) (by simp [signedMissSuite])
    have q := h (world true false false false) (by simp [signedMissSuite])
    have r := h (world false false false false) (by simp [signedMissSuite])
    cases hu with
    | join _ b hl hr =>
      cases hl with
      | leaf _ _ e =>
        cases hr with
        | leaf _ _ f =>
          cases b <;> cases e <;> cases f <;>
            simp [signedMissRef, ev, g, world] at p q r ⊢

theorem stuckMissSuiteValid : ∀ f, Stuck ref f →
    (∀ w ∈ stuckMissSuite, ev ref w = f w) → ∀ w, ev ref w = f w := by
  intro f a h w
  have t1 := h (world true false true false) (by simp [stuckMissSuite])
  have t2 := h (world false true false true) (by simp [stuckMissSuite])
  have t3 := h (world false false true false) (by simp [stuckMissSuite])
  have t4 := h (world false true false false) (by simp [stuckMissSuite])
  cases a with
  | cut _ z => exact False.elim (Bool.false_ne_true (t3.trans t1.symm))
  | @join _ _ u v _ l r =>
    have a1 := pairTrue _ _ t1.symm
    have a2 := pairTrue _ _ t2.symm
    have L := orRestricted l (world true false true false) (world false true false true)
      rfl rfl rfl rfl a1.1 a2.1
    have R := orRestricted r (world true false true false) (world false true false true)
      rfl rfl rfl rfl a1.2 a2.2
    rcases L with L|L <;> rcases R with R|R <;>
      simp [L,R,ev,ref,world,g] at t3 t4 ⊢

def anchoredFour : List W :=
  [world true false true false, world false true false true,
   world false false true false, world true false false false]

theorem mixedOrFromThree {i j : Nat} {u : W → Bool}
    (r : Rival (node false (lit i true) (lit j true)) u)
    (x y z : W) (xi : x i = true) (xj : x j = false)
    (yi : y i = false) (yj : y j = true)
    (zi : z i = false) (zj : z j = false)
    (px : u x = true) (py : u y = true) (pz : u z = false) :
    ∀ w, u w = (w i || w j) := by
  intro w
  cases r with
  | const _ k => cases k <;> simp_all
  | join _ c a b =>
    cases a with
    | leaf _ _ e =>
      cases b with
      | leaf _ _ f =>
        cases c <;> cases e <;> cases f <;>
          simp_all [ev, g, Bool.and_comm, Bool.or_comm]
      | const _ k => cases c <;> cases e <;> cases k <;> simp_all [ev, g]
    | const _ k =>
      cases b with
      | leaf _ _ f => cases c <;> cases f <;> cases k <;> simp_all [ev, g]
      | const _ t => cases c <;> cases k <;> cases t <;> simp_all [g]

theorem anchoredFourRobust : robust ref anchoredFour := by
  refine ⟨by decide, by decide, ?_⟩
  intro f a h w
  have t1 := h (world true false true false) (by simp [anchoredFour])
  have t2 := h (world false true false true) (by simp [anchoredFour])
  have t3 := h (world false false true false) (by simp [anchoredFour])
  have t4 := h (world true false false false) (by simp [anchoredFour])
  cases a with
  | const _ z => exact False.elim (Bool.false_ne_true (t3.trans t1.symm))
  | @join _ _ u v _ c l r =>
    let x := world true false true false
    let y := world false true false true
    let z := world false false true false
    let q := world true false false false
    change true = g c (u x) (v x) at t1
    change true = g c (u y) (v y) at t2
    change false = g c (u z) (v z) at t3
    change false = g c (u q) (v q) at t4
    have vx : v z = v x := loc r z x (by
      intro i hi; simp [uses] at hi; rcases hi with rfl | rfl <;> rfl)
    have ux : u q = u x := loc l q x (by
      intro i hi; simp [uses] at hi; rcases hi with rfl | rfl <;> rfl)
    rw [vx] at t3
    rw [ux] at t4
    have cg : c = true := by
      cases c
      · exfalso
        revert t1 t3 t4
        cases u x <;> cases v x <;> cases u z <;> cases v q <;> simp [g]
      · rfl
    subst c
    have p1 := pairTrue _ _ t1.symm
    have p2 := pairTrue _ _ t2.symm
    have p3 : u z = false := by simpa [g, p1.2] using t3.symm
    have p4 : v q = false := by simpa [g, p1.1] using t4.symm
    have L := mixedOrFromThree l x y z rfl rfl rfl rfl rfl rfl p1.1 p2.1 p3
    have R := mixedOrFromThree r x y q rfl rfl rfl rfl rfl rfl p1.2 p2.2 p4
    simp [ev, ref, L, R, g]

theorem fiveAltDisagreement (w : W) :
    ev ref w ≠ alt w ↔
      (w 0, w 1, w 2, w 3) ∈
        [(false,false,true,true), (false,true,false,false),
         (true,false,false,true), (true,false,true,false), (true,true,false,false)] := by
  cases a : w 0 <;> cases b : w 1 <;> cases c : w 2 <;> cases d : w 3 <;>
    simp [ev, ref, alt, g, a, b, c, d]

#print axioms E58.anchoredFourRobust
#print axioms E58.fiveAltDisagreement
#print axioms E58.signedMissSuiteValid
#print axioms E58.stuckMissSuiteValid
#print axioms E58.leftStuckRival
#print axioms E58.exampleSignedMissesStuck
#print axioms E58.signedAltRival
#print axioms E58.exampleStuckMissesSigned
#print axioms E58.sclGuardDisagreements
end E58

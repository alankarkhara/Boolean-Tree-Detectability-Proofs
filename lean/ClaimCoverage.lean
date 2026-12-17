import Finite
namespace E58
open T

/-- Separate fault families, without quotienting truth functions. -/
def Separate (t : T) (f : W → Bool) : Prop :=
  (∃ u, Same t u ∧ f = ev u) ∨ Stuck t f

def HitsDifference (t : T) (D : W → Prop) (f : W → Bool) : Prop :=
  ∃ w, D w ∧ f w ≠ ev t w

theorem passIffHits (t : T) (D : W → Prop) :
    Pass t D ↔ ∀ f, Separate t f → (∃ w, f w ≠ ev t w) → HitsDifference t D f := by
  constructor
  · intro p f hf hd
    apply Classical.byContradiction
    intro nh
    obtain ⟨w, hw⟩ := hd
    apply hw
    apply p f hf
    intro x hx
    exact Classical.byContradiction (fun h => nh ⟨x, hx, h⟩)
  · intro p f hf he w
    apply Classical.byContradiction
    intro hn
    obtain ⟨x, hx, hd⟩ := p f hf ⟨w, hn⟩
    exact hd (he x hx)

/-- Lemma 5. The two output classes are already disagreement sets
    of the root constant cuts. The quantifier here is over predicates. -/
theorem hittingCriterion (t : T) :
    Safe t ↔ ∀ f, Rival t f → (∃ w, f w ≠ ev t w) →
      ∃ u, Separate t u ∧ (∃ w, u w ≠ ev t w) ∧
        (∀ w, u w ≠ ev t w → f w ≠ ev t w) := by
  constructor
  · intro safe f hf hd
    apply Classical.byContradiction
    intro nh
    have hpass : Pass t (fun w => f w = ev t w) := by
      apply (passIffHits _ _).mpr
      intro u hu ud
      apply Classical.byContradiction
      intro hmiss
      apply nh
      refine ⟨u, hu, ud, ?_⟩
      intro w hw eq
      exact hmiss ⟨w, eq, hw⟩
    obtain ⟨w, hw⟩ := hd
    exact hw (safe _ hpass f hf (fun _ h => h) w)
  · intro hc D hp f hf agree w
    apply Classical.byContradiction
    intro hw
    obtain ⟨u, hu, ud, inc⟩ := hc f hf ⟨w, hw⟩
    obtain ⟨v, hv, diff⟩ := (passIffHits _ _).mp hp u hu ud
    exact inc v diff (agree v hv)

theorem finiteHittingCriterion (t : T) (h : free t) :
    reuse t ↔ ∀ f, Rival t f → (∃ w, f w ≠ ev t w) →
      ∃ u, Separate t u ∧ (∃ w, u w ≠ ev t w) ∧
        (∀ w, u w ≠ ev t w → f w ≠ ev t w) := by
  rw [bridge t h, hittingCriterion]

/-- Both output classes used in Lemma 5 are represented by stuck-at rivals. -/
theorem outputRequirement (t : T) (h : free t) (z : Bool) :
    ∃ u, Separate t u ∧ (∃ w, u w ≠ ev t w) ∧
      (∀ w, u w ≠ ev t w ↔ ev t w = z) := by
  obtain ⟨w, hw⟩ := both h z
  refine ⟨fun _ => !z, Or.inr (.cut t (!z)), ⟨w, ?_⟩, ?_⟩
  · rw [hw]
    cases z <;> simp
  · intro x
    cases z <;> cases ev t x <;> simp

/-- One postorder traversal. Gate-presence flags are false at a leaf. -/
structure Scan where
  hasAnd : Bool
  hasOr : Bool
  fork : Bool

def scan : T → Scan
  | lit _ _ => ⟨false, false, false⟩
  | node b l r =>
    let L := scan l
    let R := scan r
    ⟨b || L.hasAnd || R.hasAnd, !b || L.hasOr || R.hasOr,
      L.fork || R.fork || (if b then L.hasOr && R.hasOr else L.hasAnd && R.hasAnd)⟩

theorem scanUniform (t : T) :
    (scan t).hasOr = false ↔ uniform true t := by
  induction t with
  | lit => simp [scan, uniform]
  | node b l r il ir =>
    cases b <;> simp [scan, uniform, il, ir, and_assoc]

theorem scanUniformDual (t : T) :
    (scan t).hasAnd = false ↔ uniform false t := by
  induction t with
  | lit => simp [scan, uniform]
  | node b l r il ir =>
    cases b <;> simp [scan, uniform, il, ir, and_assoc]

theorem scanCorrect (t : T) :
    (scan t).fork = false ↔ linearTree t := by
  induction t with
  | lit => simp [scan, linearTree]
  | node b l r il ir =>
    have or3False (a b c : Bool) :
        (a || b || c) = false ↔ a = false ∧ b = false ∧ c = false := by
      cases a <;> cases b <;> cases c <;> decide
    have andFalse (a b : Bool) : (a && b) = false ↔ a = false ∨ b = false := by
      cases a <;> cases b <;> decide
    cases b
    · change (((scan l).fork || (scan r).fork) ||
          ((scan l).hasAnd && (scan r).hasAnd)) = false ↔
          linearTree l ∧ linearTree r ∧ (uniform false l ∨ uniform false r)
      rw [or3False, andFalse, il, ir, scanUniformDual, scanUniformDual]
    · change (((scan l).fork || (scan r).fork) ||
          ((scan l).hasOr && (scan r).hasOr)) = false ↔
          linearTree l ∧ linearTree r ∧ (uniform true l ∨ uniform true r)
      rw [or3False, andFalse, il, ir, scanUniform, scanUniform]

theorem scanDecidesReuse (t : T) (h : free t) :
    (scan t).fork = false ↔ reuse t :=
  (scanCorrect t).trans (theoremSeven t h).1.symm

def visitCount : T → Nat
  | lit _ _ => 1
  | node _ l r => 1 + visitCount l + visitCount r

def height : T → Nat
  | lit _ _ => 1
  | node _ l r => 1 + max (height l) (height r)

def scanCost : T → Scan × Nat × Nat
  | lit _ _ => (⟨false, false, false⟩, 1, 1)
  | node b l r =>
    let L := scanCost l
    let R := scanCost r
    (⟨b || L.1.hasAnd || R.1.hasAnd, !b || L.1.hasOr || R.1.hasOr,
      L.1.fork || R.1.fork ||
        (if b then L.1.hasOr && R.1.hasOr else L.1.hasAnd && R.1.hasAnd)⟩,
      1 + L.2.1 + R.2.1, 1 + max L.2.2 R.2.2)

theorem scanCostExact (t : T) : scanCost t = (scan t, visitCount t, height t) := by
  induction t with
  | lit => rfl
  | node b l r il ir => simp [scanCost, scan, visitCount, height, il, ir]

/-- Exactly 2n-1 visited nodes; the other counter is active recursion depth,
    not a measured bound on an external compiler or physical memory. -/
theorem scanLinearVisits (t : T) : visitCount t + 1 = 2 * leaves t := by
  induction t with
  | lit => rfl
  | node b l r il ir => simp only [visitCount, leaves]; omega

theorem signedLabelMinimum (t : T) (h : free t) (s : List W)
    (hs : valid t s) (b : Bool) : need t b ≤ n s t b := by
  have k := lower t s (fun u hu eq => unique hu h (hs.2.2 u hu eq)) b
  have p : 0 < n s t b := by cases b; exact hs.2.1; exact hs.1
  omega

theorem mixedLabelMinimum (t : T) (h : free t) (s : List W)
    (hs : robust t s) (b : Bool) : need t b ≤ n s t b :=
  signedLabelMinimum t h s ⟨hs.1, hs.2.1, fun _ hu => hs.2.2 _ (embed hu)⟩ b

theorem oneSuiteAttainsBoth (t : T) (h : free t) :
    ∃ s, valid t s ∧ robust t s ∧ s.length = need t true + need t false ∧
      s.length ≤ leaves t + 1 := by
  obtain ⟨s, m, len⟩ := (mixedOptimal t h).1
  exact ⟨s, ⟨m.1, m.2.1, fun u hu => m.2.2 _ (embed hu)⟩, m, len,
    len.symm ▸ (forkCount t).1⟩

#print axioms E58.signedLabelMinimum
#print axioms E58.mixedLabelMinimum
#print axioms E58.oneSuiteAttainsBoth
#print axioms E58.hittingCriterion
#print axioms E58.finiteHittingCriterion
#print axioms E58.outputRequirement
#print axioms E58.scanDecidesReuse
#print axioms E58.scanCostExact
#print axioms E58.scanLinearVisits
end E58

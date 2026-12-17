import Finite
namespace E58.Fused
open T

structure Scan where
  positive : Nat
  negative : Nat
  seenAnd : Bool
  seenOr : Bool
  fork : Bool
  visits : Nat
  depth : Nat

def scan : T → Scan
  | lit _ _ => ⟨1, 1, false, false, false, 1, 1⟩
  | node b l r =>
    let a := scan l
    let c := scan r
    ⟨if b then max a.positive c.positive else a.positive + c.positive,
     if b then a.negative + c.negative else max a.negative c.negative,
     b || a.seenAnd || c.seenAnd, (!b) || a.seenOr || c.seenOr,
     a.fork || c.fork || (if b then a.seenOr && c.seenOr else a.seenAnd && c.seenAnd),
     a.visits + c.visits + 1, max a.depth c.depth + 1⟩

theorem scanCounts (t : T) :
    (scan t).positive = need t true ∧ (scan t).negative = need t false := by
  induction t with
  | lit => simp [scan, need]
  | node b l r hl hr =>
    cases b <;> simp [scan, need, hl.1, hl.2, hr.1, hr.2]

theorem scanCountBound (t : T) :
    (scan t).positive + (scan t).negative ≤ leaves t + 1 := by
  rw [(scanCounts t).1, (scanCounts t).2]
  exact (forkCount t).1

theorem scanVisits (t : T) : (scan t).visits + 1 = 2 * leaves t := by
  induction t with
  | lit => rfl
  | node b l r hl hr =>
    simp only [scan, leaves]
    omega

def structuralHeight : T → Nat
  | lit _ _ => 1
  | node _ l r => max (structuralHeight l) (structuralHeight r) + 1

theorem scanStackDepth (t : T) : (scan t).depth = structuralHeight t := by
  induction t with
  | lit => rfl
  | node b l r hl hr => simp [scan, structuralHeight, hl, hr]

theorem flagsCorrect (t : T) :
    ((scan t).seenAnd = false ↔ uniform false t) ∧
    ((scan t).seenOr = false ↔ uniform true t) ∧
    ((scan t).fork = false ↔ linearTree t) := by
  induction t with
  | lit => simp [scan, uniform, linearTree]
  | node b l r hl hr =>
    cases b <;> simp [scan, uniform, linearTree, ← hl.1, ← hl.2, ← hl.2.2, ← hr.1, ← hr.2, ← hr.2.2,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff] 
    · cases (scan l).fork <;> cases (scan r).fork <;> cases (scan l).seenAnd <;> cases (scan r).seenAnd <;> simp
    · cases (scan l).fork <;> cases (scan r).fork <;> cases (scan l).seenOr <;> cases (scan r).seenOr <;> simp

-- An explicit row-major matrix: count bits in equal-width Boolean rows.
def matrixBits : List (List Bool) → Nat
  | [] => 0
  | r :: rs => r.length + matrixBits rs

theorem matrixWidth (rows : List (List Bool)) (width : Nat)
    (h : ∀ row ∈ rows, row.length = width) :
    matrixBits rows = width * rows.length := by
  induction rows with
  | nil => simp [matrixBits]
  | cons r rs ih =>
    rw [matrixBits, h r (by simp), ih (fun row hr => h row (by simp [hr])),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem optimalMatrixBits (t : T) (rows : List (List Bool))
    (hm : ∀ row ∈ rows, row.length = leaves t)
    (hn : rows.length = need t true + need t false) :
    matrixBits rows = leaves t * (need t true + need t false) := by
  rw [matrixWidth rows (leaves t) hm, hn]

#print axioms scanCounts
#print axioms scanCountBound
#print axioms scanVisits
#print axioms scanStackDepth
#print axioms flagsCorrect
#print axioms optimalMatrixBits
end E58.Fused

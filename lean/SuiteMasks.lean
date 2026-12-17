import FourCube
import CubeBits
namespace E58
open FourCube

theorem powBit (m i : Nat) : (2^m : Nat).testBit i = decide (i = m) := by
  have h : (2^m : Nat) = 2^m * 1 := (Nat.mul_one _).symm
  rw [h, Nat.testBit_mul_pow_two]
  by_cases ei : i = m
  · subst i; simp
  by_cases lt : i < m
  · simp [ei, Nat.not_le_of_gt lt]
  have lb : 0 < i-m := by omega
  simp [ei, Nat.testBit_lt_two_pow (show 1 < 2^(i-m) by cases j : i-m with
    | zero => omega
    | succ n => rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega)]

theorem suitesZero (k : Nat) (ls : List Nat) : 0 ∈ suites k ls := by
  induction ls generalizing k with
  | nil => cases k <;> simp [suites]
  | cons a ls ih =>
    cases k with
    | zero => simp [suites]
    | succ k => exact memApp.mpr (Or.inl (ih _))

theorem filterSmaller (m : Nat) (rs : List Nat) :
    (rs.filter (fun r => decide (r < m))).length ≤ rs.length ∧
      (m ∈ rs → (rs.filter (fun r => decide (r < m))).length < rs.length) := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    by_cases h : a < m
    · have neq : m ≠ a := by omega
      simp [List.filter_cons, h, neq]
      exact ⟨ih.1, fun hm => by have hh := ih.2 hm; omega⟩
    · simp [List.filter_cons, h]
      omega

/-- The enumerator includes the mask of any list of at most k bounded rows.
    Repeated rows are collapsed rather than counted as separate bits. -/
theorem suiteMaskExists (m k : Nat) (rs : List Nat)
    (bound : ∀ r ∈ rs, r < m) (len : rs.length ≤ k) :
    ∃ d ∈ suites k (powers m), d < 2^m ∧
      ∀ r, d.testBit r = true ↔ r ∈ rs := by
  induction m generalizing k rs with
  | zero =>
    have eq : rs = [] := by
      cases rs with
      | nil => rfl
      | cons a rs => exact False.elim (Nat.not_lt_zero a (bound a (by simp)))
    subst rs
    exact ⟨0, suitesZero _ _, by decide, by simp⟩
  | succ m ih =>
    let rest := rs.filter (fun r => decide (r < m))
    have small : ∀ r ∈ rest, r < m := by
      intro r hr
      exact of_decide_eq_true (List.mem_filter.mp hr).2
    have p := filterSmaller m rs
    by_cases has : m ∈ rs
    · cases k with
      | zero =>
        have l := p.2 has
        omega
      | succ k =>
        obtain ⟨d, dm, db, de⟩ := ih k rest small (by
          have l := p.2 has
          change rest.length < rs.length at l
          omega)
        refine ⟨2^m+d, ?_, ?_, ?_⟩
        · apply memApp.mpr
          exact Or.inr (List.mem_map_of_mem (Nat.add (2^m)) dm)
        · rw [Nat.pow_succ]; omega
        · intro r
          have orEq : 2^m+d = 2^m ||| d := by
            simpa only [Nat.mul_one] using Nat.mul_add_lt_is_or db 1
          rw [orEq, Nat.testBit_or, powBit]
          simp only [Bool.or_eq_true, decide_eq_true_eq, de, rest, List.mem_filter]
          constructor
          · intro u
            exact u.elim (fun e => e.symm ▸ has) And.left
          · intro u
            by_cases e : r = m
            · exact Or.inl e
            · exact Or.inr ⟨u, by have b := bound r u; omega⟩
    · have all : ∀ r ∈ rs, r < m := by
        intro r hr
        have b := bound r hr
        have neq : r ≠ m := fun e => has (e ▸ hr)
        omega
      cases k with
      | zero =>
        have e : rs = [] := List.length_eq_zero.mp (by omega)
        subst rs
        exact ⟨0, suitesZero _ _, Nat.two_pow_pos _, by simp⟩
      | succ k =>
        obtain ⟨d, dm, db, de⟩ := ih (k+1) rs all len
        exact ⟨d, memApp.mpr (Or.inl dm), by rw [Nat.pow_succ]; omega, de⟩

theorem rowMaskExists (s : List W) (h : s.length ≤ 4) :
    ∃ d ∈ smallSuites, d < 65536 ∧
      ∀ r, d.testBit r = true ↔ ∃ w ∈ s, cubeRow w = r := by
  obtain ⟨d, dm, hb, eq⟩ := suiteMaskExists 16 4 (s.map cubeRow)
    (fun r hr => by obtain ⟨w, _, e⟩ := List.mem_map.mp hr; rw [←e]; exact cubeRowLt w)
    (by simpa using h)
  exact ⟨d, dm, hb, fun r => (eq r).trans List.mem_map⟩

#print axioms E58.suiteMaskExists
#print axioms E58.rowMaskExists
end E58

namespace E58
open FourCube
theorem zeroIffBits (x : Nat) : x = 0 ↔ ∀ i, x.testBit i = false := by
  constructor
  · intro h i; simp [h]
  · intro h; apply Nat.eq_of_testBit_eq; intro i; simpa using h i

theorem boundedMaskEq {x y : Nat} (hx : x < 65536) (hy : y < 65536)
    (h : ∀ i, i < 16 → x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · exact h i hi
  · have pow : 2^16 ≤ (2 : Nat)^i := Nat.pow_le_pow_of_le_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (show x < 2^i by omega),
        Nat.testBit_lt_two_pow (show y < 2^i by omega)]

def RepresentsSuite (d : Nat) (s : List W) : Prop :=
  ∀ r, d.testBit r = true ↔ ∃ w ∈ s, cubeRow w = r

theorem maskDisagreementZero {d y f : Nat} {s : List W} (h : RepresentsSuite d s) :
    (f ^^^ y) &&& d = 0 ↔
      ∀ w ∈ s, f.testBit (cubeRow w) = y.testBit (cubeRow w) := by
  rw [zeroIffBits]
  constructor
  · intro z w hw
    have q := z (cubeRow w)
    rw [Nat.testBit_and, Nat.testBit_xor, (h _).mpr ⟨w, hw, rfl⟩] at q
    cases e : f.testBit (cubeRow w) <;> cases e' : y.testBit (cubeRow w) <;> simp [e,e',Bool.xor] at q ⊢
  · intro eq i
    rw [Nat.testBit_and, Nat.testBit_xor]
    cases he : d.testBit i
    · simp
    · obtain ⟨w, hw, rfl⟩ := (h _).mp he
      rw [eq w hw]
      cases y.testBit (cubeRow w) <;> rfl

theorem maskSeenZero {d x : Nat} {s : List W} (h : RepresentsSuite d s) :
    d &&& x = 0 ↔ ∀ w ∈ s, x.testBit (cubeRow w) = false := by
  rw [zeroIffBits]
  constructor
  · intro z w hw
    simpa [(h _).mpr ⟨w, hw, rfl⟩] using z (cubeRow w)
  · intro eq i
    rw [Nat.testBit_and]
    cases he : d.testBit i
    · simp
    · obtain ⟨w, hw, rfl⟩ := (h _).mp he
      simp [eq w hw]

theorem maskSeen {d x : Nat} {s : List W} (h : RepresentsSuite d s) :
    d &&& x ≠ 0 ↔ ∃ w ∈ s, x.testBit (cubeRow w) = true := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro nh
    apply a
    apply (maskSeenZero h).mpr
    intro w hw
    cases eq : x.testBit (cubeRow w)
    · rfl
    · exact False.elim (nh ⟨w, hw, eq⟩)
  · rintro ⟨w, hw, eq⟩ hzero
    have e := (maskSeenZero h).mp hzero w hw
    rw [eq] at e
    contradiction

#print axioms E58.maskDisagreementZero
#print axioms E58.maskSeen
end E58

import Upper
namespace E58
open T

-- Coordinate 0 is y. Coordinates 1,...,k+1 are the x's.
def repeatConj : Nat → Bool → (Nat → Bool) → T
 | 0, clash, a => node true (lit 1 (a 1)) (lit 1 (if clash then !(a 1) else a 1))
 | k+1, clash, a => node true (repeatConj k clash a) (lit (k+2) (a (k+2)))

def zeroSigns : W := fun _ => true
def repeatRef (k : Nat) : T := node false (lit 0 true) (repeatConj k true zeroSigns)
def repeatRival (k : Nat) (a : W) : T := node false (lit 0 true) (repeatConj k false a)
def agrees (m : Nat) (w a : W) := ∀ i, 0 < i → i ≤ m → w i = a i

theorem repeatSameConj (k : Nat) (a : W) :
    Same (repeatConj k true zeroSigns) (repeatConj k false a) := by
  induction k with
  | zero => exact .join true true (.leaf ..) (.leaf ..)
  | succ k ih => exact .join true true ih (.leaf ..)

theorem repeatSame (k : Nat) (a : W) : Same (repeatRef k) (repeatRival k a) :=
  .join false false (.leaf ..) (repeatSameConj k a)

theorem repeatContradiction (k : Nat) (w : W) :
    ev (repeatConj k true zeroSigns) w = false := by
  induction k with
  | zero => cases h : w 1 <;> simp [repeatConj,zeroSigns,ev,g,h]
  | succ k ih => simp [repeatConj,ev,g,ih]

theorem repeatReference (k : Nat) (w : W) : ev (repeatRef k) w = w 0 := by
  simp only [repeatRef,ev,repeatContradiction,g]
  cases h : w 0 <;> simp [h]

theorem repeatConjEval (k : Nat) (a w : W) :
    ev (repeatConj k false a) w = true ↔ agrees (k+1) w a := by
  induction k with
  | zero =>
    simp only [repeatConj, if_false, ev, g, if_true, Bool.and_self, beq_iff_eq]
    constructor
    · intro h i hi hj
      have e : i = 1 := by omega
      exact e.symm ▸ h
    · intro h
      exact h 1 (by omega) (by omega)
  | succ k ih =>
    simp only [repeatConj,ev,g,if_true,Bool.and_eq_true,ih,beq_iff_eq]
    constructor
    · rintro ⟨h,j⟩ i hi hj
      by_cases hk : i ≤ k+1
      · exact h i hi hk
      · have e : i = k+2 := by omega
        exact e.symm ▸ j
    · intro h
      exact ⟨fun i hi hk => h i hi (by omega), h (k+2) (by omega) (by omega)⟩

theorem repeatDiff (k : Nat) (a w : W) :
    ev (repeatRef k) w ≠ ev (repeatRival k a) w ↔
      w 0 = false ∧ agrees (k+1) w a := by
  rw [repeatReference]
  simp only [repeatRival,ev,g,if_false]
  cases h : w 0 <;> simp [h,repeatConjEval]

def patch (w : W) (i : Nat) (b : Bool) : W := fun j => if j = i then b else w j

theorem splitLength {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [List.filter,e] <;> omega

-- Coverage of every assignment to the first m positive coordinates
-- costs 2^m rows. Splits charge disjoint sublists; duplicates cannot help.
theorem cubeLower (m : Nat) (s : List W)
    (h : ∀ a : W, ∃ w ∈ s, agrees m w a) : 2^m ≤ s.length := by
  induction m generalizing s with
  | zero =>
    obtain ⟨w,hw,_⟩ := h zeroSigns
    cases s with
    | nil => simp at hw
    | cons => simp
  | succ m ih =>
    have cover (b : Bool) :
        ∀ a : W, ∃ w ∈ s.filter (fun x => x (m+1) == b), agrees m w a := by
      intro a
      obtain ⟨w,hw,ha⟩ := h (patch a (m+1) b)
      have hb := ha (m+1) (by omega) (by omega)
      refine ⟨w, List.mem_filter.mpr ⟨hw, by simpa [patch] using hb⟩, ?_⟩
      intro i hi hk
      have ne : i ≠ m+1 := by omega
      simpa [patch,ne] using ha i hi (by omega)
    have hp := ih _ (cover true)
    have hn := ih _ (cover false)
    have e := splitLength s (fun w => w (m+1))
    have hp' : 2^m ≤ (s.filter (fun w => w (m+1))).length := by simpa using hp
    have hn' : 2^m ≤ (s.filter (fun w => !w (m+1))).length := by simpa using hn
    rw [Nat.pow_succ, Nat.mul_two, ← e]
    exact Nat.add_le_add hp' hn'

theorem repeatedNegativeRows (k : Nat) (s : List W) (h : valid (repeatRef k) s) :
    2^(k+1) ≤ n s (repeatRef k) false := by
  unfold n
  apply cubeLower (k+1)
  intro a
  have hd : ev (repeatRef k) (patch a 0 false) ≠ ev (repeatRival k a) (patch a 0 false) := by
    apply (repeatDiff k a _).2
    refine ⟨by simp [patch], ?_⟩
    intro i hi _
    simp [patch, Nat.ne_of_gt hi]
  have hm : ∃ w ∈ s, ev (repeatRef k) w ≠ ev (repeatRival k a) w := by
    by_cases he : ∃ w ∈ s, ev (repeatRef k) w ≠ ev (repeatRival k a) w
    · exact he
    · exfalso
      apply hd
      apply h.2.2 _ (repeatSame k a)
      intro w hw
      by_cases e : ev (repeatRef k) w = ev (repeatRival k a) w
      · exact e
      · exact False.elim (he ⟨w,hw,e⟩)
  obtain ⟨w,hw,hd'⟩ := hm
  obtain ⟨hz,ha⟩ := (repeatDiff k a w).1 hd'
  exact ⟨w,List.mem_filter.mpr ⟨hw,by simp [repeatReference,hz]⟩,ha⟩

theorem repeatedVariableLower (k : Nat) (s : List W) (h : valid (repeatRef k) s) :
    2^(k+1) + 1 ≤ s.length := by
  have a := repeatedNegativeRows k s h
  have b := h.1
  have e := splitLength s (ev (repeatRef k))
  have p : (s.filter (ev (repeatRef k))).length = n s (repeatRef k) true := by simp [n]
  have q : (s.filter (fun w => !ev (repeatRef k) w)).length = n s (repeatRef k) false := by simp [n]
  omega

#print axioms repeatedVariableLower
end E58

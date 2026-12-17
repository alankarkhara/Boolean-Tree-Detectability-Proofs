import Lower
namespace E58
open T
def leaves : T → Nat
 | lit _ _ => 1
 | node _ l r => leaves l + leaves r
def uniform (z : Bool) : T → Prop
 | lit _ _ => True
 | node b l r => z = b ∧ uniform z l ∧ uniform z r
def linearTree : T → Prop
 | lit _ _ => True
 | node b l r => linearTree l ∧ linearTree r ∧ (uniform b l ∨ uniform b r)
theorem oneCount (z : Bool) (t : T) :
  1 ≤ need t z ∧ (need t z = 1 ↔ uniform z t) := by
 induction t with
 | lit => simp [need, uniform]
 | node b l r hl hr =>
   simp only [need, uniform, ← hl.2, ← hr.2]
   by_cases h : z = b
   · rw [if_pos h, and_iff_right h]
     omega
   · rw [if_neg h]
     exact ⟨by omega, iff_of_false (by omega) (fun e => h e.1)⟩
theorem forkCount (t : T) :
 need t true + need t false ≤ leaves t + 1 ∧
 (need t true + need t false = leaves t + 1 ↔ linearTree t) := by
 induction t with
 | lit => simp [need, leaves, linearTree]
 | node b l r hl hr =>
   have a := oneCount b l
   have c := oneCount b r
   simp only [linearTree, ← hl.2, ← hr.2, ← a.2, ← c.2]
   have p := a.1
   have q := c.1
   cases b <;> simp [need, leaves] <;> omega
#print axioms forkCount
end E58

import Finite
import Init.Data.Nat.Bitwise.Lemmas
namespace E58
open T

def cubeWorld (r : Nat) : W := fun i => if i < 4 then r.testBit (3-i) else false
def cubeRow (w : W) : Nat :=
  (w 0).toNat * 8 + (w 1).toNat * 4 + (w 2).toNat * 2 + (w 3).toNat

theorem cubeRowLt (w : W) : cubeRow w < 16 := by
  unfold cubeRow
  cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide

theorem cubeRowWorld (w : W) (i : Nat) (hi : i < 4) :
    cubeWorld (cubeRow w) i = w i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> unfold cubeWorld cubeRow <;>
  cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide

theorem cubeLeafMask (r i : Nat) (hr : r < 16) (hi : i < 4) :
    ([65280,61680,52428,43690].getD i 0).testBit r = cubeWorld r i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨
      r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    rcases hr' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem cubeGateMask (b : Bool) (x y r : Nat) :
    (if b then x &&& y else x ||| y : Nat).testBit r =
    g b (x.testBit r) (y.testBit r) := by
  cases b <;> simp [g]

theorem cubeNegMask (x r : Nat) (hr : r < 16) :
    (x ^^^ 65535).testBit r = !(x.testBit r) := by
  have h : (65535 : Nat).testBit r = true := by
    change (2^16-1 : Nat).testBit r = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  rw [Nat.testBit_xor, h]
  cases x.testBit r <;> decide

#print axioms cubeRowWorld
#print axioms cubeLeafMask
#print axioms cubeGateMask
#print axioms cubeNegMask
end E58

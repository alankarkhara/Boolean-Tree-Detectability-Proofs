import Lean

/- The normalized four-coordinate cube; coordinate 0 is the most significant
assignment bit. Tables and suites are both truth-table masks. This is an
independent finite calculation; a bridge to arbitrary variable indices, literal
signs, semantic rival completeness and list-to-set quotient is separate. -/
namespace E58.FourCube
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def fullMask : Nat := 65535
def neg (x : Nat) : Nat := x ^^^ fullMask
def gate (b : Bool) (x y : Nat) : Nat := if b then x &&& y else x ||| y
inductive Mode where
  | reference | signed | stuck | mixed

def vars : List Nat := [65280, 61680, 52428, 43690]
def leaf (m : Mode) (x : Nat) : List Nat :=
  match m with
  | .reference => [x]
  | .signed => [x, neg x]
  | .stuck => [x, 0, fullMask]
  | .mixed => [x, neg x, 0, fullMask]

def join (m : Mode) (b : Bool) (xs ys : List Nat) : List Nat :=
  let combine := fun c => (xs.map (fun x => ys.map (fun y => gate c x y))).join
  let cs := match m with
    | .signed | .mixed => combine b ++ combine (!b)
    | _ => combine b
  match m with
  | .stuck | .mixed => (0 :: fullMask :: cs).eraseDups
  | _ => cs.eraseDups

def tables (m : Mode) (b : Bool) : List Nat :=
  join m b
    (join m (!b) (leaf m 65280) (leaf m 61680))
    (join m (!b) (leaf m 52428) (leaf m 43690))

def suites : Nat → List Nat → List Nat
  | _, [] => [0]
  | 0, _ => [0]
  | k+1, x::xs => suites (k+1) xs ++ (suites k xs).map (Nat.add x)

def powers : Nat → List Nat
  | 0 => []
  | i+1 => 2^i :: powers i
def smallSuites : List Nat := suites 4 (powers 16)
def passes (y d : Nat) (rivals : List Nat) : Bool :=
  (d &&& y != 0) && (d &&& neg y != 0) &&
    rivals.all (fun f => f == y || ((f ^^^ y) &&& d != 0))
def failures (b : Bool) : List Nat :=
  let y := (tables .reference b).head!
  let signed := tables .signed b
  let stuck := tables .stuck b
  let mixed := tables .mixed b
  smallSuites.filter (fun d => passes y d signed && passes y d stuck && !(passes y d mixed))

/- Bézout-free kernel reduction. Divide the large proof by polarity. -/
theorem fourCubeSuiteCount : smallSuites.length = 2517 := by decide
theorem fourCubeAndNoSmallGap : failures true = [] := by decide
theorem fourCubeOrNoSmallGap : failures false = [] := by decide

def witnessSuite : Nat := 2^8 + 2^2 + 2^6 + 2^13 + 2^11
def missedFunctions : List Nat :=
  let y := (tables .reference true).head!
  (tables .mixed true).filter (fun f => f != y && ((f ^^^ y) &&& witnessSuite == 0))
theorem fourCubeMissesExactlyThree : missedFunctions.length = 3 := by decide

#print axioms fourCubeAndNoSmallGap
#print axioms fourCubeOrNoSmallGap
#print axioms fourCubeMissesExactlyThree
end E58.FourCube

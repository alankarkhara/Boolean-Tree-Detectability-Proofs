import Mixed
set_option maxHeartbeats 3000000
namespace E58
open T
def ref : T := node true (node false (lit 0 true) (lit 1 true))
                           (node false (lit 2 true) (lit 3 true))
def world (a b c d : Bool) : W
 | 0 => a
 | 1 => b
 | 2 => c
 | _ => d
def five : List W :=
 [world true false false false, world false false true false,
  world false true true false, world true true false true, world true false true true]
def alt (w : W) : Bool := g false (g false false (ev (lit 1 true) w))
   (g true (ev (lit 2 true) w) (ev (lit 3 true) w))
theorem miss : ¬ robust ref five := by
 intro h
 have rival : Rival ref alt := .join true false
   (.join false false (.const _ false) (.leaf 1 true true))
   (.join false true (.leaf 2 true true) (.leaf 3 true true))
 have e := h.2.2 alt rival (by
   intro w hw
   simp only [five,List.mem_cons,List.not_mem_nil,or_false] at hw
   rcases hw with rfl|rfl|rfl|rfl|rfl <;> rfl)
 have f := e (world false false true true)
 exact Bool.false_ne_true f

def fixed (b x y a d : Bool) := g b (a == x) (d == y)
theorem signedTable : ∀ b c d i j k l : Bool,
 (let f := fun x y z w => g b (fixed c i j x y) (fixed d k l z w)
  f true false false false = false →
  f false false true false = false →
  f false true true false = true →
  f true true false true = true →
  f true false true true = true →
  b=true ∧ c=false ∧ d=false ∧ i=true ∧ j=true ∧ k=true ∧ l=true) := by
 intro b c d i j k l
 cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem signedPass : valid ref five := by
 refine ⟨by decide,by decide,?_⟩
 intro u a h w
 cases a with
 | @join _ _ _ _ _ b left right =>
   cases left with
   | @join _ _ _ _ _ c A B =>
    cases right with
    | @join _ _ _ _ _ d C D =>
     cases A with
     | leaf _ _ i =>
      cases B with
      | leaf _ _ j =>
       cases C with
       | leaf _ _ k =>
        cases D with
        | leaf _ _ l =>
         obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := signedTable b c d i j k l
          (h (world true false false false) (by simp [five])).symm
          (h (world false false true false) (by simp [five])).symm
          (h (world false true true false) (by simp [five])).symm
          (h (world true true false true) (by simp [five])).symm
          (h (world true false true true) (by simp [five])).symm
         rfl
inductive Stuck : T → (W → Bool) → Prop
 | leaf (i s) : Stuck (lit i s) (ev (lit i s))
 | cut (t : T) (z : Bool) : Stuck t (fun _ => z)
 | join {l r : T} {u v : W → Bool} (b : Bool) :
   Stuck l u → Stuck r v → Stuck (node b l r) (fun w => g b (u w) (v w))

theorem orRestricted {i j : Nat} {f : W → Bool}
 (a : Stuck (node false (lit i true) (lit j true)) f)
 (x y : W) (_ex : x i = true) (fx : x j = false)
 (ey : y i = false) (_fy : y j = true)
 (p : f x = true) (q : f y = true) :
 (∀ w, f w = true) ∨ (∀ w, f w = (w i || w j)) := by
 cases a with
 | cut _ z => exact Or.inl (fun _ => p)
 | join _ l r =>
   cases l with
   | leaf =>
     cases r with
     | leaf => right; intro w; simp [ev,g]
     | cut _ z => cases z <;> simp_all [ev,g]
   | cut _ z =>
     cases r with
     | leaf => cases z <;> simp_all [ev,g]
     | cut _ u => exact Or.inl (fun _ => p)

theorem pairTrue (x y : Bool) (h : g true x y = true) : x=true ∧ y=true := by cases x <;> cases y <;> simp_all [g]

theorem stuckPass : ∀ f, Stuck ref f → (∀ w ∈ five, ev ref w = f w) →
    ∀ w, ev ref w = f w := by
 intro f a h w
 have t1 := h (world true false false false) (by simp [five])
 have t2 := h (world false false true false) (by simp [five])
 have t3 := h (world false true true false) (by simp [five])
 have t4 := h (world true true false true) (by simp [five])
 have t5 := h (world true false true true) (by simp [five])
 cases a with
 | cut _ z => exact False.elim (Bool.false_ne_true (t1.trans t3.symm))
 | @join _ _ u v _ l r =>
   have a3 := pairTrue _ _ t3.symm
   have a4 := pairTrue _ _ t4.symm
   have a5 := pairTrue _ _ t5.symm
   have L := orRestricted l (world true false true true) (world false true true false)
     rfl rfl rfl rfl a5.1 a3.1
   have R := orRestricted r (world false true true false) (world true true false true)
     rfl rfl rfl rfl a3.2 a4.2
   rcases L with L|L <;> rcases R with R|R <;>
     simp [L,R,ev,ref,world,g] at t1 t2 ⊢
end E58
#print axioms E58.signedPass
#print axioms E58.stuckPass
#print axioms E58.miss

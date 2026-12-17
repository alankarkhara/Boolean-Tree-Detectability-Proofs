import FourCube
import Finite
namespace E58.FourCube
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def suitesExactly : Nat → List Nat → List Nat
  | 0, _ => [0]
  | _+1, [] => []
  | k+1, x::xs => suitesExactly (k+1) xs ++ (suitesExactly k xs).map (Nat.add x)

def modesBoth (y : Nat) (d : Nat) (signed stuck : List Nat) :=
  passes y d signed && passes y d stuck

def minCounts (two : Bool) : Nat × Nat × Nat × Nat :=
  let select := fun m => if two then join m true (leaf m 65280) (leaf m 61680)
                       else tables m true
  let y := (select .reference).head!
  let ss := select .signed
  let ks := select .stuck
  let ms := select .mixed
  let ds := if two then suitesExactly 3 [2^12, 2^8, 2^4, 1]
            else suitesExactly 4 (powers 16)
  ((ds.filter (fun d => passes y d ss)).length,
   (ds.filter (fun d => passes y d ks)).length,
   (ds.filter (fun d => modesBoth y d ss ks)).length,
   (ds.filter (fun d => passes y d ms)).length)

theorem twoInputMinSuiteCounts : minCounts true = (3,1,1,1) := by decide
theorem fourInputMinSuiteCounts : minCounts false = (36,18,4,4) := by decide

#print axioms twoInputMinSuiteCounts
#print axioms fourInputMinSuiteCounts
end E58.FourCube

namespace E58.FourCube

/-- An order-preserving row selection; each occurrence can be selected once. -/
inductive SelectRows : Nat → List Nat → List Nat → Prop
  | done (xs) : SelectRows 0 xs []
  | skip {k x xs ys} : SelectRows (k+1) xs ys → SelectRows (k+1) (x::xs) ys
  | take {k x xs ys} : SelectRows k xs ys → SelectRows (k+1) (x::xs) (x::ys)

theorem selectLength {k xs ys} (h : SelectRows k xs ys) : ys.length = k := by
  induction h with
  | done => rfl
  | skip _ ih => exact ih
  | take _ ih => simp [ih]

theorem maskSelection {k : Nat} {xs : List Nat} {d : Nat} :
    d ∈ suitesExactly k xs ↔ ∃ ys, SelectRows k xs ys ∧ ys.foldr Nat.add 0 = d := by
  induction xs generalizing k d with
  | nil =>
    cases k with
    | zero =>
      constructor
      · intro hd; have e : d = 0 := by simpa [suitesExactly] using hd
        exact ⟨[], .done [], e.symm⟩
      · rintro ⟨ys,h,he⟩
        cases h
        simpa [suitesExactly] using he.symm
    | succ k =>
      constructor
      · intro hd; simp [suitesExactly] at hd
      · rintro ⟨ys,h,_⟩
        cases h
  | cons x xs ih =>
    cases k with
    | zero =>
      constructor
      · intro hd; have e : d = 0 := by simpa [suitesExactly] using hd
        exact ⟨[], .done _, e.symm⟩
      · rintro ⟨ys,h,he⟩
        cases h
        simpa [suitesExactly] using he.symm
    | succ k =>
      constructor
      · intro hd
        change d ∈ suitesExactly (k+1) xs ++ (suitesExactly k xs).map (Nat.add x) at hd
        rcases E58.memApp.mp hd with h | h
        · obtain ⟨ys,hy,eq⟩ := ih.mp h
          exact ⟨ys,.skip hy,eq⟩
        · obtain ⟨d',hd',rfl⟩ := List.mem_map.mp h
          obtain ⟨ys,hy,eq⟩ := ih.mp hd'
          exact ⟨x::ys,.take hy,by simp [eq]⟩
      · rintro ⟨ys,h,rfl⟩
        apply E58.memApp.mpr
        cases h with
        | skip h => exact Or.inl (ih.mpr ⟨_,h,rfl⟩)
        | take h => exact Or.inr (List.mem_map_of_mem (Nat.add x) (ih.mpr ⟨_,h,rfl⟩))

#print axioms maskSelection
end E58.FourCube

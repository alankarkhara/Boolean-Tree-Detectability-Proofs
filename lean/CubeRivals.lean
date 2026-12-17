import CubeBits
import FourCube
namespace E58
open T

private theorem elemNat {a : Nat} {s : List Nat} :
    s.elem a = true ↔ a ∈ s := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = a
    · subst x; simp [List.elem_cons]
    · have h' : a ≠ x := Ne.symm h
      have hx : (a == x) = false := beq_false_of_ne h'
      simp [List.elem_cons,h,h',ih,hx]

private theorem memRev {a : Nat} (s : List Nat) : a ∈ s.reverse ↔ a ∈ s := by
  induction s with
  | nil => simp
  | cons x xs ih => simp [List.reverse_cons, memApp, ih, or_comm]

private theorem loopMem (a : Nat) (s r : List Nat) :
    a ∈ List.eraseDups.loop s r ↔ a ∈ s ∨ a ∈ r := by
  induction s generalizing r with
  | nil => simp [List.eraseDups.loop, memRev]
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    cases h : r.elem x
    · simp only [ih,List.mem_cons]
      constructor
      · rintro (ha|ha)
        · exact .inl (.inr ha)
        · exact ha.elim (fun j => .inl (.inl j)) Or.inr
      · rintro ((ha|ha)|ha)
        · exact .inr (.inl ha)
        · exact .inl ha
        · exact .inr (.inr ha)
    · simp only [ih,List.mem_cons]
      constructor
      · rintro (ha|ha)
        · exact .inl (.inr ha)
        · exact .inr ha
      · rintro ((ha|ha)|ha)
        · subst a
          exact .inr (elemNat.mp h)
        · exact .inl ha
        · exact .inr ha

private theorem eraseMem {a : Nat} {s : List Nat} : a ∈ s.eraseDups ↔ a ∈ s := by
  simp [List.eraseDups, loopMem]

private theorem joinMem {a : Nat} {ss : List (List Nat)} :
    a ∈ ss.join ↔ ∃ s ∈ ss, a ∈ s := by
  induction ss with
  | nil => simp [List.join]
  | cons r rs ih =>
    simp only [List.join, memApp, ih, List.mem_cons]
    constructor
    · rintro (hr|⟨s,hs,ha⟩)
      · exact ⟨r,.inl rfl,hr⟩
      · exact ⟨s,.inr hs,ha⟩
    · rintro ⟨s,(rfl|hs),ha⟩
      · exact .inl ha
      · exact .inr ⟨s,hs,ha⟩

private theorem combineMem {a : Nat} {l r : List Nat} {b : Bool} :
    a ∈ (l.map (fun x => r.map (fun y => FourCube.gate b x y))).join ↔
    ∃ x ∈ l, ∃ y ∈ r, a = FourCube.gate b x y := by
  rw [joinMem]
  constructor
  · rintro ⟨t,ht,ha⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,List.mem_map_of_mem _ hx,List.mem_map_of_mem _ hy⟩

open FourCube

def flipOK : Mode → Bool
 | .reference | .stuck => false
 | .signed | .mixed => true
def cutOK : Mode → Bool
 | .reference | .signed => false
 | .stuck | .mixed => true

inductive CubeChoice (m : Mode) : T → (W → Bool) → Prop
 | same (i : Nat) : CubeChoice m (lit i true) (ev (lit i true))
 | flipped (i : Nat) (h : flipOK m = true) :
   CubeChoice m (lit i true) (ev (lit i false))
 | constant (t : T) (z : Bool) (h : cutOK m = true) :
   CubeChoice m t (fun _ => z)
 | branch {l r : T} {u v : W → Bool} (b c : Bool)
   (h : c = b ∨ flipOK m = true) (hl : CubeChoice m l u) (hr : CubeChoice m r v) :
   CubeChoice m (node b l r) (fun w => g c (u w) (v w))

def cubeTree : T → Prop
 | lit i s => i < 4 ∧ s = true
 | node _ l r => cubeTree l ∧ cubeTree r

def cubeTables (m : Mode) : T → List Nat
 | lit i _ => FourCube.leaf m (FourCube.vars.getD i 0)
 | node b l r => FourCube.join m b (cubeTables m l) (cubeTables m r)

private theorem leafMem (m : Mode) (x a : Nat) :
    a ∈ FourCube.leaf m x ↔ a = x ∨ (flipOK m = true ∧ a = FourCube.neg x) ∨
       (cutOK m = true ∧ (a = 0 ∨ a = fullMask)) := by
  cases m <;> simp [FourCube.leaf, flipOK, cutOK, List.mem_cons, or_assoc]

private theorem existsBool (P : Bool → Prop) :
    (∃ b, P b) ↔ P false ∨ P true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    · exact .inr h
  · intro h
    exact h.elim (fun hf => ⟨false,hf⟩) (fun ht => ⟨true,ht⟩)

private theorem nodeMem (m : Mode) (a : Nat) (b : Bool) (l r : List Nat) :
    a ∈ FourCube.join m b l r ↔
    (cutOK m = true ∧ (a = 0 ∨ a = fullMask)) ∨
    ∃ c, (c = b ∨ flipOK m = true) ∧ ∃ x ∈ l, ∃ y ∈ r, a = FourCube.gate c x y := by
  cases m <;> simp only [FourCube.join, flipOK, cutOK, eraseMem, memApp, List.mem_cons,
    Bool.false_ne_true, false_and, false_or, true_and, or_false, or_true, true_or,
    combineMem, exists_eq_left]
  · cases b <;> simp [existsBool, or_assoc, or_comm, or_left_comm]
  · cases b <;> simp [existsBool, or_assoc, or_comm, or_left_comm]
  · cases b <;> simp [existsBool, or_assoc, or_comm, or_left_comm]

def realizesOnCube (a : Nat) (f : W → Bool) : Prop :=
    ∀ r, r < 16 → a.testBit r = f (cubeWorld r)

private theorem constantBits (a : Nat)
    (h : a = 0 ∨ a = fullMask) : ∃ z : Bool, realizesOnCube a (fun _ => z) := by
  rcases h with rfl|rfl
  · exact ⟨false, by intro r _; simp [Nat.testBit_zero]⟩
  · refine ⟨true, ?_⟩
    intro r hr
    change (2^16-1 : Nat).testBit r = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr

theorem cubeTablesSound (m : Mode) (t : T) (h : cubeTree t) {a : Nat}
    (ha : a ∈ cubeTables m t) : ∃ f, CubeChoice m t f ∧ realizesOnCube a f := by
  induction t generalizing a with
  | lit i s =>
    obtain ⟨hi,rfl⟩ := h
    change a ∈ FourCube.leaf m (FourCube.vars.getD i 0) at ha
    rcases (leafMem _ _ _).mp ha with rfl|⟨hf,rfl⟩|⟨hc,ha⟩
    · refine ⟨_, .same i, ?_⟩
      intro r hr
      rw [show (FourCube.vars.getD i 0).testBit r = _ from cubeLeafMask _ _ hr hi]
      simp [ev]
    · refine ⟨_, .flipped i hf, ?_⟩
      intro r hr
      unfold FourCube.neg
      change (FourCube.vars.getD i 0 ^^^ 65535).testBit r = _
      rw [cubeNegMask _ _ hr, show (FourCube.vars.getD i 0).testBit r = _ from cubeLeafMask _ _ hr hi]
      cases e : cubeWorld r i <;> simp [ev,e]
    · obtain ⟨z,hz⟩ := constantBits _ ha
      exact ⟨_, .constant _ z hc, hz⟩
  | node b l r il ir =>
    change a ∈ FourCube.join m b (cubeTables m l) (cubeTables m r) at ha
    rcases (nodeMem _ _ _ _ _).mp ha with ⟨hc,ha⟩|⟨c,hc,x,hx,y,hy,rfl⟩
    · obtain ⟨z,hz⟩ := constantBits _ ha
      exact ⟨_, .constant _ z hc, hz⟩
    · obtain ⟨f,hf,ef⟩ := il h.1 hx
      obtain ⟨u,hu,eu⟩ := ir h.2 hy
      refine ⟨_, .branch b c hc hf hu, ?_⟩
      intro v hv
      exact (cubeGateMask c x y v).trans (by rw [ef _ hv,eu _ hv])
theorem cubeTablesComplete {m : Mode} {t : T} {f : W → Bool}
    (h : CubeChoice m t f) (ht : cubeTree t) :
    ∃ a ∈ cubeTables m t, realizesOnCube a f := by
  induction h with
  | same i =>
    refine ⟨_,(leafMem _ _ _).mpr (.inl rfl),?_⟩
    intro r hr
    rw [show (FourCube.vars.getD i 0).testBit r = _ from cubeLeafMask _ _ hr ht.1]
    simp [ev]
  | flipped i hf =>
    refine ⟨_,(leafMem _ _ _).mpr (.inr (.inl ⟨hf,rfl⟩)),?_⟩
    intro r hr
    change (FourCube.vars.getD i 0 ^^^ 65535).testBit r = _
    rw [cubeNegMask _ _ hr, show (FourCube.vars.getD i 0).testBit r = _ from cubeLeafMask _ _ hr ht.1]
    cases e : cubeWorld r i <;> simp [ev,e]
  | constant t z hc =>
    let a := if z then fullMask else 0
    have ha : a = 0 ∨ a = fullMask := by cases z <;> simp [a]
    refine ⟨a,?_,?_⟩
    · cases t with
      | lit => exact (leafMem _ _ _).mpr (.inr (.inr ⟨hc,ha⟩))
      | node => exact (nodeMem _ _ _ _ _).mpr (.inl ⟨hc,ha⟩)
    · intro r hr
      cases z
      · simp [a,Nat.testBit_zero]
      · change (2^16-1 : Nat).testBit r = true
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hr
  | branch b c hc _ _ il ir =>
    obtain ⟨a,ha,ea⟩ := il ht.1
    obtain ⟨v,hv,ev⟩ := ir ht.2
    refine ⟨_,(nodeMem _ _ _ _ _).mpr (.inr ⟨c,hc,a,ha,v,hv,rfl⟩),?_⟩
    intro i hi
    exact (cubeGateMask c a v i).trans (by rw [ea _ hi,ev _ hi])

theorem choiceMixed {t : T} {f : W → Bool} (h : CubeChoice .mixed t f) : Rival t f := by
  induction h with
  | same => exact .leaf _ _ _
  | flipped => exact .leaf _ _ _
  | constant => exact .const _ _
  | branch b c _ _ _ il ir => exact .join b c il ir

theorem mixedChoice {t : T} {f : W → Bool} (h : Rival t f) (ht : cubeTree t) :
    CubeChoice .mixed t f := by
  induction h with
  | leaf i s z =>
    obtain ⟨_,rfl⟩ := ht
    cases z
    · exact .flipped _ rfl
    · exact .same _
  | const => exact .constant _ _ rfl
  | join b c _ _ il ir => exact .branch b c (.inr rfl) (il ht.1) (ir ht.2)

theorem choiceStuck {t : T} {f : W → Bool} (h : CubeChoice .stuck t f) : Stuck t f := by
  induction h with
  | same => exact .leaf _ _
  | flipped i hf => cases hf
  | constant => exact .cut _ _
  | branch b c hc _ _ il ir =>
    rcases hc with rfl|hc
    · exact .join _ il ir
    · cases hc

theorem stuckChoice {t : T} {f : W → Bool} (h : Stuck t f) (ht : cubeTree t) :
    CubeChoice .stuck t f := by
  induction h with
  | leaf i s =>
    obtain ⟨_,rfl⟩ := ht
    exact .same _
  | cut => exact .constant _ _ rfl
  | join b _ _ il ir => exact .branch b b (.inl rfl) (il ht.1) (ir ht.2)

theorem choiceSigned {t : T} {f : W → Bool} (h : CubeChoice .signed t f) :
    ∃ u, Same t u ∧ f = ev u := by
  induction h with
  | same => exact ⟨_, .leaf _ _ _, rfl⟩
  | flipped => exact ⟨_, .leaf _ _ _, rfl⟩
  | constant _ _ h => cases h
  | branch b c _ _ _ il ir =>
    obtain ⟨l,hl,rfl⟩ := il
    obtain ⟨r,hr,rfl⟩ := ir
    exact ⟨_, .join b c hl hr, rfl⟩

theorem signedChoice {t u : T} (h : Same t u) (ht : cubeTree t) :
    CubeChoice .signed t (ev u) := by
  induction h with
  | leaf i s z =>
    obtain ⟨_,rfl⟩ := ht
    cases z
    · exact .flipped _ rfl
    · exact .same _
  | join b c _ _ il ir => exact .branch b c (.inr rfl) (il ht.1) (ir ht.2)

private theorem variableMaskBound (i : Nat) (hi : i < 4) :
    FourCube.vars.getD i 0 < 2^16 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem cubeMaskBound (m : Mode) (t : T) (ht : cubeTree t) {a : Nat}
    (ha : a ∈ cubeTables m t) : a < 2^16 := by
  induction t generalizing a with
  | lit i s =>
    change a ∈ FourCube.leaf m (FourCube.vars.getD i 0) at ha
    rcases (leafMem _ _ _).mp ha with rfl|⟨_,rfl⟩|⟨_,(rfl|rfl)⟩
    · exact variableMaskBound _ ht.1
    · exact Nat.xor_lt_two_pow (variableMaskBound _ ht.1) (by decide)
    · decide
    · decide
  | node b l r il ir =>
    change a ∈ FourCube.join m b (cubeTables m l) (cubeTables m r) at ha
    rcases (nodeMem _ _ _ _ _).mp ha with ⟨_,(rfl|rfl)⟩|⟨c,_,x,hx,y,hy,rfl⟩
    · decide
    · decide
    · cases c
      · exact Nat.or_lt_two_pow (il ht.1 hx) (ir ht.2 hy)
      · exact Nat.and_lt_two_pow _ (ir ht.2 hy)

theorem cubeUsesLt (t : T) (ht : cubeTree t) (i : Nat) (h : uses i t) : i < 4 := by
  induction t with
  | lit k s =>
    change i = k at h
    subst i
    exact ht.1
  | node b l r il ir =>
    exact h.elim (il ht.1) (ir ht.2)

theorem cubeChoiceLocal {m : Mode} {t : T} {f : W → Bool}
    (h : CubeChoice m t f) (ht : cubeTree t) (w : W) :
    f (cubeWorld (cubeRow w)) = f w := by
  induction h with
  | same i => simp [ev, cubeRowWorld _ _ ht.1]
  | flipped i _ => simp [ev, cubeRowWorld _ _ ht.1]
  | constant => rfl
  | branch b c _ _ _ il ir => simpa only [il ht.1, ir ht.2]

theorem cubeRealizesWorld {m : Mode} {t : T} {f : W → Bool} {a : Nat}
    (h : CubeChoice m t f) (ht : cubeTree t) (ha : realizesOnCube a f) (w : W) :
    a.testBit (cubeRow w) = f w :=
  (ha _ (cubeRowLt w)).trans (cubeChoiceLocal h ht w)

def normalizedFork (b : Bool) : T :=
  node b (node (!b) (lit 0 true) (lit 1 true)) (node (!b) (lit 2 true) (lit 3 true))
theorem normalizedForkCube (b : Bool) : cubeTree (normalizedFork b) := by
  simp [cubeTree,normalizedFork]
theorem normalizedForkTables (m : Mode) (b : Bool) :
    cubeTables m (normalizedFork b) = FourCube.tables m b := rfl

theorem cubeRefChoice (t : T) (ht : cubeTree t) : CubeChoice .reference t (ev t) := by
  induction t with
  | lit i s =>
    obtain ⟨_,rfl⟩ := ht
    exact .same _
  | node b l r il ir => exact .branch b b (.inl rfl) (il ht.1) (ir ht.2)

#print axioms cubeTablesSound
#print axioms cubeTablesComplete
#print axioms cubeMaskBound
#print axioms cubeRealizesWorld
theorem normalizedRefHead (b : Bool) :
    realizesOnCube (FourCube.tables .reference b).head! (ev (normalizedFork b)) := by
  have hm : (FourCube.tables .reference b).head! ∈ FourCube.tables .reference b := by
    cases b <;> decide
  rw [← normalizedForkTables] at hm
  obtain ⟨f,hf,he⟩ := cubeTablesSound .reference _ (normalizedForkCube b) hm
  have heq (t : T) (u : W → Bool) (h : CubeChoice .reference t u) : u = ev t := by
    induction h with
    | same => rfl
    | flipped _ h => cases h
    | constant _ _ h => cases h
    | branch b c hc _ _ hl hr =>
      rcases hc with rfl|hx
      · rw [hl,hr]
        rfl
      · cases hx
  rwa [heq _ _ hf] at he
#print axioms normalizedRefHead
theorem cubeWorldRank (r : Nat) (hr : r < 16) : cubeRow (cubeWorld r) = r := by
  have he : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨
      r = 14 ∨ r = 15 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem cubeMaskUnique {a b : Nat} {f : W → Bool} (ha : a < 2^16) (hb : b < 2^16)
    (ef : realizesOnCube a f) (eg : realizesOnCube b f) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 16
  · rw [ef _ h, eg _ h]
  · have hi : 16 ≤ i := by omega
    have hle : 2^16 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hle),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hle)]

#print axioms cubeWorldRank
#print axioms cubeMaskUnique
end E58

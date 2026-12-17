import Finite
namespace E58
open T
def renamed (p : Nat → Nat) (c : Nat → Bool) : T → T
 | lit i s => lit (p i) (s != c i)
 | node b l r => node b (renamed p c l) (renamed p c r)
def pullWorld (p : Nat → Nat) (c : Nat → Bool) (w : W) : W :=
 fun i => w (p i) != c i
theorem renameEv (p : Nat → Nat) (c : Nat → Bool) (t : T) (w : W) :
    ev (renamed p c t) w = ev t (pullWorld p c w) := by
 induction t with
 | lit i s => cases s <;> cases h : c i <;> cases k : w (p i) <;>
     simp [renamed, pullWorld, ev, h, k]
 | node b l r il ir => simp [renamed, ev, il, ir]

theorem renameMixedForward (p : Nat → Nat) (c : Nat → Bool)
    {t : T} {f : W → Bool} (h : Rival t f) :
    Rival (renamed p c t) (fun w => f (pullWorld p c w)) := by
 induction h with
 | leaf i s z =>
   have eq : (fun w => ev (lit i z) (pullWorld p c w)) =
     ev (renamed p c (lit i z)) := funext (fun w => (renameEv p c _ w).symm)
   rw [eq]
   exact .leaf _ _ _
 | const t z => exact .const _ _
 | join b d _ _ il ir => exact .join b d il ir

theorem renameStuckForward (p : Nat → Nat) (c : Nat → Bool)
    {t : T} {f : W → Bool} (h : Stuck t f) :
    Stuck (renamed p c t) (fun w => f (pullWorld p c w)) := by
 induction h with
 | leaf i s =>
   have eq : (fun w => ev (lit i s) (pullWorld p c w)) =
     ev (renamed p c (lit i s)) := funext (fun w => (renameEv p c _ w).symm)
   rw [eq]
   exact .leaf _ _
 | cut t z => exact .cut _ _
 | join b _ _ il ir => exact .join b il ir

theorem renameSignedForward (p : Nat → Nat) (c : Nat → Bool)
    {t u : T} (h : Same t u) : Same (renamed p c t) (renamed p c u) := by
 induction h with
 | leaf => exact .leaf _ _ _
 | join b d _ _ il ir => exact .join b d il ir

theorem renameUndo (p q : Nat → Nat) (c d : Nat → Bool)
    (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i) (t : T) :
    renamed q d (renamed p c t) = t := by
  induction t with
  | lit i s => cases s <;> cases h : c i <;> simp [renamed, inv, flip, h]
  | node b l r il ir => simp [renamed, il, ir]

theorem pullWorldUndo (p q : Nat → Nat) (c d : Nat → Bool)
    (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i) (w : W) :
    pullWorld p c (pullWorld q d w) = w := by
  funext i
  cases h : c i <;> cases k : w i <;> simp [pullWorld, inv, flip, h, k]

theorem renameMixedBackward (p q : Nat → Nat) (c d : Nat → Bool)
    (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i)
    {t : T} {f : W → Bool} (h : Rival (renamed p c t) f) :
    Rival t (fun w => f (pullWorld q d w)) := by
  simpa only [renameUndo p q c d inv flip] using renameMixedForward q d h

theorem renameStuckBackward (p q : Nat → Nat) (c d : Nat → Bool)
    (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i)
    {t : T} {f : W → Bool} (h : Stuck (renamed p c t) f) :
    Stuck t (fun w => f (pullWorld q d w)) := by
  simpa only [renameUndo p q c d inv flip] using renameStuckForward q d h

theorem renameSuiteCounts (p q : Nat → Nat) (c d : Nat → Bool)
    (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i)
    (t : T) (s : List W) (z : Bool) :
    n (s.map (pullWorld q d)) (renamed p c t) z = n s t z := by
  unfold n
  induction s with
  | nil => rfl
  | cons w s ih =>
    simp only [List.map_cons, List.filter_cons, renameEv, pullWorldUndo p q c d inv flip]
    simp only [renameEv] at ih
    cases h : (ev t w == z) <;> simp [h, ih]

theorem renameRobustForward (p q : Nat → Nat) (c d : Nat → Bool)
    (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i)
    (inv2 : ∀ i, p (q i) = i) (flip2 : ∀ i, c (q i) = d i)
    {t : T} {s : List W} (h : robust t s) :
    robust (renamed p c t) (s.map (pullWorld q d)) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [renameSuiteCounts p q c d inv flip] using h.1
  · simpa only [renameSuiteCounts p q c d inv flip] using h.2.1
  · intro u hu eq w
    have hu' := renameMixedBackward p q c d inv flip hu
    have hh := h.2.2 _ hu' (by
      intro x hx
      simpa only [renameEv, pullWorldUndo p q c d inv flip] using
        eq _ (List.mem_map_of_mem _ hx))
    have hsolve := hh (pullWorld p c w)
    -- Surjectivity in this direction is essential for arbitrary target worlds.
    exact (renameEv p c t w).trans (by simpa only [pullWorldUndo q p d c inv2 flip2] using hsolve)

def stuckDetects (t : T) (s : List W) :=
    ∀ f, Stuck t f → (∀ w ∈ s, ev t w = f w) → ∀ w, ev t w = f w

section Transport
variable (p q : Nat → Nat) (c d : Nat → Bool)
variable (inv : ∀ i, q (p i) = i) (flip : ∀ i, d (p i) = c i)
variable (inv2 : ∀ i, p (q i) = i) (flip2 : ∀ i, c (q i) = d i)

theorem renameValidForward {t : T} {s : List W} (h : valid t s) :
    valid (renamed p c t) (s.map (pullWorld q d)) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [renameSuiteCounts p q c d inv flip] using h.1
  · simpa only [renameSuiteCounts p q c d inv flip] using h.2.1
  · intro u hu eq w
    have hr := renameSignedForward q d hu
    rw [renameUndo p q c d inv flip] at hr
    have hh := h.2.2 _ hr (by
      intro x hx
      simpa only [renameEv, pullWorldUndo p q c d inv flip] using
        eq _ (List.mem_map_of_mem _ hx))
    have hsolve := hh (pullWorld p c w)
    exact (renameEv p c t w).trans (by
      simpa only [renameEv q d, pullWorldUndo q p d c inv2 flip2] using hsolve)

theorem renameStuckDetectsForward {t : T} {s : List W} (h : stuckDetects t s) :
    stuckDetects (renamed p c t) (s.map (pullWorld q d)) := by
  intro u hu eq w
  have hh := h _ (renameStuckBackward p q c d inv flip hu) (by
    intro x hx
    simpa only [renameEv, pullWorldUndo p q c d inv flip] using
      eq _ (List.mem_map_of_mem _ hx))
  have hsolve := hh (pullWorld p c w)
  exact (renameEv p c t w).trans (by
    simpa only [pullWorldUndo q p d c inv2 flip2] using hsolve)

theorem mapPullUndo (s : List W) :
   (s.map (pullWorld q d)).map (pullWorld p c) = s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, pullWorldUndo p q c d inv flip, ih]

theorem renameSuiteIffs (t : T) (s : List W) :
    (valid (renamed p c t) (s.map (pullWorld q d)) ↔ valid t s) ∧
    (stuckDetects (renamed p c t) (s.map (pullWorld q d)) ↔ stuckDetects t s) ∧
    (robust (renamed p c t) (s.map (pullWorld q d)) ↔ robust t s) ∧
    (s.map (pullWorld q d)).length = s.length := by
  have tr := renameUndo p q c d inv flip t
  have sr := mapPullUndo p q c d inv flip s
  refine ⟨⟨?_, renameValidForward p q c d inv flip inv2 flip2⟩,
     ⟨?_, renameStuckDetectsForward p q c d inv flip inv2 flip2⟩,
     ⟨?_, renameRobustForward p q c d inv flip inv2 flip2⟩, by simp⟩
  · intro h
    simpa only [tr,sr] using renameValidForward q p d c inv2 flip2 inv flip h
  · intro h
    simpa only [tr,sr] using renameStuckDetectsForward q p d c inv2 flip2 inv flip h
  · intro h
    simpa only [tr,sr] using renameRobustForward q p d c inv2 flip2 inv flip h
end Transport

#print axioms renameSuiteIffs
#print axioms renameMixedBackward
#print axioms renameStuckBackward
#print axioms renameEv
#print axioms renameMixedForward
#print axioms renameStuckForward
#print axioms renameSignedForward
end E58

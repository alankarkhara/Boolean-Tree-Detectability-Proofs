import Fork
import Upper
namespace E58
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
open T

inductive OrderedShape where
  | leaf
  | join (gate : Bool) (left right : OrderedShape)
  deriving DecidableEq

def shapeLeaves : OrderedShape → Nat
  | .leaf => 1
  | .join _ l r => shapeLeaves l + shapeLeaves r

def normalized : OrderedShape → Nat → T
  | .leaf, start => .lit start true
  | .join b l r, start =>
    .node b (normalized l start) (normalized r (start + shapeLeaves l))

theorem normalizedInterval (q : OrderedShape) (start i : Nat) :
    uses i (normalized q start) ↔ start ≤ i ∧ i < start + shapeLeaves q := by
  induction q generalizing start with
  | leaf => simp [normalized, uses, shapeLeaves]; omega
  | join b l r hl hr =>
    simp only [normalized, uses, hl, hr, shapeLeaves]
    omega

theorem normalizedFree (q : OrderedShape) (start : Nat) : free (normalized q start) := by
  induction q generalizing start with
  | leaf => trivial
  | join b l r hl hr =>
    refine ⟨hl start, hr _, ?_⟩
    intro i a c
    have x := (normalizedInterval l start i).1 a
    have y := (normalizedInterval r (start + shapeLeaves l) i).1 c
    omega

def shapeOf : T → OrderedShape
  | .lit _ _ => .leaf
  | .node b l r => .join b (shapeOf l) (shapeOf r)

theorem normalizedShape (q : OrderedShape) (start : Nat) :
    shapeOf (normalized q start) = q := by
  induction q generalizing start with
  | leaf => rfl
  | join b l r hl hr => simp [normalized, shapeOf, hl, hr]

theorem normalizedInjective (start : Nat) (p q : OrderedShape)
    (e : normalized p start = normalized q start) : p = q := by
  simpa only [normalizedShape] using congrArg shapeOf e

theorem normalizedLeaves (q : OrderedShape) (start : Nat) :
    leaves (normalized q start) = shapeLeaves q := by
  induction q generalizing start with
  | leaf => rfl
  | join b l r hl hr => simp [normalized, leaves, shapeLeaves, hl, hr]

-- Retain actual labelled syntax in the signed list, not a count oracle.
def signedList : T → List T
  | .lit i _ => [.lit i false, .lit i true]
  | .node _ l r => (signedList l).bind fun u => (signedList r).bind fun v =>
    [.node false u v, .node true u v]

theorem memBindX {A B : Type} (xs : List A) (f : A → List B) (b : B) :
    b ∈ xs.bind f ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    change b ∈ f x ++ xs.bind f ↔ _
    rw [appmem, ih]
    constructor
    · rintro (h|⟨a,ha,h⟩)
      · exact ⟨x,by simp,h⟩
      · exact ⟨a,by simp [ha],h⟩
    · rintro ⟨a,ha,h⟩
      simp at ha
      rcases ha with rfl|ha
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,h⟩

theorem memSigned (t u : T) : u ∈ signedList t ↔ Same t u := by
  induction t generalizing u with
  | lit i b =>
    constructor
    · intro h
      simp [signedList] at h
      rcases h with e|e <;> subst u <;> constructor
    · intro h
      cases h with
      | leaf _ _ v => cases v <;> simp [signedList]
  | node b l r hl hr =>
    constructor
    · intro h
      simp only [signedList,memBindX,hl,hr,List.mem_cons,List.not_mem_nil,or_false] at h
      obtain ⟨p,hp,q,hq,h⟩ := h
      rcases h with e|e <;> subst u <;> exact .join _ _ hp hq
    · intro h
      cases h with
      | join _ c hp hq =>
        simp only [signedList,memBindX,hl,hr,List.mem_cons,List.not_mem_nil,or_false]
        exact ⟨_,hp,_,hq,by cases c <;> simp⟩

theorem bindLengthX {A B : Type} (xs : List A) (f : A → List B) (k : Nat)
    (h : ∀ a, (f a).length = k) : (xs.bind f).length = xs.length*k := by
  induction xs with
  | nil => simp [List.bind]
  | cons a xs ih =>
    change (f a ++ xs.bind f).length = (xs.length+1)*k
    simp [ih, h, Nat.succ_mul, Nat.add_comm]

def gateSites : T → Nat
  | .lit _ _ => 1
  | .node _ l r => gateSites l + gateSites r + 1

theorem signedListLength (t : T) : (signedList t).length = 2^(gateSites t) := by
  induction t with
  | lit => rfl
  | node b l r hl hr =>
    simp only [signedList,gateSites]
    rw [bindLengthX _ _ ((signedList r).length*2),hl,hr,Nat.pow_succ,Nat.pow_add]
    · exact (Nat.mul_assoc ..).symm
    · intro a
      exact bindLengthX _ _ 2 (by intro; rfl)

theorem gateSitesCount (t : T) : gateSites t + 1 = 2 * leaves t := by
  induction t with
  | lit => rfl
  | node b l r hl hr => simp only [gateSites,leaves]; omega

theorem signedListLengthLeaves (t : T) : (signedList t).length = 2^(2 * leaves t - 1) := by
  rw [signedListLength]
  congr 1
  have h := gateSitesCount t
  omega

-- Function-level injectivity for all members, not an assertion about just a sample.
theorem signedListSemanticInjective (t : T) (fr : free t) (u v : T)
    (hu : u ∈ signedList t) (hv : v ∈ signedList t)
    (eq : ∀ w, ev u w = ev v w) : u = v := by
  have a := (memSigned t u).1 hu
  have b := (memSigned t v).1 hv
  -- Show that u and v have the same variable placement as each other.
  have syn : ∀ {t u v : T}, Same t u → Same t v → Same u v := by
    intro t u v h
    induction h generalizing v with
    | leaf i s z =>
      intro k
      cases k
      constructor
    | join c d h j ih jh =>
      intro k
      cases k with
      | join _ e k m => exact .join d e (ih k) (jh m)
  have sameUse {t u : T} (h : Same t u) (i : Nat) : uses i t ↔ uses i u := by
    induction h with
    | leaf => rfl
    | join _ _ _ _ a b => simp [uses,a,b]
  have freeSame : ∀ {t u : T}, Same t u → free t → free u := by
    intro t u h
    induction h with
    | leaf => intro; trivial
    | join _ _ h k ih jh =>
      intro hv
      exact ⟨ih hv.1, jh hv.2.1, fun i p q => hv.2.2 i ((sameUse h i).mpr p) ((sameUse k i).mpr q)⟩
  exact unique (syn a b) (freeSame a fr) eq


def DistinctX {A : Type} : List A → Prop
  | [] => True
  | a::s => a ∉ s ∧ DistinctX s

theorem distinctAppendX {A : Type} (xs ys : List A) (hx : DistinctX xs) (hy : DistinctX ys)
    (sep : ∀ a ∈ xs, a ∉ ys) : DistinctX (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    refine ⟨?_, ih hx.2 (fun w hw => sep w (List.mem_cons_of_mem _ hw))⟩
    intro e
    exact (appmem.mp e).elim hx.1 (sep a (List.mem_cons_self _ _))

theorem distinctBindX {A B : Type} (s : List A) (f : A → List B)
    (hs : DistinctX s) (hf : ∀ a ∈ s, DistinctX (f a))
    (sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ c ∈ f a, c ∉ f b) :
    DistinctX (s.bind f) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    change DistinctX (f a ++ s.bind f)
    refine distinctAppendX _ _ (hf a (List.mem_cons_self _ _))
      (ih hs.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb)) (fun b hb c hc ne =>
        sep b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) ne)) ?_
    intro c hc hcs
    obtain ⟨b,hb,j⟩ := (memBindX _ _ _).1 hcs
    exact sep a (List.mem_cons_self _ _) b (List.mem_cons_of_mem _ hb)
      (fun eq => hs.1 (eq.symm ▸ hb)) c hc j

theorem distinctPairX {A B C : Type} (xs : List A) (ys : List B)
    (p q : A → B → C) (hx : DistinctX xs) (hy : DistinctX ys)
    (pp : ∀ a b x y, p a b = p x y → a = x ∧ b = y)
    (qq : ∀ a b x y, q a b = q x y → a = x ∧ b = y)
    (pq : ∀ a b x y, p a b ≠ q x y) :
    DistinctX (xs.bind fun a => ys.bind fun b => [p a b, q a b]) := by
  have overlap (a x : A) (b y : B) (c : C)
      (hc : c ∈ [p a b,q a b]) (hd : c ∈ [p x y,q x y]) :
      a = x ∧ b = y := by
    simp at hc hd
    rcases hc with h|h <;> rcases hd with j|j
    · exact pp _ _ _ _ (h.symm.trans j)
    · exact False.elim (pq _ _ _ _ (h.symm.trans j))
    · exact False.elim (pq _ _ _ _ (j.symm.trans h))
    · exact qq _ _ _ _ (h.symm.trans j)
  apply distinctBindX _ _ hx
  · intro a _
    apply distinctBindX _ _ hy
    · intro b _
      simp [DistinctX, pq]
    · intro b _ y _ ne c hc hd
      exact ne (overlap a a b y c hc hd).2
  · intro a _ x _ ne c hc hd
    obtain ⟨b,_,hb⟩ := (memBindX _ _ _).1 hc
    obtain ⟨y,_,hy'⟩ := (memBindX _ _ _).1 hd
    exact ne (overlap a x b y c hb hy').1

theorem signedListDistinct (t : T) : DistinctX (signedList t) := by
  induction t with
  | lit => simp [signedList,DistinctX]
  | node b l r hl hr =>
    simp only [signedList]
    apply distinctPairX _ _ _ _ hl hr
    · intro a b c d e; cases e; exact ⟨rfl,rfl⟩
    · intro a b c d e; cases e; exact ⟨rfl,rfl⟩
    · intro a b c d; intro e; cases e

-- Positive integers up to the bound, without repetition.
def splitIndices : Nat → List Nat
  | 0 => []
  | n+1 => (n+1)::splitIndices n

theorem memSplit (i n : Nat) : i ∈ splitIndices n ↔ 0 < i ∧ i ≤ n := by
  induction n with
  | zero => simp [splitIndices]; omega
  | succ n ih => simp [splitIndices,ih]; omega

theorem splitDistinct (n : Nat) : DistinctX (splitIndices n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,ih⟩
    simp [memSplit]

def orderedRefs : Nat → Nat → List OrderedShape
  | 0, _ => []
  | _+1, 0 => []
  | _+1, 1 => [.leaf]
  | fuel+1, n+2 => (splitIndices (n+1)).bind fun i =>
      (orderedRefs fuel i).bind fun l =>
      (orderedRefs fuel (n+2-i)).bind fun r => [.join false l r, .join true l r]

theorem shapePositive (q : OrderedShape) : 0 < shapeLeaves q := by
  induction q with
  | leaf => decide
  | join _ l r hl hr => simp [shapeLeaves]; omega

theorem orderedRefsMem (fuel n : Nat) (q : OrderedShape) :
    (q ∈ orderedRefs fuel n → shapeLeaves q = n) ∧
      (shapeLeaves q = n → n ≤ fuel → q ∈ orderedRefs fuel n) := by
  induction fuel generalizing n q with
  | zero =>
    simp [orderedRefs]
    have a := shapePositive q
    omega
  | succ fuel ih =>
    cases n with
    | zero => simp [orderedRefs]; have a := shapePositive q; omega
    | succ n =>
      cases n with
      | zero =>
        cases q with
        | leaf => simp [orderedRefs,shapeLeaves]
        | join b l r =>
          simp [orderedRefs,shapeLeaves]
          have a := shapePositive l
          have d := shapePositive r
          omega
      | succ n =>
        simp only [orderedRefs,memBindX,List.mem_cons,List.not_mem_nil,or_false,memSplit]
        constructor
        · rintro ⟨i,hi,l,hl,r,hr,e⟩
          have el := (ih i l).1 hl
          have er := (ih (n+2-i) r).1 hr
          rcases e with rfl|rfl <;> simp only [shapeLeaves] <;> omega
        · intro eq bound
          cases q with
          | leaf => simp [shapeLeaves] at eq
          | join b l r =>
            have hl := shapePositive l
            have hr := shapePositive r
            simp only [shapeLeaves] at eq
            refine ⟨shapeLeaves l, by omega, l, (ih _ l).2 rfl (by omega),
              r, (ih _ r).2 (by omega) (by omega), ?_⟩
            cases b <;> simp

theorem orderedRefsDistinct (fuel n : Nat) : DistinctX (orderedRefs fuel n) := by
  induction fuel generalizing n with
  | zero => trivial
  | succ fuel ih =>
    cases n with
    | zero => trivial
    | succ n =>
      cases n with
      | zero => simp [orderedRefs,DistinctX]
      | succ n =>
        simp only [orderedRefs]
        apply distinctBindX _ _ (splitDistinct _)
        · intro i _
          apply distinctPairX _ _ _ _ (ih i) (ih _)
          · intro a b c d e; cases e; exact ⟨rfl,rfl⟩
          · intro a b c d e; cases e; exact ⟨rfl,rfl⟩
          · intro a b c d; intro e; cases e
        · intro i _ j _ ne q hi hj
          simp only [memBindX,List.mem_cons,List.not_mem_nil,or_false] at hi hj
          obtain ⟨l,hl,r,_,e⟩ := hi
          obtain ⟨l',hl',r',_,e'⟩ := hj
          have eli := (orderedRefsMem fuel i l).1 hl
          have elj := (orderedRefsMem fuel j l').1 hl'
          have eqLeft : l = l' := by
            rcases e with rfl|rfl <;> rcases e' with e'|e' <;> injection e'
          exact ne (eli.symm.trans ((congrArg shapeLeaves eqLeft).trans elj))

def referenceCounts : List Nat := ([1,2,3,4,5,6] : List Nat).map fun n => (orderedRefs n n).length
def signedRivalCounts : List Nat := ([1,2,3,4,5] : List Nat).map fun n =>
  (orderedRefs n n).length * (2^(2*n-1)-1)

theorem referenceCountsReported : referenceCounts = [1,2,8,40,224,1344] := by decide
theorem signedRivalCountsReported : signedRivalCounts = [1,14,248,5080,114464] := by decide

#print axioms referenceCountsReported
#print axioms signedRivalCountsReported
#print axioms orderedRefsMem
#print axioms orderedRefsDistinct
#print axioms signedListLengthLeaves
#print axioms signedListDistinct
#print axioms signedListSemanticInjective

def normalOpt (q : OrderedShape) : Nat :=
  need (normalized q 0) true + need (normalized q 0) false

def orderedForkCount (n : Nat) : Nat :=
  ((orderedRefs n n).filter (fun q => normalOpt q < n+1)).length

theorem orderedRefsForkTest (n : Nat) (q : OrderedShape) (h : q ∈ orderedRefs n n) :
    normalOpt q < n+1 ↔ ¬ linearTree (normalized q 0) := by
  have s := (orderedRefsMem n n q).1 h
  have t := normalizedLeaves q 0
  have a := forkCount (normalized q 0)
  simp only [t,s] at a
  change _ < _ ↔ _
  unfold normalOpt
  rw [← a.2]
  omega

def allOrderedForkCounts : List Nat :=
  ([1,2,3,4,5,6] : List Nat).map orderedForkCount
theorem orderedForkPopulation : allOrderedForkCounts = [0,0,0,2,32,348] := by decide

def orderedMinFrequency (n k : Nat) : Nat :=
  ((orderedRefs n n).filter (fun q => normalOpt q == k)).length

def orderedMinHistogram : List (List Nat) :=
  ([1,2,3,4,5] : List Nat).map fun n =>
    (splitIndices (n+1)).reverse.map fun k => orderedMinFrequency n k

theorem orderedMinimaReported :
    orderedMinHistogram = [[0,1],[0,0,2],[0,0,0,8],[0,0,0,2,38],[0,0,0,0,32,192]] := by
  decide

#print axioms orderedRefsForkTest
#print axioms orderedForkPopulation
#print axioms orderedMinimaReported
end E58

import Counts
import Mixed
namespace E58
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
open T

def reducedList : T → List T
  | .lit i _ => [.lit i false,.lit i true]
  | .node _ l r => (reducedList l ++ reducedList r) ++
      ((reducedList l).bind fun u => (reducedList r).bind fun v =>
        [.node false u v,.node true u v])

theorem redUsed (t u : T) (h : u ∈ reducedList t) (i : Nat) :
    uses i u → uses i t := by
  induction t generalizing u with
  | lit j s =>
    simp [reducedList] at h
    rcases h with rfl|rfl <;> exact id
  | node b l r hl hr =>
    simp only [reducedList,appmem,memBindX,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (h|h)|⟨a,ha,c,hc,e⟩
    · exact fun x => Or.inl (hl _ h x)
    · exact fun x => Or.inr (hr _ h x)
    · rcases e with rfl|rfl <;> exact fun x => x.elim (fun z => Or.inl (hl _ ha z)) (fun z => Or.inr (hr _ hc z))

theorem redFree (t u : T) (h : u ∈ reducedList t) (fr : free t) : free u := by
  induction t generalizing u with
  | lit j s =>
    simp [reducedList] at h
    rcases h with rfl|rfl <;> trivial
  | node b l r hl hr =>
    simp only [reducedList,appmem,memBindX,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (h|h)|⟨a,ha,c,hc,e⟩
    · exact hl _ h fr.1
    · exact hr _ h fr.2.1
    · rcases e with rfl|rfl <;>
      exact ⟨hl _ ha fr.1, hr _ hc fr.2.1, fun i x y => fr.2.2 i (redUsed _ _ ha i x) (redUsed _ _ hc i y)⟩

theorem g_neutral (b x : Bool) : g b x b = x := by cases b <;> cases x <;> rfl
theorem g_kill (b x : Bool) : g b x (!b) = !b := by cases b <;> cases x <;> rfl
theorem g_commX (b x y : Bool) : g b x y = g b y x := by cases b <;> cases x <;> cases y <;> rfl

theorem reduceRival (t : T) (f : W → Bool) (a : Rival t f) :
    (∃ b, ∀ w, f w = b) ∨ ∃ u ∈ reducedList t, ∀ w, f w = ev u w := by
  induction a with
  | leaf i s z =>
    right
    refine ⟨lit i z,?_,fun _ => rfl⟩
    cases z <;> simp [reducedList]
  | const _ z => exact Or.inl ⟨z,fun _ => rfl⟩
  | @join l r f g' b c _ _ ihA ihB =>
    rcases ihA with ⟨z,hz⟩|⟨u,hu,eu⟩ <;> rcases ihB with ⟨k,hk⟩|⟨v,hv,ee⟩
    · exact Or.inl ⟨g c z k,fun w => by simp [hz,hk]⟩
    · by_cases h : z = c
      · subst z
        exact Or.inr ⟨v,appmem.mpr (.inl (appmem.mpr (.inr hv))),by intro w; simp only; rw [hz,ee,g_commX c c,g_neutral]⟩
      · have q : z = !c := by cases z <;> cases c <;> simp_all
        exact Or.inl ⟨!c,by intro w; simp only; rw [hz,q,g_commX c (!c),g_kill]⟩
    · by_cases h : k = c
      · subst k
        exact Or.inr ⟨u,appmem.mpr (.inl (appmem.mpr (.inl hu))),by intro w; simp only; rw [hk,eu,g_neutral]⟩
      · have q : k = !c := by cases k <;> cases c <;> simp_all
        exact Or.inl ⟨!c,by intro w; simp only; rw [hk,q,g_kill]⟩
    · right
      refine ⟨node c u v,appmem.mpr (.inr ((memBindX _ _ _).2 ⟨u,hu,(memBindX _ _ _).2
        ⟨v,hv,by cases c <;> simp⟩⟩)),?_⟩
      intro w
      simp only [ev,eu,ee]

theorem reducedRealized (t u : T) (h : u ∈ reducedList t) :
    ∃ f, Rival t f ∧ ∀ w, f w = ev u w := by
  induction t generalizing u with
  | lit i s =>
    simp [reducedList] at h
    rcases h with rfl|rfl <;> exact ⟨_, .leaf .., fun _ => rfl⟩
  | node b l r hl hr =>
    simp only [reducedList,appmem,memBindX,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (h|h)|⟨a,ha,d,hd,e⟩
    · obtain ⟨f,hf,ef⟩ := hl _ h
      exact ⟨_,.join b b hf (.const _ b),fun w => by rw [g_neutral,ef]⟩
    · obtain ⟨f,hf,ef⟩ := hr _ h
      exact ⟨_,.join b b (.const _ b) hf,fun w => by rw [g_commX b b,g_neutral,ef]⟩
    · obtain ⟨f,hf,ef⟩ := hl _ ha
      obtain ⟨j,hj,ej⟩ := hr _ hd
      rcases e with rfl|rfl
      · exact ⟨_,.join b false hf hj,fun w => by simp [ev,ef w,ej w]⟩
      · exact ⟨_,.join b true hf hj,fun w => by simp [ev,ef w,ej w]⟩

def redCount (t : T) : Nat := (reducedList t).length
theorem redCountNode (b : Bool) (l r : T) :
    redCount (node b l r) = redCount l + redCount r + redCount l * (redCount r * 2) := by
  simp only [redCount,reducedList,List.length_append]
  rw [bindLengthX _ _ ((reducedList r).length * 2)]
  intro
  exact bindLengthX _ _ 2 (by intro; rfl)

theorem redCountClosed (t : T) : 2 * redCount t + 1 = 5^(leaves t) := by
  induction t with
  | lit => rfl
  | node b l r hl hr =>
    simp only [leaves,Nat.pow_add,← hl,← hr,redCountNode]
    simp only [Nat.mul_add, Nat.add_mul]
    -- A semiring calculation using distributivity and normalization of the monomial.
    have e : 2 * (redCount l * (redCount r * 2)) = 2 * redCount l * (2 * redCount r) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_comm (redCount r) 2]
    rw [e]
    omega


inductive SideForm : Type
  | left (u : W → Bool)
  | right (v : W → Bool)
  | both (b : Bool) (u v : W → Bool)

def sideEval : SideForm → W → W → Bool
  | .left u, x, _ => u x
  | .right v, _, y => v y
  | .both b u v, x, y => g b (u x) (v y)

def Nonconstant (f : W → Bool) := ∀ z, ∃ w, f w = z
def Full : SideForm → Prop
  | .left u => Nonconstant u
  | .right v => Nonconstant v
  | .both _ u v => Nonconstant u ∧ Nonconstant v

def shapeL (f : SideForm) : Bool := match f with
  | .right _ => false
  | _ => true
def shapeR (f : SideForm) : Bool := match f with
  | .left _ => false
  | _ => true
def sideChangesL (f : SideForm) : Prop := ∃ x z y, sideEval f x y ≠ sideEval f z y
def sideChangesR (f : SideForm) : Prop := ∃ x y z, sideEval f x y ≠ sideEval f x z

theorem sideL (f : SideForm) (h : Full f) : sideChangesL f ↔ shapeL f = true := by
  cases f with
  | left u =>
    obtain ⟨x,hx⟩ := h true
    obtain ⟨z,hz⟩ := h false
    simp only [shapeL,iff_true]
    exact ⟨x,z,x,by simp [sideEval,hx,hz]⟩
  | right v => simp [shapeL,sideChangesL,sideEval]
  | both b u v =>
    obtain ⟨x,hx⟩ := h.1 true
    obtain ⟨z,hz⟩ := h.1 false
    obtain ⟨y,hy⟩ := h.2 b
    simp only [shapeL,iff_true]
    exact ⟨x,z,y,by simp [sideEval,hx,hz,hy,g_neutral]⟩

theorem sideR (f : SideForm) (h : Full f) : sideChangesR f ↔ shapeR f = true := by
  cases f with
  | left u => simp [shapeR,sideChangesR,sideEval]
  | right v =>
    obtain ⟨y,hy⟩ := h true
    obtain ⟨z,hz⟩ := h false
    simp only [shapeR,iff_true]
    exact ⟨y,y,z,by simp [sideEval,hy,hz]⟩
  | both b u v =>
    obtain ⟨y,hy⟩ := h.2 true
    obtain ⟨z,hz⟩ := h.2 false
    obtain ⟨x,hx⟩ := h.1 b
    simp only [shapeR,iff_true]
    exact ⟨x,y,z,by simp [sideEval,hx,hy,hz,g_commX b b,g_neutral]⟩

theorem sameShapeSide {f j : SideForm} (hf : Full f) (hj : Full j)
    (e : ∀ x y, sideEval f x y = sideEval j x y) :
    (shapeL f = true ↔ shapeL j = true) ∧ (shapeR f = true ↔ shapeR j = true) := by
  rw [← sideL f hf, ← sideL j hj, ← sideR f hf, ← sideR j hj]
  simp [sideChangesL,sideChangesR,e]

theorem compareJoins {b c : Bool} {u v f j : W → Bool}
    (hu : Nonconstant u) (hv : Nonconstant v)
    (e : ∀ x y, g b (u x) (v y) = g c (f x) (j y)) :
    b = c ∧ (∀ x, u x = f x) ∧ ∀ y, v y = j y := by
  obtain ⟨x,hx⟩ := hu b
  obtain ⟨y,hy⟩ := hv b
  obtain ⟨x',hx'⟩ := hu (!b)
  obtain ⟨y',hy'⟩ := hv (!b)
  have a := e x y
  have d := e x' y
  have k := e x y'
  rw [hx,hy,g_neutral] at a
  rw [hx',hy,g_neutral] at d
  rw [hx,hy',g_kill] at k
  have h : c = b ∧ f x = b ∧ j y = b := by
    revert a d k
    cases b <;> cases c <;> cases f x <;> cases j y <;> simp [g]
  obtain ⟨eq,fx,jy⟩ := h
  subst c
  exact ⟨rfl,
    fun w => by simpa [hy,jy,g_neutral] using e w y,
    fun w => by simpa [hx,fx,g_commX b b,g_neutral] using e x w⟩

-- Combine worlds using the original left support, preserving all reduced children.
theorem redMergeL {l a : T} (ha : a ∈ reducedList l) (x y : W) :
    ev a (merge l (x,y)) = ev a x := by
  apply locality (self a)
  intro i e
  simp [merge,redUsed _ _ ha i e]

theorem redMergeR {l r a : T} (ha : a ∈ reducedList r)
    (sep : ∀ i, uses i l → ¬ uses i r) (x y : W) :
    ev a (merge l (x,y)) = ev a y := by
  apply locality (self a)
  intro i e
  have hn : ¬ uses i l := fun z => sep i z (redUsed _ _ ha i e)
  simp [merge,hn]

inductive DecompRed (l r : T) : T → SideForm → Prop
  | left {u : T} : u ∈ reducedList l → DecompRed l r u (.left (ev u))
  | right {v : T} : v ∈ reducedList r → DecompRed l r v (.right (ev v))
  | both {u v : T} (b : Bool) : u ∈ reducedList l → v ∈ reducedList r →
      DecompRed l r (node b u v) (.both b (ev u) (ev v))

theorem decompRed {b : Bool} {l r t : T} (h : t ∈ reducedList (node b l r)) :
    ∃ s, DecompRed l r t s := by
  simp only [reducedList,appmem,memBindX,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h)|⟨u,hu,v,hv,e⟩
  · exact ⟨_,.left h⟩
  · exact ⟨_,.right h⟩
  · rcases e with rfl|rfl <;> exact ⟨_,.both _ hu hv⟩

theorem decompProperties {l r t : T} {s : SideForm}
    (h : DecompRed l r t s) (fl : free l) (fr : free r)
    (sep : ∀ i, uses i l → ¬ uses i r) :
    Full s ∧ ∀ x y, ev t (merge l (x,y)) = sideEval s x y := by
  cases h with
  | left a => exact ⟨both (redFree _ _ a fl),redMergeL a⟩
  | right a => exact ⟨both (redFree _ _ a fr),redMergeR a sep⟩
  | both b a d =>
    refine ⟨⟨both (redFree _ _ a fl),both (redFree _ _ d fr)⟩,?_⟩
    intro x y
    simp only [ev,sideEval,redMergeL a x y,redMergeR d sep x y]

theorem reducedSemanticInjective (t u v : T) (fr : free t)
    (hu : u ∈ reducedList t) (hv : v ∈ reducedList t)
    (e : ∀ w, ev u w = ev v w) : u = v := by
  induction t generalizing u v with
  | lit i s =>
    simp [reducedList] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first
      | rfl
      | have h := e (fun _ => true); simp [ev] at h
  | node b l r hl hr =>
    obtain ⟨f,hf⟩ := decompRed hu
    obtain ⟨j,hj⟩ := decompRed hv
    obtain ⟨a,ea⟩ := decompProperties hf fr.1 fr.2.1 fr.2.2
    obtain ⟨d,ed⟩ := decompProperties hj fr.1 fr.2.1 fr.2.2
    have pair : ∀ x y, sideEval f x y = sideEval j x y := by
      intro x y; rw [← ea, ← ed,e]
    have sh := sameShapeSide a d pair
    cases hf <;> cases hj <;> simp [shapeL, shapeR] at sh
    case left.left x y =>
      exact hl _ _ fr.1 x y (fun w => pair w w)
    case right.right x y =>
      exact hr _ _ fr.2.1 x y (fun w => pair w w)
    case both.both _ _ _ x y _ _ _ z k =>
      obtain ⟨eq,el,er⟩ := compareJoins a.1 a.2 pair
      rw [eq, hl _ _ fr.1 x z el, hr _ _ fr.2.1 y k er]


theorem compareDecShapes {l r u : T} {f j : SideForm} (h : DecompRed l r u f)
    (k : DecompRed l r u j) (fl : free l) (fr : free r)
    (sep : ∀ i, uses i l → ¬ uses i r) :
    (shapeL f = true ↔ shapeL j = true) ∧ (shapeR f = true ↔ shapeR j = true) := by
  obtain ⟨a,e⟩ := decompProperties h fl fr sep
  obtain ⟨d,g'⟩ := decompProperties k fl fr sep
  exact sameShapeSide a d (fun x y => (e x y).symm.trans (g' x y))

theorem distinctRed (t : T) (fr : free t) : DistinctX (reducedList t) := by
  induction t with
  | lit => simp [reducedList,DistinctX]
  | node b l r hl hr =>
    simp only [reducedList]
    have leftOK := hl fr.1
    have rightOK := hr fr.2.1
    refine distinctAppendX _ _ (distinctAppendX _ _ leftOK rightOK ?_)
      (distinctPairX _ _ _ _ leftOK rightOK ?_ ?_ ?_) ?_
    · intro a ha hb
      have h := compareDecShapes (.left ha) (.right hb) fr.1 fr.2.1 fr.2.2
      simp [shapeL,shapeR] at h
    · intro a b c d h; cases h; exact ⟨rfl,rfl⟩
    · intro a b c d h; cases h; exact ⟨rfl,rfl⟩
    · intro a b c d h; cases h
    · intro a ha hb
      obtain ⟨u,hu,v,hv,h⟩ := by
        simpa only [memBindX,List.mem_cons,List.not_mem_nil,or_false] using hb
      rcases h with rfl|rfl <;> rcases appmem.mp ha with ha|ha
      · have h := compareDecShapes (.left ha) (.both false hu hv) fr.1 fr.2.1 fr.2.2
        simp [shapeL,shapeR] at h
      · have h := compareDecShapes (.right ha) (.both false hu hv) fr.1 fr.2.1 fr.2.2
        simp [shapeL,shapeR] at h
      · have h := compareDecShapes (.left ha) (.both true hu hv) fr.1 fr.2.1 fr.2.2
        simp [shapeL,shapeR] at h
      · have h := compareDecShapes (.right ha) (.both true hu hv) fr.1 fr.2.1 fr.2.2
        simp [shapeL,shapeR] at h

theorem referenceInReduced (t : T) : t ∈ reducedList t := by
  induction t with
  | lit i b => cases b <;> simp [reducedList]
  | node b l r hl hr =>
    simp only [reducedList,appmem,memBindX,List.mem_cons,List.not_mem_nil,or_false]
    exact .inr ⟨l,hl,r,hr,by cases b <;> simp⟩

-- Complete representation: each rival is constant or is pointwise equal to
-- exactly one member of the duplicate-free list, and the two cases are disjoint.
theorem mixedNonconstantRepresentatives (t : T) (fr : free t) :
    DistinctX (reducedList t) ∧ t ∈ reducedList t ∧
    (∀ u ∈ reducedList t, Nonconstant (ev u) ∧ ∃ f, Rival t f ∧ ∀ w, f w = ev u w) ∧
    (∀ u v, u ∈ reducedList t → v ∈ reducedList t → (∀ w, ev u w = ev v w) → u = v) ∧
    ∀ f, Rival t f → (∃ b, ∀ w, f w = b) ∨ ∃ u ∈ reducedList t, ∀ w, f w = ev u w := by
  exact ⟨distinctRed t fr, referenceInReduced t, fun u hu =>
    ⟨both (redFree _ _ hu fr), reducedRealized _ _ hu⟩, fun u v => reducedSemanticInjective t u v fr,
    fun f => reduceRival t f⟩

-- Both constant functions are mixed rivals. The reference is nonconstant and
-- occupies one slot. Thus the count excluding it is redCount + 2 - 1.
def mixedRivalTotals : List Nat := ([1,2,3,4,5] : List Nat).map fun n =>
    (orderedRefs n n).length * ((5^n - 1)/2 + 1)

theorem reducedCardinality (t : T) : redCount t = (5^(leaves t)-1)/2 := by
  have h := redCountClosed t
  omega

theorem mixedRivalTotalsReported : mixedRivalTotals = [3,26,504,12520,350112] := by
  decide

theorem manuscriptRivalGrandTotals :
    (signedRivalCounts.foldl Nat.add 0, mixedRivalTotals.foldl Nat.add 0) = (119807, 363165) := by
  decide

#print axioms manuscriptRivalGrandTotals
#print axioms reducedCardinality
#print axioms mixedNonconstantRepresentatives
#print axioms mixedRivalTotalsReported
end E58

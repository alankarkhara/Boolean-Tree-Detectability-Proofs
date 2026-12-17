import Finite
namespace E58
open T

def sepStuck (t : T) (s : List W) :=
  ∀ f, Stuck t f → (∀ w ∈ s, ev t w = f w) → ∀ w, ev t w = f w

def assign (i : Nat) (z : Bool) (w : W) : W := fun j => if j = i then z else w j

theorem unchanged {t : T} {i : Nat} (hi : ¬ uses i t) (z : Bool) (w : W) :
    ∀ j, uses j t → assign i z w j = w j := by
  intro j hj
  have h : j ≠ i := by intro e; subst j; exact hi hj
  simp [assign,h]

def differentRows (t : T) : List W → Prop
 | [] => True
 | w :: ws => (∀ v ∈ ws, ∃ j, uses j t ∧ w j ≠ v j) ∧ differentRows t ws

theorem differentLift (t : T) (s : List W) (i : Nat) (fresh : ¬ uses i t)
    (ds : differentRows t s) :
    differentRows (node true t (lit i true)) (s.map (assign i true)) := by
  induction s with
  | nil => trivial
  | cons a xs ih =>
    refine ⟨?_,ih ds.2⟩
    intro v hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,hd⟩ := ds.1 y hy
    exact ⟨j,Or.inl hj,by rwa [unchanged fresh true a j hj,unchanged fresh true y j hj]⟩

theorem fiveDifferent : differentRows ref five := by
  simp only [five,differentRows,List.mem_cons,List.not_mem_nil,or_false,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · intro v h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨0,by simp [ref,uses],by decide⟩
    · exact ⟨0,by simp [ref,uses],by decide⟩
    · exact ⟨1,by simp [ref,uses],by decide⟩
    · exact ⟨2,by simp [ref,uses],by decide⟩
  · intro v h
    rcases h with rfl|rfl|rfl
    · exact ⟨1,by simp [ref,uses],by decide⟩
    · exact ⟨0,by simp [ref,uses],by decide⟩
    · exact ⟨0,by simp [ref,uses],by decide⟩
  · intro v h
    rcases h with rfl|rfl
    · exact ⟨0,by simp [ref,uses],by decide⟩
    · exact ⟨0,by simp [ref,uses],by decide⟩
  · refine ⟨?_,fun _ h => h.elim,trivial⟩
    intro v h
    subst v
    exact ⟨1,by simp [ref,uses],by decide⟩

theorem liftSeparation (t : T) (s : List W) (i : Nat)
    (fresh : ¬ uses i t) (sv : valid t s) (sk : sepStuck t s)
    (bad : ¬ robust t s) (ds : differentRows t s) :
    ∃ r, r.length = s.length + 1 ∧
      valid (node true t (lit i true)) r ∧
      sepStuck (node true t (lit i true)) r ∧
      ¬ robust (node true t (lit i true)) r ∧
      differentRows (node true t (lit i true)) r := by
  have lab (b : Bool) (hb : 0 < n s t b) : ∃ w ∈ s, ev t w = b := by
    unfold n at hb
    cases e : s.filter (fun x => ev t x == b) with
    | nil => rw [e] at hb; exact (Nat.not_lt_zero 0 hb).elim
    | cons w ws =>
      have m : w ∈ s.filter (fun x => ev t x == b) := by rw [e]; simp
      simpa using (show ∃ x ∈ s, ev t x = b from
        ⟨w,(List.mem_filter.mp m).1,by simpa using (List.mem_filter.mp m).2⟩)
  obtain ⟨p,mp,ep⟩ := lab true sv.1
  obtain ⟨q,mq,eq⟩ := lab false sv.2.1
  let r := assign i false p :: s.map (assign i true)
  let T' := node true t (lit i true)
  have mem (w : W) (h : w ∈ s) : assign i true w ∈ r :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem _ h)
  have extra : assign i false p ∈ r := by simp [r]
  have old (b : Bool) (w : W) : ev t (assign i b w) = ev t w :=
    locality (self t) _ _ (unchanged fresh b w)
  have t1 (w : W) : ev T' (assign i true w) = ev t w := by
    change g true (ev t (assign i true w)) ((assign i true w i) == true) = ev t w
    rw [old]
    simp [assign,g]
  have t0 : ev T' (assign i false p) = false := by simp [T',ev,g,assign]
  refine ⟨r,by simp [r] <;> omega, ⟨posLab (mem p mp) ((t1 p).trans ep), posLab extra t0, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu ok w
    cases hu with
    | @join _ _ l _ _ root al ar =>
      cases ar with
      | leaf _ _ sign =>
        have rows (x : W) (hx : x ∈ s) : ev t x = g root (ev l x) sign := by
          have z := ok _ (mem x hx)
          rw [t1] at z
          change ev t x = g root (ev l (assign i true x)) ((assign i true x i) == sign) at z
          rw [locality al _ _ (unchanged fresh true x)] at z
          simpa [assign] using z
        have add : false = g root (ev l p) (!sign) := by
          have z := ok _ extra
          rw [t0] at z
          change false = g root (ev l (assign i false p)) ((assign i false p i) == sign) at z
          rw [locality al _ _ (unchanged fresh false p)] at z
          simpa [assign] using z
        have choices : root = true ∧ sign = true := by
          have pp := rows p mp
          have qq := rows q mq
          rw [ep] at pp
          rw [eq] at qq
          revert pp qq add
          cases root <;> cases sign <;> cases ev l p <;> cases ev l q <;> decide
        obtain ⟨rfl,rfl⟩ := choices
        have L := sv.2.2 _ al (by intro x hx; simpa [g] using rows x hx)
        simp [T', ev, L]
  · intro f hf ok w
    cases hf with
    | cut _ b =>
      have z := ok _ (mem p mp)
      rw [t1,ep] at z
      exact False.elim (Bool.false_ne_true ((t0.symm.trans (ok _ extra)).trans z.symm))
    | @join _ _ l b _ al ar =>
      have sEmbed {t : T} {f : W → Bool} (a : Stuck t f) : Rival t f := by
        induction a with
        | leaf i s => exact .leaf i s s
        | cut t z => exact .const t z
        | join c _ _ il ir => exact .join c c il ir
      have left (z : Bool) (x : W) : l (assign i z x) = l x :=
        loc (sEmbed al) _ _ (unchanged fresh z x)
      cases ar with
      | leaf =>
        have L := sk _ al (by
          intro x hx
          have z := ok _ (mem x hx)
          rw [t1] at z
          change ev t x = g true (l (assign i true x)) ((assign i true x i) == true) at z
          rw [left] at z
          simpa [g,assign] using z)
        simp [T',ev,L]
      | cut _ z =>
        have pp := ok _ (mem p mp)
        rw [t1,ep] at pp
        change true = g true (l (assign i true p)) z at pp
        rw [left] at pp
        have lp : l p = true := (pairTrue _ _ pp.symm).1
        have zz : z = true := (pairTrue _ _ pp.symm).2
        have k := ok _ extra
        rw [t0] at k
        change false = g true (l (assign i false p)) z at k
        rw [left,lp,zz] at k
        exact False.elim (Bool.false_ne_true k)
  · intro rr
    apply bad
    refine ⟨sv.1,sv.2.1,?_⟩
    intro f hf a w
    let f' : W → Bool := fun x => g true (f x) (ev (lit i true) x)
    have agree : ∀ x ∈ r, ev T' x = f' x := by
      intro x hx
      simp only [r,List.mem_cons,List.mem_map] at hx
      rcases hx with rfl|⟨y,hy,rfl⟩
      · simp [t0,f',ev,g,assign]
      · rw [t1, a y hy]
        change f y = g true (f (assign i true y)) ((assign i true y i) == true)
        rw [loc hf _ _ (unchanged fresh true y)]
        simp [g,assign]
    have e := rr.2.2 f' (.join true true hf (.leaf i true true)) agree (assign i true w)
    rw [t1] at e
    change ev t w = g true (f (assign i true w)) ((assign i true w i) == true) at e
    rw [loc hf _ _ (unchanged fresh true w)] at e
    simpa [g,assign] using e

  · refine ⟨?_, differentLift t s i fresh ds⟩
    intro v hv
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨i, Or.inr rfl, by simp [assign]⟩

theorem allLargerArity (k : Nat) :
    ∃ t : T, ∃ s : List W, free t ∧ leaves t = k + 4 ∧
      (∀ i, uses i t → i < k + 4) ∧ s.length = k + 5 ∧
      valid t s ∧ sepStuck t s ∧ ¬ robust t s ∧ differentRows t s := by
  induction k with
  | zero =>
    refine ⟨ref,five,by simp [ref,free,uses],rfl,?_,rfl,signedPass,stuckPass,miss,fiveDifferent⟩
    intro i h
    simp [ref,uses] at h
    rcases h with (h | h) | (h | h) <;> subst i <;> decide
  | succ k ih =>
    obtain ⟨t,s,ft,lt,bound,ls,vs,ks,ms,ds⟩ := ih
    have fresh : ¬ uses (k+4) t := fun h => Nat.lt_irrefl _ (bound _ h)
    obtain ⟨r,lr,vr,kr,mr,dr⟩ := liftSeparation t s (k+4) fresh vs ks ms ds
    refine ⟨node true t (lit (k+4) true),r,⟨ft,trivial,?_⟩,?_,?_,?_,vr,kr,mr,dr⟩
    · intro i h e
      have ei : i = k + 4 := e
      subst i
      exact fresh h
    · simp [leaves,lt] <;> omega
    · intro i h
      change uses i t ∨ i = k+4 at h
      rcases h with h|rfl
      · have z := bound i h
        omega
      · omega
    · omega
theorem theoremSix (arity : Nat) (h : 4 ≤ arity) :
    ∃ t : T, ∃ s : List W, free t ∧ leaves t = arity ∧
      (∀ i, uses i t → i < arity) ∧ s.length = arity + 1 ∧
      valid t s ∧ sepStuck t s ∧ ¬ robust t s ∧ differentRows t s := by
  obtain ⟨t,s,ft,lt,bt,ls,vs,ks,ms,ds⟩ := allLargerArity (arity - 4)
  exact ⟨t,s,ft,by omega,fun i e => by have z := bt i e; omega,
    by omega,vs,ks,ms,ds⟩
#print axioms allLargerArity
#print axioms theoremSix
end E58

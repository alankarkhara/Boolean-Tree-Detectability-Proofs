import Rename
import SmallArity

namespace E58
open T

def exchange (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem exchangeInv (a b x : Nat) : exchange a b (exchange a b x) = x := by
  by_cases h : a = b
  · subst b
    by_cases t : x = a <;> simp [exchange,t]
  · by_cases p : x = a
    · subst x; simp [exchange,h,Ne.symm h]
    · by_cases q : x = b
      · subst x; simp [exchange,p]
      · simp [exchange,p,q]

structure CoordinateBijection where
  f : Nat → Nat
  r : Nat → Nat
  left : ∀ x, r (f x) = x
  right : ∀ x, f (r x) = x

def coordinateId : CoordinateBijection := ⟨id,id,fun _=>rfl,fun _=>rfl⟩

def place (p : CoordinateBijection) (i j : Nat) : CoordinateBijection :=
  ⟨fun x => exchange (p.f i) j (p.f x),
   fun x => p.r (exchange (p.f i) j x),
   fun x => by simp only [exchangeInv,p.left],
   fun x => by simp only [p.right,exchangeInv]⟩

theorem place_here (p : CoordinateBijection) (i j : Nat) : (place p i j).f i = j := by
  simp [place,exchange]

theorem place_keep (p : CoordinateBijection) (i j x : Nat)
    (h : x ≠ i) (hx : p.f x ≠ j) : (place p i j).f x = p.f x := by
  have he : p.f x ≠ p.f i := fun e => h (by
    have q := congrArg p.r e
    simpa only [p.left] using q)
  simp [place,exchange,he,hx]

theorem arrangeFour (i j k m : Nat)
    (ij : i ≠ j) (ik : i ≠ k) (im : i ≠ m)
    (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m) :
    ∃ p : CoordinateBijection, p.f i = 0 ∧ p.f j = 1 ∧ p.f k = 2 ∧ p.f m = 3 := by
  let a := place coordinateId i 0
  let b := place a j 1
  let c := place b k 2
  let d := place c m 3
  have ai : a.f i = 0 := place_here _ _ _
  have bi : b.f i = 0 := (place_keep a j 1 i ij (by rw [ai]; decide)).trans ai
  have bj : b.f j = 1 := place_here _ _ _
  have ci : c.f i = 0 := (place_keep b k 2 i ik (by rw [bi]; decide)).trans bi
  have cj : c.f j = 1 := (place_keep b k 2 j jk (by rw [bj]; decide)).trans bj
  have ck : c.f k = 2 := place_here _ _ _
  exact ⟨d,(place_keep c m 3 i im (by rw [ci]; decide)).trans ci,
    (place_keep c m 3 j jm (by rw [cj]; decide)).trans cj,
    (place_keep c m 3 k km (by rw [ck]; decide)).trans ck, place_here _ _ _⟩

def canonicalAlternating (b : Bool) : T :=
  node b (node (!b) (lit 0 true) (lit 1 true))
    (node (!b) (lit 2 true) (lit 3 true))

theorem normalizeAlternating (b : Bool) (i j k m : Nat) (si sj sk sm : Bool)
    (fr : free (node b (node (!b) (lit i si) (lit j sj)) (node (!b) (lit k sk) (lit m sm)))) :
    ∃ p : CoordinateBijection, ∃ c d : Nat → Bool,
      (∀ y, d (p.f y) = c y) ∧ (∀ y, c (p.r y) = d y) ∧
      renamed p.f c (node b (node (!b) (lit i si) (lit j sj))
                           (node (!b) (lit k sk) (lit m sm))) = canonicalAlternating b := by
  obtain ⟨⟨_,_,sepL⟩,⟨_,_,sepR⟩,sep⟩ := fr
  have ij : i ≠ j := sepL i rfl
  have km : k ≠ m := sepR k rfl
  have ik : i ≠ k := fun h => sep i (Or.inl rfl) (Or.inl h)
  have im : i ≠ m := fun h => sep i (Or.inl rfl) (Or.inr h)
  have jk : j ≠ k := fun h => sep j (Or.inr rfl) (Or.inl h)
  have jm : j ≠ m := fun h => sep j (Or.inr rfl) (Or.inr h)
  obtain ⟨p,pi,pj,pk,pm⟩ := arrangeFour i j k m ij ik im jk jm km
  let c : Nat → Bool := fun x =>
    if x = i then !si else if x = j then !sj else if x = k then !sk else !sm
  refine ⟨p,c,fun y => c (p.r y),fun y => by simp only [p.left],fun _ => rfl,?_⟩
  simp [renamed,canonicalAlternating,pi,pj,pk,pm,c,Ne.symm ij,Ne.symm ik,Ne.symm im,
    Ne.symm jk,Ne.symm jm,Ne.symm km]

theorem fourLeafNoSmallGapOfCanonical
    (base : ∀ (b : Bool) (s : List W), s.length ≤ 4 →
      valid (canonicalAlternating b) s → stuckDetects (canonicalAlternating b) s →
      robust (canonicalAlternating b) s)
    (t : T) (fr : free t) (ht : leaves t = 4)
    (s : List W) (hsz : s.length ≤ 4) (hv : valid t s) (hk : stuckDetects t s) :
    robust t s := by
  let _ := Classical.propDecidable
  by_cases h : robust t s
  · exact h
  · have nr : ¬ reuse t := fun a => h (a s hv hk)
    obtain ⟨b,i,si,j,sj,k,sk,m,sm,rfl⟩ := (fourLeafGapIffAlternating t fr ht).mp nr
    obtain ⟨p,c,d,cd,dc,normalized⟩ := normalizeAlternating b i j k m si sj sk sm fr
    have tr := renameSuiteIffs p.f p.r c d p.left cd p.right dc (node b (node (!b) (lit i si) (lit j sj)) (node (!b) (lit k sk) (lit m sm))) s
    apply tr.2.2.1.mp
    rw [normalized]
    apply base b _ (by rw [tr.2.2.2]; exact hsz)
    · rw [← normalized]
      exact tr.1.mpr hv
    · rw [← normalized]
      exact tr.2.1.mpr hk

#print axioms fourLeafNoSmallGapOfCanonical
end E58

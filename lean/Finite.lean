import Universal
namespace E58
open T
def vars : T → List Nat
 | lit i _ => [i]
 | node _ l r => vars l ++ vars r
theorem memApp {α : Type} {x : α} {s r : List α} : x ∈ s++r ↔ x ∈ s ∨ x ∈ r := by
 induction s with
 | nil => simp
 | cons a s ih => simp [ih,or_assoc]
theorem listed (t : T) (i : Nat) (h : uses i t) : i ∈ vars t := by
 induction t with
 | lit => simp [vars]; exact h
 | node _ _ _ a b => exact memApp.mpr (Or.imp a b h)
theorem reps (L : List Nat) (D : W → Prop) :
 ∃ s : List W, (∀ w ∈ s, D w) ∧ ∀ w, D w → ∃ x ∈ s, ∀ i ∈ L, x i=w i := by
 induction L generalizing D with
 | nil =>
   by_cases a : ∃ w, D w
   · obtain ⟨w,h⟩ := a
     exact ⟨[w],by simp [h],fun _ _ => ⟨w,by simp,by simp⟩⟩
   · exact ⟨[],by simp,fun w h => False.elim (a ⟨w,h⟩)⟩
 | cons i L ih =>
   obtain ⟨s,a,b⟩ := ih (fun w => D w ∧ w i=true)
   obtain ⟨r,c,d⟩ := ih (fun w => D w ∧ w i=false)
   refine ⟨s++r,?_,?_⟩
   · intro w h
     exact (memApp.mp h).elim (fun j => (a w j).1) (fun j => (c w j).1)
   · intro w h
     cases e : w i with
     | true =>
       obtain ⟨x,p,q⟩ := b w ⟨h,e⟩
       exact ⟨x,memApp.mpr (.inl p),by simp [q,(a x p).2,e]; exact q⟩
     | false =>
       obtain ⟨x,p,q⟩ := d w ⟨h,e⟩
       exact ⟨x,memApp.mpr (.inr p),by simp [q,(c x p).2,e]; exact q⟩
def reuse (t : T) := ∀ s, valid t s →
 (∀ f, Stuck t f → (∀ w ∈ s, ev t w=f w) → ∀ w, ev t w=f w) → robust t s
theorem posLab {s : List W} {t : T} {b : Bool} {x : W} (m : x ∈ s) (e : ev t x=b) : 0<n s t b := by
 have j : x ∈ s.filter (fun w => ev t w == b) := List.mem_filter.mpr ⟨m,by simp [e]⟩
 unfold n
 generalize (List.filter _ s) = ys at j ⊢
 cases ys <;> simp_all
theorem bridge (t : T) (h : free t) : reuse t ↔ Safe t := by
 constructor
 · intro re D d f a eq
   obtain ⟨s,p,q⟩ := reps (vars t) D
   have pass : Pass t (fun w => w ∈ s) := by
     intro u k e
     apply d u k
     intro w hw
     obtain ⟨x,m,j⟩ := q w hw
     have z : ∀ i, uses i t → x i=w i := fun i k => j i (listed t i k)
     have u' : Rival t u := by
       rcases k with ⟨v,g,rfl⟩|k
       · exact embed g
       · clear d p q e h z a eq re j
         induction k with
         | leaf => constructor
         | cut => constructor
         | join b _ _ i j => exact .join b b i j
     exact (loc u' x w z).symm.trans ((e x m).trans (locality (self t) x w z))
   have cnt (b : Bool) : 0<n s t b := by
     obtain ⟨x,m,j⟩ := labels h pass b
     exact posLab m j
   have ok : valid t s := ⟨cnt true,cnt false,fun u k e w =>
     (pass _ (.inl ⟨u,k,rfl⟩) (fun x m => (e x m).symm) w).symm⟩
   have rr := re s ok (fun u k e w => (pass _ (.inr k) (fun x m => (e x m).symm) w).symm)
   exact fun w => (rr.2.2 f a (fun x m => (eq x (p x m)).symm) w).symm
 · intro safe s v k
   refine ⟨v.1,v.2.1,?_⟩
   have pp : Pass t (fun w => w ∈ s) := by
     intro f a e w
     rcases a with ⟨u,p,rfl⟩|p
     · exact (v.2.2 u p (fun x m => (e x m).symm) w).symm
     · exact (k f p (fun x m => (e x m).symm) w).symm
   exact fun f a e w => (safe _ pp f a (fun x m => (e x m).symm) w).symm
theorem theoremSeven (t : T) (h : free t) :
 (reuse t ↔ linearTree t) ∧ (reuse t ↔ need t true + need t false = leaves t + 1) := by
 rw [bridge t h]
 exact universal t h
#print axioms theoremSeven
end E58

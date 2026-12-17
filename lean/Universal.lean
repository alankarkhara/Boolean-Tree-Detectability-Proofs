import Narrow
namespace E58
open T
set_option maxHeartbeats 5000000
variable {t l r : T} {b c : Bool} {f u v : W → Bool} {C : W → W → Prop}
def rows (l : T) (C : W → W → Prop) (w : W) := ∃ x y, C x y ∧ w=merge l (x,y)
def fits (b c : Bool) (l r : T) (C : W → W → Prop) (u v : W → Bool) :=
 ∀ x y, C x y → g c (u x) (v y) = g b (ev l x) (ev r y)
theorem liftPass (h : free (node b l r))
 (two : ∀ z, ∃ x y, C x y ∧ g b (ev l x) (ev r y)=z)
 (test : ∀ u v, ((∃ s t, Same l s ∧ Same r t ∧ u=ev s ∧ v=ev t) ∨ (Stuck l u ∧ Stuck r v)) →
    fits b b l r C u v → ∀ x y, g b (u x) (v y) = g b (ev l x) (ev r y))
 (sw : ∀ s t, Same l s → Same r t → fits b (!b) l r C (ev s) (ev t) → False) :
 Pass (node b l r) (rows l C) := by
 intro f hf e
 have p (x y : W) (k : C x y) : f (merge l (x,y)) = g b (ev l x) (ev r y) :=
   (e _ ⟨x,y,k,rfl⟩).trans (combined h.2.2 (embed (self l)) (embed (self r)) _ _)
 rcases hf with ⟨s,a,rfl⟩|a
 · cases a with
   | @join _ _ s t _ c A B =>
     have fit : fits b c l r C (ev s) (ev t) := fun x y k =>
       (combined h.2.2 (embed A) (embed B) (x,y) c).symm.trans (p x y k)
     by_cases z : c=b
     · subst c
       exact fun w => test _ _ (.inl ⟨s,t,A,B,rfl,rfl⟩) fit w w
     · rw [opp z] at fit
       exact False.elim (sw s t A B fit)
 · cases a with
   | cut _ z =>
     obtain ⟨x,y,k,j⟩ := two (!z)
     have o : z=(!z) := (p x y k).trans j
     simp at o
   | @join _ _ u v _ A B =>
     have emb {t : T} {f : W → Bool} (a : Stuck t f) : Rival t f := by
       induction a with
       | leaf => constructor
       | cut => constructor
       | join b _ _ i j => exact .join b b i j
     have fit : fits b b l r C u v := fun x y k =>
       (combined h.2.2 (emb A) (emb B) (x,y) b).symm.trans (p x y k)
     exact fun w => test _ _ (.inr ⟨A,B⟩) fit w w
theorem expose (h : free (node b l r)) (s : Safe (node b l r)) (p : Pass (node b l r) (rows l C))
 (a : Rival l u) (d : Rival r v) (e : fits b c l r C u v) : ∀ x y, g c (u x) (v y)=g b (ev l x) (ev r y) := by
 have m := s _ p _ (.join b c a d) (by
    rintro _ ⟨x,y,k,rfl⟩
    exact (combined h.2.2 a d _ _).trans ((e x y k).trans (combined h.2.2 (embed (self l)) (embed (self r)) (x,y) b).symm))
 intro x y
 exact (combined h.2.2 a d (x,y) c).symm.trans ((m _).trans (combined h.2.2 (embed (self l)) (embed (self r)) _ _))
theorem za (b x : Bool) : g (!b) b x = b := by cases b <;> cases x <;> rfl
theorem zb (b x : Bool) : g (!b) x b = b := by cases b <;> cases x <;> rfl
theorem gc (b x : Bool) : g b x (!b) = !b := by cases b <;> cases x <;> rfl
theorem forkFail (h : free (node b l r)) (s : Safe (node b l r)) (nl : ¬uniform b l) (nr : ¬uniform b r) : False := by
 obtain ⟨u,A,up,⟨x,hx⟩,⟨i,li,ui⟩,no⟩ := narrow h.1 nl
 obtain ⟨v,B,vp,⟨y,hy⟩,⟨j,rj,vj⟩,_⟩ := narrow h.2.1 nr
 obtain ⟨m,lm⟩ := both h.1 (!b)
 obtain ⟨n,rn⟩ := both h.2.1 (!b)
 have um : u m=(!b) := opp (by intro k; have o := up m k; simp [lm] at o)
 have vn : v n=(!b) := opp (by intro k; have o := vp n k; simp [rn] at o)
 have lx := up x hx
 have ry := vp y hy
 let C := fun a d => g (!b) (u a) (v d)=g b (ev l a) (ev r d)
 have p : Pass (node b l r) (rows l C) := by
   apply liftPass h
   · intro z
     by_cases e : z=b
     · exact ⟨x,y,by simp [C,hx,hy,lx,ry,za,gn],by simp [e,lx,ry,gn]⟩
     · exact ⟨m,n,by simp [C,um,vn,lm,rn,gn,gz],by simp [opp e,lm,gz]⟩
   · intro f k _ fit
     have fl (a : W) (q : ev l a=b) : f a=b := by
       have t := fit a y (by simp [C,q,hy,ry,zb,gn])
       rw [q,ry,gn] at t
       exact ((ga ..).mp t).1
     have kr (a : W) (q : ev r a=b) : k a=b := by
       have t := fit x a (by simp [C,q,hx,lx,za,gn])
       rw [q,lx,gn] at t
       exact ((ga ..).mp t).2
     intro a d
     have ea : f a=ev l a := by
       by_cases q : ev l a=b
       · exact (fl a q).trans q.symm
       have z := opp (fun e => q (up a e))
       have t := fit a j (by simp [C,z,vj,opp q,gn,gz])
       rwa [kr j rj,gr,rj,gr] at t
     have ed : k d=ev r d := by
       by_cases q : ev r d=b
       · exact (kr d q).trans q.symm
       have z := opp (fun e => q (vp d e))
       have t := fit i d (by simp [C,z,ui,opp q,gn,gc])
       rwa [fl i li,gn,li,gn] at t
     rw [ea,ed]
   · intro F G a _ fit
     apply no F a
     intro w
     by_cases e : u w=b
     · have q := fit m j (by simp [C,um,vj,lm,gn,gz])
       rw [lm,gz] at q
       have z := ((ga ..).mp q).2
       have t := fit w j (by simp [C,e,up w e,rj,za,gn])
       rw [z,gr,up w e,rj,gn] at t
       exact t.trans e.symm
     · have q := fit w n (by simp [C,opp e,vn,rn,gn,gc])
       rw [rn,gc] at q
       exact ((ga ..).mp q).1.trans (opp e).symm
 have q := expose (c:= !b) h s p A B (fun _ _ e => e) i j
 simp [ui,vj,li,rj,gn] at q
theorem productPass {D E : W → Prop} (h : free (node b l r)) (d : Pass l D) (e : Pass r E) :
 Pass (node b l r) (rows l (fun x y => D x ∧ E y)) := by
 obtain ⟨x,dx,lx⟩ := labels h.1 d b
 obtain ⟨y,ey,ry⟩ := labels h.2.1 e b
 apply liftPass h
 · intro z
   obtain ⟨w,dw,lw⟩ := labels h.1 d z
   exact ⟨w,y,⟨dw,ey⟩,by rw [lw,ry,gr]⟩
 · intro a k rel fit
   have p := fit x y ⟨dx,ey⟩
   rw [lx,ry,gn] at p
   obtain ⟨ax,ky⟩ := (ga ..).mp p
   have f (w : W) (dw : D w) : a w=ev l w := by
     simpa only [ky,ry,gr] using fit w y ⟨dw,ey⟩
   have j (w : W) (ew : E w) : k w=ev r w := by
     simpa only [ax,lx,gn] using fit x w ⟨dx,ew⟩
   intro i o
   rcases rel with ⟨s,t,A,B,rfl,rfl⟩|⟨A,B⟩
   · rw [d _ (.inl ⟨_,A,rfl⟩) f i,e _ (.inl ⟨_,B,rfl⟩) j o]
   · rw [d _ (.inr A) f i,e _ (.inr B) j o]
 · intro F G _ _ fit
   obtain ⟨i,di,li⟩ := labels h.1 d (!b)
   obtain ⟨j,ej,rj⟩ := labels h.2.1 e (!b)
   have p := fit i y ⟨di,ey⟩
   have q := fit x j ⟨dx,ej⟩
   have z := fit x y ⟨dx,ey⟩
   rw [li,gz] at p
   rw [rj,gc] at q
   rw [((ga ..).mp q).1,((ga ..).mp p).2,gn,lx,ry,gn] at z
   simp at z
theorem needed (h : free t) (s : Safe t) : linearTree t := by
 induction t with
 | lit => trivial
 | node b l r il ir =>
   refine ⟨il h.1 ?_,ir h.2.1 ?_,?_⟩
   · intro D d u a e w
     have p : Pass r (fun _ => True) := fun _ _ eq y => eq y trivial
     obtain ⟨y,ry⟩ := both h.2.1 b
     have q := expose (c:=b) h s (productPass h d p) a (embed (self r))
       (fun x _ k => by rw [e x k.1]) w y
     simpa [ry,gr] using q
   · intro D d v a e w
     have p : Pass l (fun _ => True) := fun _ _ eq y => eq y trivial
     obtain ⟨x,lx⟩ := both h.1 b
     have q := expose (c:=b) h s (productPass h p d) (embed (self l)) a
       (fun _ y k => by rw [e y k.2]) x w
     simpa [lx,gn] using q
   · by_cases a : uniform b l
     · exact .inl a
     · exact .inr (Classical.byContradiction (forkFail h s a))
theorem universal (t : T) (h : free t) :
 (Safe t ↔ linearTree t) ∧ (Safe t ↔ need t true + need t false = leaves t + 1) := by
 have a : Safe t ↔ linearTree t := ⟨needed h,safeTree h⟩
 exact ⟨a,a.trans (forkCount t).2.symm⟩
#print axioms universal
end E58

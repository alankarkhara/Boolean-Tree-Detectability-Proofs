import Cover
namespace E58
open T
set_option maxHeartbeats 4000000
variable {t l r : T} {b c : Bool} {f u v : W → Bool}
def Tight (b : Bool) (t : T) (u : W → Bool) :=
 Rival t u ∧ (∀ x, u x=b → ev t x=b) ∧ (∃ x, u x=b) ∧
 (∃ x, ev t x=b ∧ u x=(!b)) ∧
 (∀ s, Same t s → (∀ x, ev s x=u x) → False)
theorem sf {s : T} (h : free t) (a : Same t s) (z : Bool) : ∃ x, ev s x=z := by
 induction a generalizing z with
 | leaf i _ v => exact ⟨fun _ => if z then v else !v,by cases z <;> cases v <;> rfl⟩
 | @join l r u v b c a d il ir =>
   obtain ⟨x,hx⟩ := il h.1 z
   obtain ⟨y,hy⟩ := ir h.2.1 z
   obtain ⟨w,_,_,p,q⟩ := mix h.2.2 a d x y
   exact ⟨w,by simp only [ev,p,q,hx,hy]; cases c <;> cases z <;> rfl⟩
theorem pair (h : free (node b l r)) (a : Rival l u) (d : Rival r v) (x y : W) :
 ∃ w, ev l w=ev l x ∧ ev r w=ev r y ∧ u w=u x ∧ v w=v y := by
 refine ⟨merge l (x,y),?_,?_,?_,?_⟩
 · exact loc (embed (self l)) _ _ (by intro i hi; simp [merge,hi])
 · exact loc (embed (self r)) _ _ (by intro i hi; simp [merge,show ¬uses i l from fun z => h.2.2 i z hi])
 · exact loc a _ _ (by intro i hi; simp [merge,hi])
 · exact loc d _ _ (by intro i hi; simp [merge,show ¬uses i l from fun z => h.2.2 i z hi])
theorem narrow (h : free t) (n : ¬uniform b t) : ∃ u, Tight b t u := by
 induction t with
 | lit => exact False.elim (n trivial)
 | node c l r il ir =>
   by_cases e : b=c
   · subst c
     by_cases a : uniform b l
     · obtain ⟨v,d,k,⟨x,hx⟩,⟨y,hy,j⟩,no⟩ := ir h.2.1 (fun z => n ⟨rfl,a,z⟩)
       obtain ⟨m,hm⟩ := both h.1 b
       refine ⟨_,.join b b (embed (self l)) d,?_,?_,?_,?_⟩
       · intro w p
         obtain ⟨p,q⟩ := (ga ..).mp p
         exact (ga ..).mpr ⟨p,k w q⟩
       · obtain ⟨w,p,_,_,q⟩ := pair h (embed (self l)) d m x
         exact ⟨w,(ga ..).mpr ⟨p.trans hm,q.trans hx⟩⟩
       · obtain ⟨w,p,q,_,z⟩ := pair h (embed (self l)) d m y
         exact ⟨w,(ga ..).mpr ⟨p.trans hm,q.trans hy⟩,by simp [p,hm,z,j,gn]⟩
       · intro s hs eq
         cases hs with
         | @join _ _ U V _ g' A B =>
           have p (w : W) : g g' (ev U m) (ev V w) = v w := by
             have z := eq (merge l (m,w))
             simp only [ev,combined h.2.2 (embed A) (embed B),combined h.2.2 (embed (self l)) d,hm,gn] at z
             exact z
           by_cases z : ev U m=g'
           · exact no V B (by intro w; simpa [z,gn] using p w)
           · have i := p x
             have o := p y
             rw [opp z,gz,hx] at i
             rw [opp z,gz,j,i] at o
             simp at o
     · obtain ⟨u,d,k,⟨x,hx⟩,⟨y,hy,j⟩,no⟩ := il h.1 a
       obtain ⟨m,hm⟩ := both h.2.1 b
       refine ⟨_,.join b b d (embed (self r)),?_,?_,?_,?_⟩
       · intro w p
         obtain ⟨p,q⟩ := (ga ..).mp p
         exact (ga ..).mpr ⟨k w p,q⟩
       · obtain ⟨w,_,p,q,_⟩ := pair h d (embed (self r)) x m
         exact ⟨w,(ga ..).mpr ⟨q.trans hx,p.trans hm⟩⟩
       · obtain ⟨w,q,p,z,_⟩ := pair h d (embed (self r)) y m
         exact ⟨w,(ga ..).mpr ⟨q.trans hy,p.trans hm⟩,by simp [p,hm,z,j,gr]⟩
       · intro s hs eq
         cases hs with
         | @join _ _ U V _ g' A B =>
           have p (w : W) : g g' (ev U w) (ev V m) = u w := by
             have z := eq (merge l (w,m))
             simp only [ev,combined h.2.2 (embed A) (embed B),combined h.2.2 d (embed (self r)),hm,gr] at z
             exact z
           by_cases z : ev V m=g'
           · exact no U A (by intro w; simpa [z,gr] using p w)
           · have i := p x
             have o := p y
             rw [opp z,hx] at i
             rw [opp z,j] at o
             cases g' <;> simp [g] at i o <;> simp_all
   · rw [opp (Ne.symm e)] at h ⊢
     obtain ⟨x,hx⟩ := both h.2.1 b
     obtain ⟨y,hy⟩ := both h.2.1 (!b)
     obtain ⟨m,hm⟩ := both h.1 b
     refine ⟨_,.join (!b) b (.const l b) (embed (self r)),?_,?_,?_,?_⟩
     · intro w p
       simp only [gn] at p
       simp only [ev,p]
       cases b <;> simp [g]
     · exact ⟨x,by simp [gn,hx]⟩
     · obtain ⟨w,p,q,_,_⟩ := pair h (embed (self l)) (embed (self r)) m y
       exact ⟨w,by simp only [ev,p,q,hm,hy]; cases b <;> rfl,by simp [gn,q,hy]⟩
     · intro s hs eq
       cases hs with
       | @join _ _ U V _ g' A B =>
         obtain ⟨z,hz⟩ := sf h.1 A (!g')
         have p (w : W) : (!g') = ev r w := by
           have t' := eq (merge l (z,w))
           simp only [ev,gn,combined h.2.2 (embed A) (embed B),hz,gz] at t'
           exact t'.trans (loc (embed (self r)) _ _ (by intro i hi; simp [merge,show ¬uses i l from fun a => h.2.2 i a hi]))
         have j := (p x).symm.trans (p y)
         simp [hx,hy] at j
#print axioms narrow
end E58

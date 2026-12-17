import Bridge
set_option maxHeartbeats 3000000
namespace E58
open T
-- align two nonempty lists, padding the shorter with its anchor
def align {α : Type} (a b : α) : List α → List α → List (α × α)
 | [], ys => ys.map (fun y => (a,y))
 | x::xs, [] => (x,b)::xs.map (fun t => (t,b))
 | x::xs, y::ys => (x,y)::align a b xs ys
theorem alen {α : Type} (a b : α) (xs ys : List α) :
 (align a b xs ys).length = max xs.length ys.length := by
 induction xs generalizing ys with
 | nil => simp [align]
 | cons x xs ih => cases ys <;> simp [align,ih] <;> omega
theorem amem {α : Type} (a b : α) (xs ys : List α) :
 (∀ x ∈ xs, ∃ y, (x,y) ∈ align a b xs ys) ∧
 (∀ y ∈ ys, ∃ x, (x,y) ∈ align a b xs ys) ∧
 (∀ p ∈ align a b xs ys, (p.1 = a ∨ p.1 ∈ xs) ∧ (p.2 = b ∨ p.2 ∈ ys)) := by
 induction xs generalizing ys with
 | nil => simp [align]; exact fun _ h => Or.inr h
 | cons x xs ih =>
   cases ys with
   | nil =>
     simp [align]
     exact ⟨⟨⟨b,Or.inl rfl⟩,fun z hz => ⟨b,Or.inr ⟨z,hz,rfl,rfl⟩⟩⟩,fun z hz => Or.inr (Or.inr hz)⟩
   | cons y ys =>
     obtain ⟨l,r,k⟩ := ih ys
     rw [align]
     constructor
     · intro z hz
       rcases List.mem_cons.mp hz with h|h
       · exact ⟨y,by simp [h]⟩
       · obtain ⟨w,m⟩ := l z h
         exact ⟨w,List.mem_cons_of_mem _ m⟩
     constructor
     · intro z hz
       rcases List.mem_cons.mp hz with h|h
       · exact ⟨x,by simp [h]⟩
       · obtain ⟨w,m⟩ := r z h
         exact ⟨w,List.mem_cons_of_mem _ m⟩
     · intro p hp
       rcases List.mem_cons.mp hp with h|h
       · simp [h]
       · obtain ⟨j,m⟩ := k p h
         exact ⟨j.imp_right (List.mem_cons_of_mem _),m.imp_right (List.mem_cons_of_mem _)⟩

def cert (t : T) (P : Bool → List W) :=
 (∀ z, (P z).length = need t z) ∧ (∀ z, ∃ w, w ∈ P z) ∧
 (∀ z, ∀ w ∈ P z, ev t w = z) ∧
 (∀ u, Same t u → (∀ z, ∀ w ∈ P z, ev u w = z) → t = u)
noncomputable def merge (l : T) (p : W × W) : W :=
 fun i => @ite Bool (uses i l) (Classical.propDecidable _) (p.1 i) (p.2 i)
theorem mergeEv {l r u v : T} (sep : ∀ i, uses i l → ¬uses i r)
 (al : Same l u) (ar : Same r v) (p : W × W) (c : Bool) :
 ev (node c u v) (merge l p) = g c (ev u p.1) (ev v p.2) := by
 rw [ev,locality al (merge l p) p.1 (by intro i hi; simp [merge,hi]),
   locality ar (merge l p) p.2 (by
     intro i hi
     have nh : ¬ uses i l := fun z => sep i z hi
     simp [merge,nh])]

theorem appmem {α : Type} {x : α} {xs ys : List α} : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
 induction xs with
 | nil => simp
 | cons a as ih => simp [ih,or_assoc]

theorem upper (t : T) (fr : free t) : ∃ P, cert t P := by
 induction t with
 | lit i s =>
   refine ⟨fun z => [fun _ => if s then z else !z],?_,?_,?_,?_⟩
   · intro z; rfl
   · intro z; simp
   · intro z w hw; simp at hw; subst w; cases s <;> cases z <;> rfl
   · intro u hu h
     cases hu with
     | leaf _ _ v =>
       have e := h true _ (by exact List.mem_cons_self _ _)
       cases s <;> cases v <;> simp_all [ev]
 | node b l r il ir =>
   obtain ⟨fl,fr',sep⟩ := fr
   obtain ⟨P,lenP,neP,okP,detP⟩ := il fl
   obtain ⟨Q,lenQ,neQ,okQ,detQ⟩ := ir fr'
   obtain ⟨a,as',ha⟩ : ∃ a as', P b = a :: as' := by
     obtain ⟨w,hw⟩ := neP b
     cases h : P b with
     | nil => simp [h] at hw
     | cons => exact ⟨_,_,rfl⟩
   obtain ⟨d,ds,hd⟩ : ∃ d ds, Q b = d :: ds := by
     obtain ⟨w,hw⟩ := neQ b
     cases h : Q b with
     | nil => simp [h] at hw
     | cons => exact ⟨_,_,rfl⟩
   have pa : a ∈ P b := by simp [ha]
   have qd : d ∈ Q b := by simp [hd]
   obtain ⟨a',pa'⟩ := neP (!b)
   obtain ⟨d',qd'⟩ := neQ (!b)
   let rows : Bool → List (W × W) := fun z => if z=b then align a d (P b) (Q b)
      else (P (!b)).map (fun x => (x,d)) ++ (Q (!b)).map (fun y => (a,y))
   have top : (a,d) ∈ rows b := by simp [rows,ha,hd,align]
   have left (x) (h : x ∈ P (!b)) : (x,d) ∈ rows (!b) := by
     simp only [rows, if_neg (show (!b) ≠ b by cases b <;> decide),appmem]; exact Or.inl (List.mem_map_of_mem (fun x => (x,d)) h)
   have right (y) (h : y ∈ Q (!b)) : (a,y) ∈ rows (!b) := by
     simp only [rows, if_neg (show (!b) ≠ b by cases b <;> decide),appmem]; exact Or.inr (List.mem_map_of_mem (fun y => (a,y)) h)
   obtain ⟨ml,mr,mk⟩ := amem a d (P b) (Q b)
   refine ⟨fun z => (rows z).map (merge l),?_,?_,?_,?_⟩
   · intro z
     by_cases hz : z=b
     · subst z; simp [rows,need,alen,lenP,lenQ]
     · have hn : z=(!b) := by cases z <;> cases b <;> simp_all
       subst z
       simp [rows,need,hz,lenP,lenQ]
   · intro z
     by_cases hz : z=b
     · subst z; exact ⟨_,List.mem_map_of_mem _ top⟩
     · have hn : z=(!b) := by cases z <;> cases b <;> simp_all
       subst z; exact ⟨_,List.mem_map_of_mem _ (left a' pa')⟩
   · intro z w hw
     obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
     rw [mergeEv sep (self l) (self r)]
     by_cases hz : z=b
     · subst z; simp only [rows,if_true] at hp
       obtain ⟨j,k⟩ := mk p hp
       have px : p.1 ∈ P b := j.elim (fun e => e.symm ▸ pa) id
       have qy : p.2 ∈ Q b := k.elim (fun e => e.symm ▸ qd) id
       rw [okP b _ px,okQ b _ qy]; cases b <;> rfl
     · have hn : z=(!b) := by cases z <;> cases b <;> simp_all
       simp only [rows,if_neg hz,appmem,List.mem_map] at hp
       rcases hp with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
       · simp only [okP _ _ hx,okQ _ _ qd]; rw [hn]; cases b <;> rfl
       · simp only [okP _ _ pa,okQ _ _ hy]; rw [hn]; cases b <;> rfl
   · intro u hu h
     cases hu with
     | @join _ _ m n _ c hm hn =>
       have test (z) (p) (hp : p ∈ rows z) : g c (ev m p.1) (ev n p.2) = z := by
         rw [← mergeEv sep hm hn]
         exact h z _ (List.mem_map_of_mem _ hp)
       have e0 : g c (ev m a) (ev n d) = b := test b _ top
       have e1 : g c (ev m a') (ev n d) = !b := test _ _ (left _ pa')
       have e2 : g c (ev m a) (ev n d') = !b := test _ _ (right _ qd')
       have H : c=b ∧ ev m a=b ∧ ev n d=b := by
         revert e0 e1 e2
         cases b <;> cases c <;> cases ev m a <;> cases ev n d <;> simp [g]
       obtain ⟨hc,ea,ed⟩ := H
       subst c
       have eqL := detP m hm (by
         intro z x hx
         by_cases e : z=b
         · subst z
           obtain ⟨y,hy⟩ := ml x hx
           have k : g b (ev m x) (ev n y) = b := test b (x,y) (by simpa only [rows,if_true] using hy)
           cases b <;> simp_all [g]
         · have hz : z = !b := by cases z <;> cases b <;> simp_all
           subst z
           have k : g b (ev m x) (ev n d) = !b := test _ _ (left x hx)
           rw [ed] at k
           cases b <;> simpa [g] using k)
       have eqR := detQ n hn (by
         intro z y hy
         by_cases e : z=b
         · subst z
           obtain ⟨x,hx⟩ := mr y hy
           have k : g b (ev m x) (ev n y) = b := test b (x,y) (by simpa only [rows,if_true] using hx)
           cases b <;> simp_all [g]
         · have hz : z = !b := by cases z <;> cases b <;> simp_all
           subst z
           have k : g b (ev m a) (ev n y) = !b := test _ _ (right y hy)
           rw [ea] at k
           cases b <;> simpa [g] using k)
       rw [eqL,eqR]
def valid (t : T) (s : List W) := (0 < n s t true) ∧ (0 < n s t false) ∧
  ∀ u, Same t u → (∀ w ∈ s, ev t w = ev u w) → ∀ w, ev t w = ev u w
theorem optimal (t : T) (h : free t) :
 (∃ s, valid t s ∧ s.length = need t true + need t false) ∧
 (∀ s, valid t s → need t true + need t false ≤ s.length) := by
 constructor
 · obtain ⟨P,len,ne,ok,k⟩ := upper t h
   let s := P true ++ P false
   have mem (z : Bool) (w : W) (hw : w ∈ P z) : w ∈ s := by
     apply appmem.mpr
     cases z
     · exact Or.inr hw
     · exact Or.inl hw
   have pos (z : Bool) : n s t z > 0 := by
     obtain ⟨w,hw⟩ := ne z
     have e : w ∈ s.filter (fun x => ev t x == z) :=
       List.mem_filter.mpr ⟨mem z w hw,by simp [ok z w hw]⟩
     unfold n
     generalize (List.filter _ s) = ys at e ⊢
     cases ys with
     | nil => simp at e
     | cons => simp
   refine ⟨s,⟨pos true,pos false,?_⟩,by simp [s,len]⟩
   intro u a e w
   have eq := k u a (fun z x hx => (e x (mem z x hx)).symm.trans (ok z x hx))
   rw [eq]
 · intro s a
   exact semanticLower t s h a.2.2 a.1 a.2.1
end E58
#print axioms E58.optimal

import Upper
set_option maxHeartbeats 4000000
namespace E58
open T
inductive Rival : T → (W → Bool) → Prop
 | leaf (i s z) : Rival (lit i s) (ev (lit i z))
 | const (t : T) (z : Bool) : Rival t (fun _ => z)
 | join {l r : T} {u v : W → Bool} (b c : Bool) :
   Rival l u → Rival r v → Rival (node b l r) (fun w => g c (u w) (v w))

theorem embed {t u : T} (h : Same t u) : Rival t (ev u) := by
 induction h with
 | leaf => constructor
 | join b c _ _ a d => exact .join b c a d

theorem loc {t : T} {u : W → Bool} (h : Rival t u) (x y : W)
 (e : ∀ i, uses i t → x i = y i) : u x = u y := by
 induction h with
 | leaf i s z => simp [ev,e i (by simp [uses])]
 | const => rfl
 | join b c _ _ a d => simp only [a (fun i hi => e i (Or.inl hi)),d (fun i hi => e i (Or.inr hi))]

theorem combined {l r : T} {u v : W → Bool} (sep : ∀ i, uses i l → ¬uses i r)
 (al : Rival l u) (ar : Rival r v) (p : W × W) (c : Bool) :
 g c (u (merge l p)) (v (merge l p)) = g c (u p.1) (v p.2) := by
 rw [loc al (merge l p) p.1 (by intro i hi; simp [merge,hi]),
   loc ar (merge l p) p.2 (by
     intro i hi
     have nh : ¬ uses i l := fun z => sep i z hi
     simp [merge,nh])]

def mc (t : T) (P : Bool → List W) :=
 (∀ z, (P z).length = need t z) ∧ (∀ z, ∃ w, w ∈ P z) ∧
 (∀ z, ∀ w ∈ P z, ev t w = z) ∧
 (∀ u, Rival t u → (∀ z, ∀ w ∈ P z, u w = z) → ∀ w, ev t w = u w)
theorem attain (t : T) (fr : free t) : ∃ P, mc t P := by
 induction t with
 | lit i s =>
   refine ⟨fun z => [fun _ => if s then z else !z],?_,?_,?_,?_⟩
   · intro z; rfl
   · intro z; simp
   · intro z w hw; simp at hw; subst w; cases s <;> cases z <;> rfl
   · intro u hu h
     cases hu with
     | const _ z =>
       have t := h (!z) _ (by exact List.mem_cons_self _ _)
       cases z <;> contradiction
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
     | const _ z =>
       have e := h b _ (List.mem_map_of_mem _ top)
       have f := h (!b) _ (List.mem_map_of_mem _ (left _ pa'))
       rw [e] at f
       cases b <;> contradiction
     | @join _ _ m n _ c hm hn =>
       have test (z) (p) (hp : p ∈ rows z) : g c (m p.1) (n p.2) = z := by
         rw [← combined sep hm hn]
         exact h z _ (List.mem_map_of_mem _ hp)
       have e0 : g c (m a) (n d) = b := test b _ top
       have e1 : g c (m a') (n d) = !b := test _ _ (left _ pa')
       have e2 : g c (m a) (n d') = !b := test _ _ (right _ qd')
       have H : c=b ∧ m a=b ∧ n d=b := by
         revert e0 e1 e2
         cases b <;> cases c <;> cases m a <;> cases n d <;> simp [g]
       obtain ⟨hc,ea,ed⟩ := H
       subst c
       have eqL := detP m hm (by
         intro z x hx
         by_cases e : z=b
         · subst z
           obtain ⟨y,hy⟩ := ml x hx
           have k : g b (m x) (n y) = b := test b (x,y) (by simpa only [rows,if_true] using hy)
           cases b <;> simp_all [g]
         · have hz : z = !b := by cases z <;> cases b <;> simp_all
           subst z
           have k : g b (m x) (n d) = !b := test _ _ (left x hx)
           rw [ed] at k
           cases b <;> simpa [g] using k)
       have eqR := detQ n hn (by
         intro z y hy
         by_cases e : z=b
         · subst z
           obtain ⟨x,hx⟩ := mr y hy
           have k : g b (m x) (n y) = b := test b (x,y) (by simpa only [rows,if_true] using hx)
           cases b <;> simp_all [g]
         · have hz : z = !b := by cases z <;> cases b <;> simp_all
           subst z
           have k : g b (m a) (n y) = !b := test _ _ (right y hy)
           rw [ea] at k
           cases b <;> simpa [g] using k)
       intro w; rw [ev,eqL w,eqR w]
def robust (t : T) (s : List W) := (0 < n s t true) ∧ (0 < n s t false) ∧
  ∀ u, Rival t u → (∀ w ∈ s, ev t w = u w) → ∀ w, ev t w = u w
theorem mixedOptimal (t : T) (h : free t) :
 (∃ s, robust t s ∧ s.length = need t true + need t false) ∧
 (∀ s, robust t s → need t true + need t false ≤ s.length) := by
 constructor
 · obtain ⟨P,len,ne,ok,k⟩ := attain t h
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
   exact eq w
 · intro s a
   exact semanticLower t s h (fun u hu => a.2.2 _ (embed hu)) a.1 a.2.1
end E58
#print axioms E58.mixedOptimal

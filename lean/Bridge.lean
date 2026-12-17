import Lower
namespace E58
open T
def uses (i : Nat) : T → Prop
 | lit j _ => i = j
 | node _ l r => uses i l ∨ uses i r
def free : T → Prop
 | lit _ _ => True
 | node _ l r => free l ∧ free r ∧ ∀ i, uses i l → ¬uses i r
theorem locality {t u : T} (a : Same t u) (x y : W)
 (h : ∀ i, uses i t → x i = y i) : ev u x = ev u y := by
 induction a with
 | leaf i _ _ => simp [ev,h i (by simp [uses])]
 | join b c _ _ l r =>
   simp only [ev]
   rw [l (fun i hi => h i (Or.inl hi)), r (fun i hi => h i (Or.inr hi))]
theorem mix {l r u v : T} (sep : ∀ i, uses i l → ¬uses i r)
 (a : Same l u) (b : Same r v) (x y : W) :
 ∃ w, ev l w = ev l x ∧ ev r w = ev r y ∧ ev u w = ev u x ∧ ev v w = ev v y := by
 let _ := Classical.propDecidable
 let w : W := fun i => if uses i l then x i else y i
 have hl : ∀ i, uses i l → w i = x i := fun i hi => by simp [w,hi]
 have hr : ∀ i, uses i r → w i = y i := fun i hi => by
   have h : ¬uses i l := fun z => sep i z hi
   simp [w,h]
 exact ⟨w,locality (self l) w x hl,locality (self r) w y hr,
    locality a w x hl,locality b w y hr⟩

theorem both {t : T} (h : free t) (z : Bool) : ∃ w, ev t w = z := by
 induction t with
 | lit i s => exact ⟨fun _ => if s then z else !z, by cases z <;> cases s <;> rfl⟩
 | node b l r il ir =>
   obtain ⟨hl,hr,sep⟩ := h
   obtain ⟨x,hx⟩ := il hl
   obtain ⟨y,hy⟩ := ir hr
   obtain ⟨w,a,c,_⟩ := mix sep (self l) (self r) x y
   exact ⟨w,by rw [ev,a,c,hx,hy]; cases b <;> cases z <;> rfl⟩

theorem unique {t u : T} (a : Same t u) (h : free t)
 (eq : ∀ w, ev t w = ev u w) : t = u := by
 induction a with
 | leaf i s z =>
   have q := eq (fun _ => true)
   cases s <;> cases z <;> simp_all [ev]
 | @join l r u v b c al ar il ir =>
   obtain ⟨hl,hr,sep⟩ := h
   have pair (x y : W) : g b (ev l x) (ev r y) = g c (ev u x) (ev v y) := by
     obtain ⟨w,f,k,j,m⟩ := mix sep al ar x y
     have z := eq w
     rwa [ev,ev,f,k,j,m] at z
   obtain ⟨a,ha⟩ := both hl b
   obtain ⟨d,hd⟩ := both hr b
   obtain ⟨a',ha'⟩ := both hl (!b)
   obtain ⟨d',hd'⟩ := both hr (!b)
   have h0 := pair a d
   have h1 := pair a' d
   have h2 := pair a d'
   rw [ha,hd] at h0
   rw [ha',hd] at h1
   rw [ha,hd'] at h2
   have anchors : c=b ∧ ev u a=b ∧ ev v d=b := by
     revert h0 h1 h2
     cases b <;> cases c <;> cases ev u a <;> cases ev v d <;> simp [g]
   obtain ⟨hc,hu,hv⟩ := anchors
   subst c
   have left := il hl (by
      intro w
      have z := pair w d
      rw [hd,hv] at z
      cases b <;> simpa [g] using z)
   have right := ir hr (by
      intro w
      have z := pair a w
      rw [ha,hu] at z
      cases b <;> simpa [g] using z)
   rw [left,right]

theorem semanticLower (t : T) (s : List W) (h : free t)
 (test : ∀ u, Same t u → (∀ w ∈ s, ev t w = ev u w) → ∀ w, ev t w = ev u w)
 (p : 0 < n s t true) (q : 0 < n s t false) :
 need t true + need t false ≤ s.length :=
 jointLower t s (fun u a e => unique a h (test u a e)) p q
end E58
#print axioms E58.semanticLower

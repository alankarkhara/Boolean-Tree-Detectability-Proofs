import Gap
import Fork
namespace E58
open T
set_option maxHeartbeats 3000000
variable {t l r : T} {b c : Bool} {D : W → Prop} {f u v : W → Bool}
def Pass (t : T) (D : W → Prop) :=
 ∀ f, ((∃ s, Same t s ∧ f = ev s) ∨ Stuck t f) → (∀ w, D w → f w = ev t w) → ∀ w, f w = ev t w
def Safe (t : T) := ∀ D, Pass t D → ∀ f, Rival t f → (∀ w, D w → f w = ev t w) → ∀ w, f w = ev t w
theorem gn (b x : Bool) : g b b x = x := by cases b <;> cases x <;> rfl
theorem gr (b x : Bool) : g b x b = x := by cases b <;> cases x <;> rfl
theorem gz (b x : Bool) : g b (!b) x = !b := by cases b <;> cases x <;> rfl
theorem ga (b x y : Bool) : g b x y = b ↔ x=b ∧ y=b := by cases b <;> cases x <;> cases y <;> decide
theorem opp {x y : Bool} (h : x ≠ y) : x = !y := by cases x <;> cases y <;> simp_all
theorem st (t : T) : Stuck t (ev t) := by
 induction t with
 | lit => constructor
 | node b _ _ a d => exact .join b a d
theorem labels (h : free t) (d : Pass t D) (z : Bool) : ∃ w, D w ∧ ev t w = z := by

 apply Classical.byContradiction
 intro hn
 obtain ⟨w,e⟩ := both h z
 have a := d _ (.inr (.cut t (!z))) (fun x hx => (opp (fun he => hn ⟨x,hx,he⟩)).symm) w
 simp [e] at a
theorem projL (h : free (node b l r)) (d : Pass (node b l r) D) :
 Pass l (fun w => D w ∧ ev r w = b) := by
 intro f hf eq w
 have a : (∃ s, Same (node b l r) s ∧ (fun x => g b (f x) (ev r x)) = ev s) ∨
     Stuck (node b l r) (fun x => g b (f x) (ev r x)) := by
   rcases hf with ⟨s,k,rfl⟩|k
   · exact .inl ⟨_,.join b b k (self r),rfl⟩
   · exact .inr (.join b k (st r))
 have p := d _ a (by
   intro x hx
   by_cases e : ev r x = b
   · simp [ev,eq x ⟨hx,e⟩]
   · simp only [ev,opp e]; cases b <;> simp [g])
 obtain ⟨y,hy⟩ := both h.2.1 b
 have m := p (merge l (w,y))
 have rf : Rival l f := by
   rcases hf with ⟨s,k,rfl⟩|k
   · exact embed k
   · clear a p eq m h d hy
     induction k with
     | leaf => constructor
     | cut => constructor
     | join b _ _ a d => exact .join b b a d
 change g b _ _ = g b _ _ at m
 rw [combined h.2.2 rf (embed (self r)),combined h.2.2 (embed (self l)) (embed (self r))] at m
 simpa [hy,gr] using m
theorem projR (h : free (node b l r)) (d : Pass (node b l r) D) :
 Pass r (fun w => D w ∧ ev l w = b) := by
 intro f hf eq w
 have a : (∃ s, Same (node b l r) s ∧ (fun x => g b (ev l x) (f x)) = ev s) ∨
     Stuck (node b l r) (fun x => g b (ev l x) (f x)) := by
   rcases hf with ⟨s,k,rfl⟩|k
   · exact .inl ⟨_,.join b b (self l) k,rfl⟩
   · exact .inr (.join b (st l) k)
 have p := d _ a (by
   intro x hx
   by_cases e : ev l x = b
   · simp [ev,eq x ⟨hx,e⟩]
   · simp only [ev,opp e]; cases b <;> simp [g])
 obtain ⟨y,hy⟩ := both h.1 b
 have m := p (merge l (y,w))
 have rf : Rival r f := by
   rcases hf with ⟨s,k,rfl⟩|k
   · exact embed k
   · clear a p eq m h d hy
     induction k with
     | leaf => constructor
     | cut => constructor
     | join b _ _ a d => exact .join b b a d
 change g b _ _ = g b _ _ at m
 rw [combined h.2.2 (embed (self l)) rf,combined h.2.2 (embed (self l)) (embed (self r))] at m
 simpa [hy,gn] using m
theorem pin (a : uniform b t) (k : Rival t f) (x y : W) (p : ev t x=b) (q : ev t y=b) :
 f x = f y := by
 induction k with
 | leaf i s z => cases s <;> cases z <;> cases b <;> simp_all [ev]
 | const => rfl
 | join d e _ _ i j =>
   obtain ⟨rfl,h1,h2⟩ := a
   obtain ⟨p1,p2⟩ := (ga ..).mp p
   obtain ⟨q1,q2⟩ := (ga ..).mp q
   dsimp
   rw [i h1 p1 q1,j h2 p2 q2]
theorem safeTree (h : free t) (a : linearTree t) : Safe t := by
 induction t with
 | lit i s =>
   intro D d f k e
   cases k with
   | leaf => exact d _ (.inl ⟨_,.leaf ..,rfl⟩) e
   | const => exact d _ (.inr (.cut ..)) e
 | node b l r il ir =>
   intro D d f k e
   cases k with
   | const => exact d _ (.inr (.cut ..)) e
   | @join _ _ u v _ c ku kv =>
     have dl := projL h d
     have dr := projR h d
     have sl := il h.1 a.1 _ dl _ ku
     have sr := ir h.2.1 a.2.1 _ dr _ kv
     simp only [ev] at e ⊢
     obtain ⟨x,⟨dx,rx⟩,lx⟩ := labels h.1 dl b
     obtain ⟨y,⟨dy,ry⟩,ly⟩ := labels h.1 dl (!b)
     obtain ⟨z,⟨dz,lz⟩,rz⟩ := labels h.2.1 dr (!b)
     have ex := e x dx
     have ey := e y dy
     have ez := e z dz
     rw [lx,rx,gn] at ex
     rw [ly,ry,gr] at ey
     rw [lz,rz,gn] at ez
     rcases a.2.2 with p|p
     · have uc : u x=c := by
         rw [← pin p ku x z lx lz] at ez
         apply Classical.byContradiction
         intro ne
         rw [opp ne,gz] at ex ez
         simp [ex] at ez
       have vr := sr (by
         rintro w ⟨dw,lw⟩
         have ew := e w dw
         rw [pin p ku w x lw lx,uc,gn,lw,gn] at ew
         exact ew)
       have cb : c=b := by
         apply Classical.byContradiction
         intro ne
         rw [vr,ry,opp ne] at ey
         cases b <;> simp [g] at ey
       rw [cb] at e ⊢
       have ul := sl (by
         rintro w ⟨dw,rw'⟩
         simpa only [vr,rw',gr] using e w dw)
       intro w
       rw [ul,vr]
     · have vc : v x=c := by
         rw [← pin p kv x y rx ry] at ey
         apply Classical.byContradiction
         intro ne
         have z' (w : Bool) : g c w (v x) = !c := by rw [opp ne]; cases c <;> simp [g]
         rw [z'] at ex ey
         simp [ex] at ey
       have ul := sl (by
         rintro w ⟨dw,rw'⟩
         have ew := e w dw
         rw [pin p kv w x rw' rx,vc,gr,rw',gr] at ew
         exact ew)
       have cb : c=b := by
         apply Classical.byContradiction
         intro ne
         rw [ul,lz,opp ne] at ez
         cases b <;> simp [g] at ez
       rw [cb] at e ⊢
       have vr := sr (by
         rintro w ⟨dw,lw⟩
         simpa only [ul,lw,gn] using e w dw)
       intro w
       rw [ul,vr]
#print axioms safeTree
end E58

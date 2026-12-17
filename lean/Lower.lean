import Lean
namespace E58
inductive T where
 | lit (i : Nat) (s : Bool)
 | node (b : Bool) (l r : T)
open T
abbrev W := Nat → Bool
def g (b x y : Bool) := if b then x && y else x || y
def ev : T → W → Bool
 | lit i s, w => w i == s
 | node b l r, w => g b (ev l w) (ev r w)
def neg : T → T
 | lit i s => lit i (!s)
 | node b l r => node (!b) (neg l) (neg r)
theorem dual (t : T) (w : W) : ev (neg t) w = !(ev t w) := by
 induction t with
 | lit i s => cases s <;> cases h : w i <;> simp [ev,neg,h]
 | node b l r hl hr =>
   simp only [neg,ev,hl,hr]
   cases b <;> cases ev l w <;> cases ev r w <;> rfl
inductive Same : T → T → Prop
 | leaf (i s z) : Same (lit i s) (lit i z)
 | join {l r u v} (b c : Bool) : Same l u → Same r v → Same (node b l r) (node c u v)
theorem self (t : T) : Same t t := by
 induction t with
 | lit => constructor
 | node _ _ _ a b => exact .join _ _ a b
theorem mirror (t : T) : Same t (neg t) := by
 induction t with
 | lit => constructor
 | node _ _ _ a b => exact .join _ _ a b
def complete (t : T) (s : List W) :=
 ∀ u, Same t u → (∀ w ∈ s, ev t w = ev u w) → t = u
def need : T → Bool → Nat
 | lit _ _, _ => 1
 | node b l r, z => if z = b then max (need l z) (need r z) else need l z + need r z
def n (s : List W) (t : T) (z : Bool) := (s.filter (fun w => ev t w == z)).length
def sub (s : List W) (t : T) (b : Bool) := s.filter (fun w => ev t w == b)
theorem child {b l r s} (h : complete (node b l r) s) :
 complete l (sub s r b) ∧ complete r (sub s l b) := by
 constructor
 · intro u hu a
   have eq := h (node b u r) (.join b b hu (self r)) (by
     intro w hw
     simp only [ev]
     by_cases e : ev r w = b
     · rw [a w (List.mem_filter.mpr ⟨hw, by simp [e]⟩)]
     · revert e; cases b <;> cases ev r w <;> simp [g])
   exact (T.node.inj eq).2.1
 · intro u hu a
   have eq := h (node b l u) (.join b b (self l) hu) (by
     intro w hw
     simp only [ev]
     by_cases e : ev l w = b
     · rw [a w (List.mem_filter.mpr ⟨hw, by simp [e]⟩)]
     · revert e; cases b <;> cases ev l w <;> simp [g])
   exact (T.node.inj eq).2.2
def x (s : List W) (l r : T) (b : Bool) := n (sub s r b) l (!b)
def d (s : List W) (l r : T) (b : Bool) := n (sub s r (!b)) l (!b)
theorem parts (s : List W) (l r : T) (b : Bool) :
 n s (node b l r) b = n (sub s r b) l b ∧
 n s (node b l r) b = n (sub s l b) r b ∧
 n s (node b l r) (!b) = x s l r b + x s r l b + d s l r b := by
 induction s with
 | nil => exact ⟨rfl,rfl,rfl⟩
 | cons w s ih =>
   unfold x d at *
   unfold n sub at *
   cases b <;> cases e : ev l w <;> cases f : ev r w <;>
    simp [ev,g,List.filter_cons,e,f] at * <;> omega

theorem positive {s : List W} {w : W} (hw : w ∈ s) (l r : T) (a b : Bool)
 (u : ev l w = a) (v : ev r w = b) : 0 < n (sub s r b) l a := by
 unfold n
 have m : w ∈ (sub s r b).filter (fun z => ev l z == a) := by
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [v]⟩, by simp [u]⟩
 generalize (List.filter _ (sub s r b)) = ys at m ⊢
 cases ys with
 | nil => simp at m
 | cons => simp

theorem witnesses {b l r s} (h : complete (node b l r) s) :
 x s l r b + x s r l b > 0 ∧ x s l r b + d s l r b > 0 ∧
 x s r l b + d s l r b > 0 := by
 have test (u v : T) (hu : Same l u) (hv : Same r v)
   (eq : ∀ w ∈ s, g b (ev l w) (ev r w) = g (!b) (ev u w) (ev v w)) : False := by
   have h' := (T.node.inj (h _ (.join b (!b) hu hv) eq)).1
   cases b <;> contradiction
 have localCounts (w : W) (hw : w ∈ s) :
   (ev l w = !b → ev r w = b → x s l r b > 0) ∧
   (ev r w = !b → ev l w = b → x s r l b > 0) ∧
   (ev l w = !b → ev r w = !b → d s l r b > 0) :=
   ⟨positive hw l r _ _,positive hw r l _ _,positive hw l r _ _⟩
 clear h
 refine ⟨?_,?_,?_⟩
 · apply Nat.pos_of_ne_zero
   intro he
   apply test l r (self l) (self r)
   intro w hw
   have z := localCounts w hw
   clear test localCounts
   revert z; cases b <;> cases ev l w <;> cases ev r w <;> simp [g] <;> omega
 · apply Nat.pos_of_ne_zero
   intro he
   apply test (neg l) r (mirror l) (self r)
   intro w hw
   rw [dual]
   have z := localCounts w hw
   clear test localCounts
   revert z; cases b <;> cases ev l w <;> cases ev r w <;> simp [g] <;> omega
 · apply Nat.pos_of_ne_zero
   intro he
   apply test l (neg r) (self l) (mirror r)
   intro w hw
   rw [dual]
   have z := localCounts w hw
   clear test localCounts
   revert z; cases b <;> cases ev l w <;> cases ev r w <;> simp [g] <;> omega

theorem lower (t : T) (s : List W) (h : complete t s) (z : Bool) :
 need t z ≤ max 1 (n s t z) := by
 induction t generalizing s z with
 | lit => rw [need]; omega
 | node b l r il ir =>
   obtain ⟨cl,cr⟩ := child h
   have hl := il _ cl z
   have hr := ir _ cr z
   obtain ⟨a,c,m⟩ := parts s l r b
   obtain ⟨u,v,w⟩ := witnesses h
   by_cases hz : z = b
   · subst z
     simp only [need,if_true]
     omega
   · have e : z = !b := by cases z <;> cases b <;> simp_all
     rw [need, if_neg hz]
     subst z
     change need l (!b) ≤ max 1 (x s l r b) at hl
     change need r (!b) ≤ max 1 (x s r l b) at hr
     omega

theorem jointLower (t : T) (s : List W) (h : complete t s)
 (p : 0 < n s t true) (q : 0 < n s t false) :
 need t true + need t false ≤ s.length := by
 have a := lower t s h true
 have b := lower t s h false
 have part : n s t true + n s t false = s.length := by
   clear a b h p q
   unfold n
   induction s with
   | nil => rfl
   | cons w s ih => cases e : ev t w <;> simp [List.filter_cons,e] at * <;> omega
 omega
end E58
#print axioms E58.lower
#print axioms E58.jointLower

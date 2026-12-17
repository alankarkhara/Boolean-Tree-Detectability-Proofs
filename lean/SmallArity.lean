import Finite
namespace E58
open T

theorem leavesPositive (t : T) : 1 ≤ leaves t := by
 induction t with
 | lit => simp [leaves]
 | node b l r hl hr =>
   simp only [leaves]
   omega

theorem uniformOneLeaf (t : T) (b : Bool) (ht : leaves t ≤ 1) :
    uniform b t := by
 cases t with
 | lit => trivial
 | node c l r =>
   have hl := leavesPositive l
   have hr := leavesPositive r
   simp only [leaves] at ht
   omega

theorem forkFreeAtMostThree (t : T) (ht : leaves t ≤ 3) :
    linearTree t := by
 induction t with
 | lit => trivial
 | node b l r il ir =>
   simp only [leaves] at ht
   have hl := leavesPositive l
   have hr := leavesPositive r
   refine ⟨il (by omega), ir (by omega), ?_⟩
   by_cases h : leaves l ≤ 1
   · exact Or.inl (uniformOneLeaf l b h)
   · exact Or.inr (uniformOneLeaf r b (by omega))

theorem noGapAtMostThree (t : T) (fr : free t) (ht : leaves t ≤ 3) :
    reuse t := (theoremSeven t fr).1.mpr (forkFreeAtMostThree t ht)

theorem fourLeafForkShape (t : T) (ht : leaves t = 4) (hf : ¬ linearTree t) :
    ∃ b i si j sj k sk m sm,
      t = node b (node (!b) (lit i si) (lit j sj))
                 (node (!b) (lit k sk) (lit m sm)) := by
 cases t with
 | lit => simp [leaves] at ht
 | node b l r =>
   simp only [leaves] at ht
   have hl := leavesPositive l
   have hr := leavesPositive r
   have ll := forkFreeAtMostThree l (by omega)
   have lr := forkFreeAtMostThree r (by omega)
   have ul : ¬ uniform b l := fun h => hf ⟨ll, lr, Or.inl h⟩
   have ur : ¬ uniform b r := fun h => hf ⟨ll, lr, Or.inr h⟩
   have ll2 : leaves l = 2 := by
     have h : ¬ leaves l ≤ 1 := fun h => ul (uniformOneLeaf l b h)
     have h' : ¬ leaves r ≤ 1 := fun h => ur (uniformOneLeaf r b h)
     omega
   have lr2 : leaves r = 2 := by omega
   have shape (x : T) (h : leaves x = 2) (hu : ¬ uniform b x) :
      ∃ i si j sj, x = node (!b) (lit i si) (lit j sj) := by
     cases x with
     | lit => simp [leaves] at h
     | node c a d =>
       simp only [leaves] at h
       have ha := leavesPositive a
       have hd := leavesPositive d
       have ea : leaves a ≤ 1 := by omega
       have ed : leaves d ≤ 1 := by omega
       have hc : c = !b := by
         have ne : b ≠ c := fun he => hu ⟨he, uniformOneLeaf a b ea, uniformOneLeaf d b ed⟩
         cases b <;> cases c <;> simp_all
       cases a with
       | node ba al ar =>
         have h1 := leavesPositive al
         have h2 := leavesPositive ar
         simp only [leaves] at ea
         omega
       | lit i si =>
         cases d with
         | node bd dl dr =>
           have h1 := leavesPositive dl
           have h2 := leavesPositive dr
           simp only [leaves] at ed
           omega
         | lit j sj => exact ⟨i,si,j,sj,by rw [hc]⟩
   obtain ⟨i,si,j,sj,el⟩ := shape l ll2 ul
   obtain ⟨k,sk,m,sm,er⟩ := shape r lr2 ur
   exact ⟨b,i,si,j,sj,k,sk,m,sm,by rw [el,er]⟩

theorem fourLeafGapIffAlternating (t : T) (fr : free t) (ht : leaves t = 4) :
    (¬ reuse t) ↔ ∃ b i si j sj k sk m sm,
      t = node b (node (!b) (lit i si) (lit j sj))
                 (node (!b) (lit k sk) (lit m sm)) := by
  constructor
  · intro hn
    exact fourLeafForkShape t ht (fun h => hn ((theoremSeven t fr).1.mpr h))
  · rintro ⟨b,i,si,j,sj,k,sk,m,sm,rfl⟩ h
    have h' := (theoremSeven _ fr).1.mp h
    cases b <;> simp [linearTree, uniform] at h'

theorem fourLeafGapNeedsFour (t : T) (fr : free t) (ht : leaves t = 4)
    (s : List W) (hs : valid t s)
    (hk : ∀ f, Stuck t f → (∀ w ∈ s, ev t w = f w) → ∀ w, ev t w = f w)
    (hm : ¬ robust t s) : 4 ≤ s.length := by
  have hnl : ¬ linearTree t := fun hl => hm ((theoremSeven t fr).1.mpr hl s hs hk)
  obtain ⟨b,i,si,j,sj,k,sk,m,sm,rfl⟩ := fourLeafForkShape t ht hnl
  have h := semanticLower _ s fr hs.2.2 hs.1 hs.2.1
  cases b <;> simpa [need] using h

#print axioms fourLeafGapIffAlternating
#print axioms fourLeafGapNeedsFour
#print axioms noGapAtMostThree
#print axioms fourLeafForkShape
end E58

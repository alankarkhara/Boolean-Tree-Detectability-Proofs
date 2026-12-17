import Repeated
import Examples
import Finite
namespace E58

theorem unlimitedRivalBound (m : Nat) (s : List W) (f : W → Bool)
    (detects : ∀ u : W → Bool, (∀ w ∈ s, f w = u w) → ∀ w, f w = u w) :
    2^m ≤ s.length := by
  apply cubeLower
  intro a
  let _ := Classical.propDecidable
  by_cases covered : ∃ w ∈ s, agrees m w a
  · exact covered
  · let altered := fun w => if agrees m w a then !(f w) else f w
    have eq : ∀ w ∈ s, f w = altered w := fun w hw => by
      have hn : ¬ agrees m w a := fun ha => covered ⟨w,hw,ha⟩
      simp [altered, hn]
    have bad := detects altered eq a
    have aa : agrees m a a := fun _ _ _ => rfl
    simp [altered, aa] at bad

theorem mixedCoverageMonotone {t : T} {s u : List W} (inc : ∀ w ∈ s, w ∈ u)
    (h : robust t s) : robust t u := by
  have ex (b : Bool) (hb : n s t b > 0) : ∃ w ∈ s, ev t w = b := by
    unfold n at hb
    cases e : s.filter (fun w => ev t w == b) with
    | nil => simp [e] at hb
    | cons w r =>
      have m : w ∈ s.filter (fun w => ev t w == b) := by simp [e]
      have q := List.mem_filter.mp m
      exact ⟨w,q.1,eq_of_beq q.2⟩
  have lift (b : Bool) (hb : n s t b > 0) : n u t b > 0 := by
    obtain ⟨w, hw, eb⟩ := ex b hb
    exact posLab (inc w hw) eb
  exact ⟨lift true h.1, lift false h.2.1, fun f hf agree =>
    h.2.2 f hf (fun w hw => agree w (inc w hw))⟩

#print axioms E58.unlimitedRivalBound
#print axioms E58.mixedCoverageMonotone
end E58

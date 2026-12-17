import Finite
namespace E58
open T

def StuckValid (t : T) (s : List W) :=
  ∀ f, Stuck t f → (∀ w ∈ s, ev t w = f w) → ∀ w, ev t w = f w

theorem stuckEmbed {t : T} {f : W → Bool} (h : Stuck t f) : Rival t f := by
  induction h with
  | leaf i s => exact .leaf i s s
  | cut t z => exact .const t z
  | join b _ _ ihl ihr => exact .join b b ihl ihr

theorem stuckLabels {t : T} {s : List W} (h : free t) (k : StuckValid t s)
    (z : Bool) : 0 < n s t z := by
  apply Classical.byContradiction
  intro hh
  have absent : ∀ w ∈ s, ev t w = !z := by
    intro w hw
    by_cases he : ev t w = z
    · exact False.elim (hh (posLab hw he))
    · exact opp he
  obtain ⟨w, e⟩ := both h z
  have ee := k _ (.cut t (!z)) absent w
  rw [e] at ee
  cases z <;> contradiction

theorem stuckChild {b : Bool} {l r : T} {s : List W}
    (fr : free (node b l r)) (k : StuckValid (node b l r) s) :
    StuckValid l (sub s r b) ∧ StuckValid r (sub s l b) := by
  obtain ⟨fl, fr', sep⟩ := fr
  constructor
  · intro f hf e w
    have eq := k _ (.join b hf (st r)) (by
      intro v hv
      simp only [ev]
      by_cases h : ev r v = b
      · rw [e v (List.mem_filter.mpr ⟨hv, by simp [h]⟩)]
      · rw [opp h, gc, gc])
    obtain ⟨v, hv⟩ := both fr' b
    let p : W × W := (w,v)
    have q := eq (merge l p)
    change ev (node b l r) (merge l p) =
      g b (f (merge l p)) (ev r (merge l p)) at q
    rw [mergeEv sep (self l) (self r) p b,
      combined sep (stuckEmbed hf) (stuckEmbed (st r)) p b] at q
    change g b (ev l w) (ev r v) = g b (f w) (ev r v) at q
    simpa only [hv, gr] using q
  · intro f hf e w
    have eq := k _ (.join b (st l) hf) (by
      intro v hv
      simp only [ev]
      by_cases h : ev l v = b
      · rw [e v (List.mem_filter.mpr ⟨hv, by simp [h]⟩)]
      · rw [opp h, gz, gz])
    obtain ⟨v, hv⟩ := both fl b
    let p : W × W := (v,w)
    have q := eq (merge l p)
    change ev (node b l r) (merge l p) =
      g b (ev l (merge l p)) (f (merge l p)) at q
    rw [mergeEv sep (self l) (self r) p b,
      combined sep (stuckEmbed (st l)) (stuckEmbed hf) p b] at q
    change g b (ev l v) (ev r w) = g b (ev l v) (f w) at q
    simpa only [hv, gn] using q

theorem stuckLower (t : T) (s : List W) (h : free t) (k : StuckValid t s) (z : Bool) :
    need t z ≤ n s t z := by
  induction t generalizing s z with
  | lit =>
    rw [need]
    exact stuckLabels h k z
  | node b l r il ir =>
    obtain ⟨cl, cr⟩ := stuckChild h k
    have hl := il _ h.1 cl z
    have hr := ir _ h.2.1 cr z
    obtain ⟨a,c,m⟩ := parts s l r b
    by_cases hz : z = b
    · subst z
      simp only [need, if_true]
      omega
    · have e : z = !b := opp hz
      rw [need, if_neg hz]
      subst z
      change need l (!b) ≤ x s l r b at hl
      change need r (!b) ≤ x s r l b at hr
      omega

theorem stuckOptimal (t : T) (h : free t) :
    (∃ s, StuckValid t s ∧ s.length = need t true + need t false) ∧
    (∀ s, StuckValid t s → need t true + need t false ≤ s.length) := by
  constructor
  · obtain ⟨s, k, e⟩ := (mixedOptimal t h).1
    exact ⟨s, fun f hf => k.2.2 f (stuckEmbed hf), e⟩
  · intro s k
    have a := stuckLower t s h k true
    have b := stuckLower t s h k false
    have part : n s t true + n s t false = s.length := by
      clear a b k
      unfold n
      induction s with
      | nil => rfl
      | cons w s ih => cases e : ev t w <;> simp [List.filter_cons,e] at * <;> omega
    omega

#print axioms stuckLower
#print axioms stuckOptimal
end E58

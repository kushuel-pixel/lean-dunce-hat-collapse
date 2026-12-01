import DunceProductChunk

/-! Barycentric coordinates for the three tetrahedra of an ordered triangle prism.
    Order of coordinates: a₀, b₀, c₀, a₁, b₁, c₁.
    The results here use exact rationals; they do not claim a real PL homeomorphism. -/
namespace StaircaseBridge

structure Weights where
  a0 : Rat
  b0 : Rat
  c0 : Rat
  a1 : Rat
  b1 : Rat
  c1 : Rat
  deriving DecidableEq

def Fits (a b c t : Rat) (w : Weights) : Prop :=
  0 ≤ w.a0 ∧ 0 ≤ w.b0 ∧ 0 ≤ w.c0 ∧
  0 ≤ w.a1 ∧ 0 ≤ w.b1 ∧ 0 ≤ w.c1 ∧
  w.a0 + w.a1 = a ∧ w.b0 + w.b1 = b ∧
  w.c0 + w.c1 = c ∧ w.a1 + w.b1 + w.c1 = t

def Low (w : Weights) : Prop := w.a1 = 0 ∧ w.b1 = 0
def Mid (w : Weights) : Prop := w.a1 = 0 ∧ w.c0 = 0
def High (w : Weights) : Prop := w.b0 = 0 ∧ w.c0 = 0

def low (a b c t : Rat) : Weights := ⟨a,b,c-t,0,0,t⟩
def mid (a b c t : Rat) : Weights := ⟨a,b+c-t,0,0,t-c,c⟩
def high (a b c t : Rat) : Weights := ⟨a+b+c-t,0,0,t-b-c,b,c⟩

theorem low_fits (a b c t : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hle : t ≤ c) : Fits a b c t (low a b c t) ∧ Low (low a b c t) := by
  simp [Fits, Low, low]
  grind

theorem mid_fits (a b c t : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hlo : c ≤ t) (hhi : t ≤ b+c) : Fits a b c t (mid a b c t) ∧ Mid (mid a b c t) := by
  simp [Fits, Mid, mid]
  grind

theorem high_fits (a b c t : Rat) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hlo : b+c ≤ t) (hhi : t ≤ a+b+c) :
    Fits a b c t (high a b c t) ∧ High (high a b c t) := by
  simp [Fits, High, high]
  grind

-- Normalizing a+b+c to 1 gives the usual triangle prism.
theorem covers_rational_prism (a b c t : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ a+b+c) :
    ∃ w : Weights, Fits a b c t w ∧ (Low w ∨ Mid w ∨ High w) := by
  by_cases h : t ≤ c
  · obtain ⟨h1,h2⟩ := low_fits a b c t ha hb ht h
    exact ⟨_, h1, Or.inl h2⟩
  · by_cases h' : t ≤ b+c
    · obtain ⟨h1,h2⟩ := mid_fits a b c t ha hc (by grind) h'
      exact ⟨_, h1, Or.inr (Or.inl h2)⟩
    · obtain ⟨h1,h2⟩ := high_fits a b c t hb hc (by grind) hu
      exact ⟨_, h1, Or.inr (Or.inr h2)⟩

theorem low_mid_agree (a b c : Rat) : low a b c c = mid a b c c := by
  simp [low, mid]
  grind

theorem mid_high_agree (a b c : Rat) : mid a b c (b+c) = high a b c (b+c) := by
  simp [mid, high]
  grind

theorem unique_low (a b c t : Rat) (w : Weights)
    (h : Fits a b c t w) (hs : Low w) : w = low a b c t := by
  cases w
  simp [Fits, Low, low] at *
  grind

theorem unique_mid (a b c t : Rat) (w : Weights)
    (h : Fits a b c t w) (hs : Mid w) : w = mid a b c t := by
  cases w
  simp [Fits, Mid, mid] at *
  grind

theorem unique_high (a b c t : Rat) (w : Weights)
    (h : Fits a b c t w) (hs : High w) : w = high a b c t := by
  cases w
  simp [Fits, High, high] at *
  grind

#print axioms covers_rational_prism
#print axioms low_mid_agree
#print axioms mid_high_agree
#print axioms unique_low
#print axioms unique_mid
#print axioms unique_high

end StaircaseBridge

namespace StaircaseBridge
open CollapseReplay

def prismFacets (f : Face) : List Face :=
  match f with
  | [a,b,c] =>
    [[a,a+8,b+8,c+8], [a,b,b+8,c+8], [a,b,c,c+8]].map sortFace
  | _ => []

theorem same_tetrahedra_as_replay : tetrahedra = localOrders.flatMap prismFacets := rfl

def sharedVertices (f g : Face) : Face := f.filter g.contains

def over (base : Face) : Face :=
  base ++ base.map (· + 8)

def restrictPrism (f base : Face) : List Face :=
  (prismFacets f).map (fun t => t.filter (over base).contains)

def subsetB (a b : Face) : Bool := a.all b.contains

def coveredB (A B : List Face) : Bool :=
  A.all (fun a => B.any (subsetB a))

def pairOK (f g : Face) : Bool :=
  let base := sharedVertices f g
  let A := restrictPrism f base
  let B := restrictPrism g base
  coveredB A B && coveredB B A

def SpansFace (A : List Face) (s : Face) : Prop :=
  ∃ a ∈ A, ∀ v ∈ s, v ∈ a

theorem covered_sound {A B : List Face} (h : coveredB A B = true)
    {s : Face} (hs : SpansFace A s) : SpansFace B s := by
  rcases hs with ⟨a, ha, hsa⟩
  have hp : ∀ a ∈ A, ∃ b ∈ B, ∀ v ∈ a, v ∈ b := by
    simpa [coveredB, subsetB, List.all_eq_true, List.any_eq_true] using h
  obtain ⟨b,hb,hab⟩ := hp a ha
  exact ⟨b,hb,fun v hv => hab v (hsa v hv)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_shared_face_checks :
    localOrders.all (fun f => localOrders.all (pairOK f)) = true := by decide +kernel

theorem same_faces_over_intersection {f g : Face} (hf : f ∈ localOrders)
    (hg : g ∈ localOrders) (s : Face) :
    SpansFace (restrictPrism f (sharedVertices f g)) s ↔
    SpansFace (restrictPrism g (sharedVertices f g)) s := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp all_shared_face_checks f hf) g hg
  have H' :
      coveredB (restrictPrism f (sharedVertices f g)) (restrictPrism g (sharedVertices f g)) = true ∧
      coveredB (restrictPrism g (sharedVertices f g)) (restrictPrism f (sharedVertices f g)) = true := by
    simpa [pairOK] using H
  exact ⟨covered_sound H'.1, covered_sound H'.2⟩

#print axioms same_faces_over_intersection
end StaircaseBridge

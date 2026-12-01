import StaircaseBridge
import PrismGluing

namespace DunceOverlap
open CollapseReplay StaircaseBridge

abbrev Chart := {f : Face // f ∈ localOrders}

def label (v : Nat) (upper : Bool) : Nat := if upper then v + 8 else v

def base (i : Chart) : Set Nat := {v | v ∈ i.val}

def cell (f : Face) : Set (Nat × Bool) := {p | label p.1 p.2 ∈ f}

def cells (i : Chart) : Set (Set (Nat × Bool)) :=
  {c | ∃ f ∈ prismFacets i.val, c = cell f}

theorem compatible : PrismGluing.Compatible base cells := by
  intro i j c hc
  change ∃ f ∈ prismFacets i.val, c = cell f at hc
  obtain ⟨f,hf,rfl⟩ := hc
  let common := sharedVertices i.val j.val
  let s := f.filter (over common).contains
  have hs : s ∈ restrictPrism i.val common :=
    List.mem_map.mpr ⟨f, hf, rfl⟩
  have hspan : SpansFace (restrictPrism i.val common) s := ⟨s,hs,fun _ h => h⟩
  obtain ⟨d,hd,hsub⟩ :=
    (same_faces_over_intersection i.property j.property s).mp hspan
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hd
  refine ⟨cell g, ⟨g,hg,rfl⟩, ?_⟩
  intro p hp hi hj
  change label p.1 p.2 ∈ f at hp
  change p.1 ∈ i.val at hi
  change p.1 ∈ j.val at hj
  have hv : p.1 ∈ common := by
    simpa [common, sharedVertices, List.mem_filter] using And.intro hi hj
  have hover : label p.1 p.2 ∈ over common := by
    cases h : p.2 with
    | false => simp [label,h,over,hv]
    | true =>
      have hm : p.1 + 8 ∈ common.map (· + 8) :=
        List.mem_map.mpr ⟨p.1,hv,rfl⟩
      simp [label,h,over,hm]
  have hps : label p.1 p.2 ∈ s := by
    simpa [s, List.mem_filter] using And.intro hp hover
  exact (List.mem_filter.mp (hsub _ hps)).1

/-- The actual 17 charts satisfy the reusable gluing hypothesis.
Local lift verification in these ambient coordinates is a separate input. -/
theorem glued_lift (height : PrismGluing.Weights Nat → ℝ)
    (z : Nat → ℝ) (t : ℝ)
    (cover : ∃ i, PrismGluing.LiesOver (base i) z)
    (localLift : ∀ i, PrismGluing.LiesOver (base i) z →
      ∃! w, PrismGluing.Fits z w ∧ height w = t ∧ PrismGluing.InChart (cells i) w) :
    ∃! w, PrismGluing.Fits z w ∧ height w = t ∧
      (∃ i, PrismGluing.LiesOver (base i) z ∧ PrismGluing.InChart (cells i) w) :=
  PrismGluing.existsUnique_glued_lift compatible height z t cover localLift

#print axioms compatible
#print axioms glued_lift
end DunceOverlap
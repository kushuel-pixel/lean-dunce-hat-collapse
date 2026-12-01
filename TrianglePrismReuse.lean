import DunceFullCollapse

/-! An independent input to the same certificate-to-homotopy theorem.
The fixture has one triangular base instead of the dunce-hat base. -/

open CollapseSequence SimplexCollapse
namespace TrianglePrismReuse

abbrev Start := AsFamily CollapseReplay.trianglePrism
abbrev Finish := AsFamily [[9]]

def facets : List CollapseReplay.Face :=
  [[1,2,3,11], [1,2,10,11], [1,9,10,11]]

def facesOf (ts : List CollapseReplay.Face) : CollapseReplay.Complex :=
  (ts.flatMap CollapseReplay.nonemptyFaces).eraseDups

/-- This adapter proves the subface condition directly from a tetrahedron list. -/
theorem down_facesOf (ts : List CollapseReplay.Face) : Down (AsFamily (facesOf ts)) := by
  have description (q : Finset Vertex) :
      q ∈ AsFamily (facesOf ts) ↔ q.Nonempty ∧ ∃ f ∈ ts, q ⊆ encode f := by
    constructor
    · rintro ⟨f,hf,eq⟩
      have F : f ∈ ts.flatMap CollapseReplay.nonemptyFaces := by
        simpa only [facesOf, List.mem_eraseDups] using hf
      obtain ⟨T,hT,hfT⟩ := List.mem_flatMap.mp F
      obtain ⟨hn,hs⟩ := (DunceFullCollapse.nonempty_faces T q).1 ⟨f,hfT,eq⟩
      exact ⟨hn,T,hT,hs⟩
    · rintro ⟨hn,T,hT,hs⟩
      obtain ⟨f,hf,eq⟩ := (DunceFullCollapse.nonempty_faces T q).2 ⟨hn,hs⟩
      refine ⟨f,?_,eq⟩
      simpa only [facesOf, List.mem_eraseDups] using
        (show f ∈ ts.flatMap CollapseReplay.nonemptyFaces from List.mem_flatMap.mpr ⟨T,hT,hf⟩)
  intro f q hf hs hn
  obtain ⟨_,T,hT,hsub⟩ := (description f).mp hf
  exact (description q).mpr ⟨hn,T,hT,hs.trans hsub⟩

theorem down : Down Start := down_facesOf facets

theorem good : AllGood CollapseReplay.trianglePrism := by
  have C : CollapseReplay.trianglePrism.all
      (fun f => decide (f.Pairwise (· < ·)) && f.all (fun v => decide (v < 17))) = true := by
    decide +kernel
  intro f hf
  have h := List.all_eq_true.mp C f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

/-- A fresh candidate emitted by search_collapse.cjs, not the older fixture trace. -/
def candidate : List CollapseReplay.Move := [
  ([1,2,10],[1,2,10,11]),
  ([1,10,11],[1,9,10,11]),
  ([1,2,11],[1,2,3,11]),
  ([1,10],[1,9,10]),
  ([1,2],[1,2,3]),
  ([1,3],[1,3,11]),
  ([1,11],[1,9,11]),
  ([2,10],[2,10,11]),
  ([10,11],[9,10,11]),
  ([2,11],[2,3,11]),
  ([1],[1,9]),
  ([10],[9,10]),
  ([2],[2,3]),
  ([3],[3,11]),
  ([11],[9,11])]

theorem prism_steps : candidate.length = 15 := by decide +kernel

theorem candidate_checked : CollapseReplay.ValidTrace CollapseReplay.trianglePrism candidate [[9]] :=
  CollapseReplay.replay_sound _ _ _ (by decide +kernel)

/-- No topological proof is repeated: the same finite trace theorem is called with this input. -/
theorem prism_deformation : Nonempty (Strong Start Finish) :=
  finite_trace candidate_checked good down

open scoped BigOperators

def vertexWeight (v : Vertex) : Weights Vertex := fun i => if i = v then 1 else 0

theorem vertexWeight_mem (n : Nat) : vertexWeight (code n) ∈ Carrier (AsFamily [[n]]) := by
  let v := code n
  refine ⟨?_,?_,encode [n],⟨[n],by simp,rfl⟩,?_⟩
  · intro i
    by_cases h : i = v <;> simp [vertexWeight,h,v]
  · simp [vertexWeight]
  · intro i hi
    have hs : i ≠ v := by
      rintro rfl
      exact hi (encode_mem.mpr ⟨n,by simp,rfl⟩)
    simp [vertexWeight,hs,v]

theorem only_vertexWeight (n : Nat) {x : Weights Vertex} (h : x ∈ Carrier (AsFamily [[n]])) : x = vertexWeight (code n) := by
  let v := code n
  obtain ⟨_,hs,f,⟨l,hl,eq⟩,hz⟩ := h
  have el : l = [n] := List.mem_singleton.mp hl
  subst l
  subst f
  have outside (i : Vertex) (hi : i ≠ v) : x i = 0 := by
    apply hz
    intro hi'
    obtain ⟨m,hm,e⟩ := encode_mem.mp hi'
    have em : m = n := List.mem_singleton.mp hm
    subst m
    exact hi e.symm
  have H : (∑ i, x i) = x v := by
    apply Finset.sum_eq_single
    · intro i _ hi
      exact outside i hi
    · simp
  have h9 : x v = 1 := H.symm.trans hs
  funext i
  by_cases hi : i = v
  · simpa [vertexWeight,hi,v] using h9
  · simpa [vertexWeight,hi,v] using outside i hi

theorem contracts_of_strong {K : Family Vertex} (n : Nat) (D : Strong K (AsFamily [[n]])) :
    ∃ p : Realize K, p.val = vertexWeight (code n) ∧
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id (Realize K))
        (ContinuousMap.const (Realize K) p) {p}) := by
  let p : Realize K := ⟨vertexWeight (code n),carrier_mono D.sub (vertexWeight_mem n)⟩
  let J := includeFace D.sub
  have E : J.comp D.collapse = ContinuousMap.const (Realize K) p := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (only_vertexWeight n (D.collapse x).property)
  refine ⟨p,rfl,⟨?_⟩⟩
  have F := D.deform.cast rfl E
  exact {toHomotopy := F.toHomotopy
         prop' := fun t x hx => by
           have ex : x = p := Set.mem_singleton_iff.mp hx
           subst x
           exact F.eq_fst t (vertexWeight_mem n)}

theorem prism_contracts_to_9 :
    ∃ p : Realize Start, p.val = vertexWeight (code 9) ∧
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id (Realize Start))
        (ContinuousMap.const (Realize Start) p) {p}) := by
  obtain ⟨D⟩ := prism_deformation
  exact contracts_of_strong 9 D

#print axioms candidate_checked
#print axioms prism_deformation
#print axioms prism_contracts_to_9
end TrianglePrismReuse

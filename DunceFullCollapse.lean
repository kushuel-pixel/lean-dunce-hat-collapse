import CollapseSequence

namespace DunceFullCollapse
open CollapseSequence SimplexCollapse
open scoped BigOperators

theorem nonempty_faces (f : CollapseReplay.Face) (q : Finset Vertex) :
    (∃ g ∈ CollapseReplay.nonemptyFaces f, encode g = q) ↔ q.Nonempty ∧ q ⊆ encode f := by
  induction f generalizing q with
  | nil =>
    constructor
    · simp [CollapseReplay.nonemptyFaces]
    · rintro ⟨⟨i,hi⟩,hsub⟩
      have H := hsub hi
      simp [encode] at H
  | cons a f ih =>
    let v := code a
    rw [encode_cons]
    constructor
    · rintro ⟨g,hg,rfl⟩
      simp only [CollapseReplay.nonemptyFaces, List.mem_cons, List.mem_append, List.mem_map] at hg
      rcases hg with rfl | ⟨l,hl,rfl⟩ | h
      · rw [encode_cons]
        refine ⟨⟨v, Finset.mem_insert_self _ _⟩, ?_⟩
        simp [encode]
      · obtain ⟨_,hsub⟩ := (ih (encode l)).mp ⟨l,hl,rfl⟩
        rw [encode_cons]
        exact ⟨⟨v,Finset.mem_insert_self _ _⟩,Finset.insert_subset
          (Finset.mem_insert_self _ _) (fun i hi => Finset.mem_insert_of_mem (hsub hi))⟩
      · obtain ⟨hne,hsub⟩ := (ih (encode g)).mp ⟨g,h,rfl⟩
        exact ⟨hne,fun i hi => Finset.mem_insert_of_mem (hsub hi)⟩
    · rintro ⟨hne,hsub⟩
      by_cases hv : v ∈ q
      · by_cases he : (q.erase v).Nonempty
        · have hs : q.erase v ⊆ encode f := by
            intro i hi
            obtain ⟨hne',hq⟩ := Finset.mem_erase.mp hi
            exact (Finset.mem_insert.mp (hsub hq)).resolve_left hne'
          obtain ⟨g,hg,eq⟩ := (ih _).mpr ⟨he,hs⟩
          refine ⟨a :: g, ?_, ?_⟩
          · simp [CollapseReplay.nonemptyFaces,hg]
          · rw [encode_cons, eq, Finset.insert_erase hv]
        · have E : q = {v} := by
            ext i
            simp only [Finset.mem_singleton]
            constructor
            · intro hi
              by_contra hne'
              exact he ⟨i,Finset.mem_erase.mpr ⟨hne',hi⟩⟩
            · rintro rfl
              exact hv
          exact ⟨[a], by simp [CollapseReplay.nonemptyFaces], by simp [E, encode, v]⟩
      · have hs : q ⊆ encode f := by
          intro i hi
          exact (Finset.mem_insert.mp (hsub hi)).resolve_left (fun e => hv (show code a ∈ q from e ▸ hi))
        obtain ⟨g,hg,eq⟩ := (ih q).mpr ⟨hne,hs⟩
        exact ⟨g,by simp [CollapseReplay.nonemptyFaces,hg],eq⟩

theorem mesh_description (q : Finset Vertex) :
    q ∈ AsFamily CollapseReplay.dunceProductMesh ↔
      q.Nonempty ∧ ∃ T ∈ CollapseReplay.tetrahedra, q ⊆ encode T := by
  constructor
  · rintro ⟨f,hf,eq⟩
    have hf' : f ∈ CollapseReplay.tetrahedra.flatMap CollapseReplay.nonemptyFaces := by
      simpa [CollapseReplay.dunceProductMesh] using hf
    obtain ⟨T,hT,hfT⟩ := List.mem_flatMap.mp hf'
    obtain ⟨hn,hs⟩ := (nonempty_faces T q).1 ⟨f,hfT,eq⟩
    exact ⟨hn,T,hT,hs⟩
  · rintro ⟨hn,T,hT,hs⟩
    obtain ⟨f,hf,eq⟩ := (nonempty_faces T q).2 ⟨hn,hs⟩
    refine ⟨f,?_,eq⟩
    simpa [CollapseReplay.dunceProductMesh] using
      List.mem_flatMap.mpr ⟨T,hT,hf⟩

theorem mesh_down : Down (AsFamily CollapseReplay.dunceProductMesh) := by
  intro f q hf hs hn
  obtain ⟨_, T,hT,hsub⟩ := (mesh_description f).mp hf
  exact (mesh_description q).mpr ⟨hn,T,hT,hs.trans hsub⟩

set_option maxRecDepth 8192 in
theorem mesh_good : AllGood CollapseReplay.dunceProductMesh := by
  have C : CollapseReplay.dunceProductMesh.all
      (fun f => decide (f.Pairwise (· < ·)) && f.all (fun v => decide (v < 17))) = true := by
    rw [CollapseReplay.mesh_matches_explicit_state]
    decide +kernel
  intro f hf
  have h := List.all_eq_true.mp C f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

abbrev Start := AsFamily CollapseReplay.dunceProductMesh
abbrev Finish := AsFamily [[12]]

/-- The original 131-step checked trace gives a strong deformation retract. -/
theorem dunce_full_retraction : Nonempty (Strong Start Finish) :=
  finite_trace CollapseReplay.dunce_product_trace mesh_good mesh_down

theorem certificate_length : CollapseReplay.dunceProductCertificate.length = 131 := by
  decide +kernel

def vertex12 : Weights Vertex := fun i => if i = 12 then 1 else 0

theorem vertex12_finish : vertex12 ∈ Carrier Finish := by
  refine ⟨?_,?_,encode [12],⟨[12],by simp,rfl⟩,?_⟩
  · intro i
    by_cases h : i = 12 <;> simp [vertex12,h]
  · simp [vertex12]
  · intro i hi
    have hs : i ≠ 12 := by
      rintro rfl
      exact hi (by decide)
    simp [vertex12,hs]

theorem only_vertex12 {x : Weights Vertex} (h : x ∈ Carrier Finish) : x = vertex12 := by
  obtain ⟨_,hs,f,⟨l,hl,eq⟩,hz⟩ := h
  have el : l = [12] := List.mem_singleton.mp hl
  subst l
  subst f
  have outside (i : Vertex) (hi : i ≠ 12) : x i = 0 := by
    apply hz
    simpa [encode, code] using hi
  have H : (∑ i, x i) = x 12 := by
    apply Finset.sum_eq_single
    · intro i _ hi
      exact outside i hi
    · simp
  have h12 : x 12 = 1 := H.symm.trans hs
  funext i
  by_cases hi : i = 12
  · simpa [vertex12,hi] using h12
  · simpa [vertex12,hi] using outside i hi

/-- A continuous contraction of the whole realization to vertex 12,
with vertex 12 fixed throughout. -/
theorem contracts_of_strong {K : Family Vertex} (D : Strong K Finish) :
    ∃ p : Realize K, p.val = vertex12 ∧
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id (Realize K))
        (ContinuousMap.const (Realize K) p) {p}) := by
  let p : Realize K := ⟨vertex12,carrier_mono D.sub vertex12_finish⟩
  let J := includeFace D.sub
  have E : J.comp D.collapse = ContinuousMap.const (Realize K) p := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (only_vertex12 (D.collapse x).property)
  refine ⟨p,rfl,⟨?_⟩⟩
  have F := D.deform.cast rfl E
  exact {toHomotopy := F.toHomotopy
         prop' := fun t x hx => by
           have ex : x = p := Set.mem_singleton_iff.mp hx
           subst x
           exact F.eq_fst t vertex12_finish}

theorem dunce_contracts_to_12 :
    ∃ p : Realize Start, p.val = vertex12 ∧
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id (Realize Start))
        (ContinuousMap.const (Realize Start) p) {p}) := by
  obtain ⟨D⟩ := dunce_full_retraction
  exact contracts_of_strong D

#print axioms dunce_full_retraction
#print axioms dunce_contracts_to_12
end DunceFullCollapse


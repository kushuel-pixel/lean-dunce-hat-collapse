import DunceTopology
import DunceFullCollapse
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open CollapseReplay CollapseSequence SimplexCollapse DunceFullCollapse
open DunceTopology DunceOverlap DunceLift

namespace DunceProductContraction

abbrev Flat := Weights Vertex
abbrev Layered := ↥{w : W | StandardReplay w}

def pack (w : W) (i : Vertex) : ℝ :=
  if i.val = 0 then 0 else if i.val ≤ 8 then w i.val false else w (i.val - 8) true

def unpack (x : Flat) (v : Nat) (h : Bool) : ℝ :=
  if 1 ≤ v ∧ v ≤ 8 then x (code (label v h)) else 0

theorem code_value {a : Nat} (h : a < 17) : (code a).val = a := by
  exact Nat.mod_eq_of_lt h

theorem label_range {v : Nat} (h : 1 ≤ v ∧ v ≤ 8) (b : Bool) :
    1 ≤ label v b ∧ label v b < 17 := by
  cases b <;> simp [label] <;> omega

theorem pack_label (w : W) {v : Nat} (h : 1 ≤ v ∧ v ≤ 8) (b : Bool) :
    pack w (code (label v b)) = w v b := by
  have E := code_value (label_range h b).2
  rw [pack,E]
  cases b
  · simp [label, show v ≠ 0 by omega, h.2]
  · simp [label, show ¬ v + 8 ≤ 8 by omega]

theorem unpack_pack {w : W} (hz : ∀ v, ¬ (1 ≤ v ∧ v ≤ 8) → ∀ h, w v h = 0) :
    unpack (pack w) = w := by
  funext v b
  by_cases hv : 1 ≤ v ∧ v ≤ 8
  · rw [unpack, ite_eq_left hv,pack_label w hv b]
  · simp [unpack,hv,hz v hv b]

theorem index_code (i : Vertex) : code i.val = i := by
  apply Fin.ext
  exact code_value i.isLt

theorem pack_unpack {x : Flat} (hz : x 0 = 0) :
    pack (unpack x) = x := by
  funext i
  by_cases h0 : i.val = 0
  · have e : i = 0 := Fin.ext h0
    subst i
    simp [pack,hz]
  · by_cases h8 : i.val ≤ 8
    · have h : 1 ≤ i.val ∧ i.val ≤ 8 := ⟨by omega,h8⟩
      simp [pack,h0,h8,unpack,h,label,index_code]
    · have H := i.isLt
      have h : 1 ≤ i.val - 8 ∧ i.val - 8 ≤ 8 := by omega
      simp [pack,h0,h8,unpack,h,label,show i.val - 8 + 8 = i.val by omega,index_code]

theorem pack_mass {w : W} (h0 : ∀ b, w 0 b = 0) :
    (∑ i, pack w i) = height (fun v _ => project w v) := by
  simp [Fin.sum_univ_succ, Finset.sum_range_succ, pack, height, project, h0]
  ring

theorem continuous_pack : Continuous pack := by
  apply continuous_pi
  intro i
  by_cases h0 : i.val = 0
  · simpa [pack,h0] using (continuous_const (X := W) (y := (0 : ℝ)))
  · by_cases h8 : i.val ≤ 8
    · simpa [pack,h0,h8, Function.comp_def] using
        (continuous_apply false).comp (continuous_apply i.val : Continuous (fun w : W => w i.val))
    · simpa [pack,h0,h8, Function.comp_def] using
        (continuous_apply true).comp (continuous_apply (i.val - 8) :
          Continuous (fun w : W => w (i.val - 8)))

theorem continuous_unpack : Continuous unpack := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro b
  by_cases hi : 1 ≤ i ∧ i ≤ 8
  · simpa [unpack,hi] using (continuous_apply (code (label i b)) : Continuous (fun x : Flat => x _))
  · simpa [unpack,hi] using (continuous_const (X := Flat) (y := (0 : ℝ)))

theorem tetra_data {T : Face} (hT : T ∈ tetrahedra) :
    T ≠ [] ∧ ∀ i ∈ T, 1 ≤ i ∧ i < 17 := by
  have checked : tetrahedra.all
      (fun f => decide (f ≠ []) && f.all (fun i => decide (1 ≤ i ∧ i < 17))) = true := by
    decide +kernel
  have H := List.all_eq_true.mp checked _ hT
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using H

theorem pack_in_carrier {w : W} (hw : StandardReplay w) : pack w ∈ Carrier Start := by
  obtain ⟨hp,hz,hm,T,hT,hs⟩ := hw
  have D := tetra_data hT
  refine ⟨?_,(pack_mass (hz 0 (by omega))).trans hm,encode T,?_,?_⟩
  · intro i
    unfold pack
    split
    · exact le_rfl
    · split <;> apply hp
  · apply (mesh_description _).mpr
    constructor
    · cases T with
      | nil => exact (D.1 rfl).elim
      | cons i s => exact ⟨code i,encode_mem.mpr ⟨i,by simp,rfl⟩⟩
    · exact ⟨T,hT,fun _ h => h⟩
  · intro i hi
    by_cases h0 : i.val = 0
    · simp [pack,h0]
    · by_cases h8 : i.val ≤ 8
      · have H : label i.val false ∉ T := by
          intro hh
          apply hi
          exact encode_mem.mpr ⟨label i.val false,hh,index_code i⟩
        have Z : w i.val false = 0 := by
          by_contra hn
          exact H (hs _ _ hn)
        simp [pack,h0,h8,Z]
      · have H : label (i.val-8) true ∉ T := by
          intro hh
          apply hi
          have eq : label (i.val-8) true = i.val := by unfold label; simp; omega
          exact encode_mem.mpr ⟨_,hh,eq ▸ index_code i⟩
        have Z : w (i.val-8) true = 0 := by
          by_contra hn
          exact H (hs _ _ hn)
        simp [pack,h0,h8,Z]

theorem carried_in_tetra {x : Flat} (hx : x ∈ Carrier Start) :
    ∃ T ∈ tetrahedra, Supported x (encode T) := by
  obtain ⟨_,_,f,hf,hs⟩ := hx
  obtain ⟨_,T,hT,hsub⟩ := (mesh_description _).mp hf
  exact ⟨T,hT,fun i hi => hs i (fun hm => hi (hsub hm))⟩

theorem carrier_zero {x : Flat} (hx : x ∈ Carrier Start) : x 0 = 0 := by
  obtain ⟨T,hT,hs⟩ := carried_in_tetra hx
  apply hs
  intro h
  obtain ⟨n,hn,e⟩ := encode_mem.mp h
  have H := (tetra_data hT).2 n hn
  have E : n = 0 := code_inj H.2 (by decide) e
  omega

theorem unpack_in_layered {x : Flat} (hx : x ∈ Carrier Start) : StandardReplay (unpack x) := by
  obtain ⟨T,hT,hs⟩ := carried_in_tetra hx
  refine ⟨?_,?_,?_,T,hT,?_⟩
  · intro i b
    unfold unpack
    split
    · exact hx.1 _
    · exact le_rfl
  · intro i hi b
    simp [unpack,hi]
  · rw [← pack_mass (w := unpack x) (by intro b; simp [unpack]),pack_unpack (carrier_zero hx)]
    exact hx.2.1
  · intro v b hn
    by_cases hv : 1 ≤ v ∧ v ≤ 8
    · have hp : x (code (label v b)) ≠ 0 := by simpa [unpack,hv] using hn
      have hh : code (label v b) ∈ encode T := by
        by_contra he
        exact hp (hs _ he)
      obtain ⟨n,nT,e⟩ := encode_mem.mp hh
      change label v b ∈ T
      exact code_inj ((tetra_data hT).2 n nT).2 (label_range hv b).2 e ▸ nT
    · exact (hn (by simp [unpack,hv])).elim

/-- Change only the names of the barycentric coordinates, not the subdivision. -/
noncomputable def coordinates : Layered ≃ₜ Realize Start where
  toFun w := ⟨pack w.val,pack_in_carrier w.property⟩
  invFun x := ⟨unpack x.val,unpack_in_layered x.property⟩
  left_inv w := Subtype.ext (unpack_pack w.property.2.1)
  right_inv x := Subtype.ext (pack_unpack (carrier_zero x.property))
  continuous_toFun := (continuous_pack.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_unpack.comp continuous_subtype_val).subtype_mk _

abbrev Product := Base × ↥unitInterval

/-- The numbered-vertex realization of the actual certificate is homeomorphic to the product. -/
noncomputable def certificateHomeomorph : Realize Start ≃ₜ Product :=
  coordinates.symm.trans standardReplayHomeomorph

open unitInterval in
/-- Transport a point-fixed contraction across a homeomorphism. -/
noncomputable def transport {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (p : A)
    (H : ContinuousMap.HomotopyRel (ContinuousMap.id A) (ContinuousMap.const A p) {p}) :
    ContinuousMap.HomotopyRel (ContinuousMap.id B) (ContinuousMap.const B (e p)) {e p} where
  toFun q := e (H (q.1,e.symm q.2))
  continuous_toFun := e.continuous.comp
    (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  map_zero_left x := by
    change e (H (0,e.symm x)) = x
    rw [show H (0,e.symm x) = e.symm x from H.toHomotopy.map_zero_left _]
    exact e.apply_symm_apply x
  map_one_left x := by
    change e (H (1,e.symm x)) = e p
    rw [show H (1,e.symm x) = p from H.toHomotopy.map_one_left _]
  prop' t x hx := by
    have E : x = e p := Set.mem_singleton_iff.mp hx
    subst x
    change e (H (t,e.symm (e p))) = e p
    rw [e.symm_apply_apply]
    exact congrArg e (H.eq_fst t (Set.mem_singleton p))

/-- The contraction on the actual Cartesian product, stationary at the image of vertex 12. -/
theorem product_contracts_to_vertex12 :
    ∃ p : Product, (certificateHomeomorph.symm p).val = vertex12 ∧
      Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id Product)
        (ContinuousMap.const Product p) {p}) := by
  obtain ⟨p,hp,⟨H⟩⟩ := dunce_contracts_to_12
  refine ⟨certificateHomeomorph p, ?_, ⟨transport certificateHomeomorph p H⟩⟩
  rw [certificateHomeomorph.symm_apply_apply, hp]

#print axioms coordinates
#print axioms certificateHomeomorph
#print axioms product_contracts_to_vertex12
end DunceProductContraction

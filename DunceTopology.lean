import DunceGlobalLift
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Homeomorph.Defs

namespace DunceTopology
open DunceLift DunceOverlap CollapseReplay Set
open scoped BigOperators

def project (w : W) (v : Nat) := w v false + w v true

def baseSet : Set (Nat → ℝ) := {z | BasePoint z}

def replaySet : Set W := {w |
  (∀ v h, 0 ≤ w v h) ∧ BasePoint (project w) ∧
  height w ∈ Icc (0 : ℝ) 1 ∧ InReplay w}

abbrev Base := ↥baseSet
abbrev Replay := ↥replaySet

theorem continuous_project : Continuous project := by
  apply continuous_pi
  intro v
  have ev (h : Bool) : Continuous (fun w : W => w v h) :=
    (continuous_apply h).comp (continuous_apply v)
  exact (ev false).add (ev true)

theorem continuous_height : Continuous height := by
  unfold height
  exact continuous_finsetSum _ fun v _ => (continuous_apply true).comp (continuous_apply v)

theorem closed_liesOver (f : Face) : IsClosed {z : Nat → ℝ | PrismGluing.LiesOver {v | v ∈ f} z} := by
  have eq : {z : Nat → ℝ | PrismGluing.LiesOver {v | v ∈ f} z} =
      ⋂ v : Nat, ⋂ (_ : v ∉ f), {z : Nat → ℝ | z v = 0} := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h v hv => not_not.mp fun hn => hv (h v hn),
      fun h v hn => Classical.byContradiction fun hv => hn (h v hv)⟩
  rw [eq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const

theorem closed_baseSet : IsClosed baseSet := by
  classical
  have hs : IsClosed (⋃ f ∈ localOrders.toFinset,
      {z : Nat → ℝ | PrismGluing.LiesOver {v | v ∈ f} z}) :=
    isClosed_biUnion_finset fun f _ => closed_liesOver f
  have eq : baseSet =
      (⋂ v : Nat, {z : Nat → ℝ | 0 ≤ z v}) ∩
      ({z : Nat → ℝ | height (fun v _ => z v) = 1} ∩
       (⋃ f ∈ localOrders.toFinset, {z : Nat → ℝ | PrismGluing.LiesOver {v | v ∈ f} z})) := by
    ext z
    simp only [baseSet, BasePoint, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      List.mem_toFinset]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩, fun ⟨f,hf,h⟩ => ⟨⟨f,hf⟩,h⟩⟩
  rw [eq]
  exact (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    ((isClosed_eq (continuous_height.comp (continuous_pi fun v => continuous_pi fun _ =>
      continuous_apply v)) continuous_const).inter hs)

theorem closed_cell (f : Face) : IsClosed {w : W | PrismGluing.InCell (cell f) w} := by
  have eq : {w : W | PrismGluing.InCell (cell f) w} =
      ⋂ v : Nat, ⋂ h : Bool, ⋂ (_ : label v h ∉ f), {w : W | w v h = 0} := by
    ext w
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun H v h hv => not_not.mp fun hn => hv (H v h hn),
      fun H v h hn => Classical.byContradiction fun hv => hn (H v h hv)⟩
  rw [eq]
  exact isClosed_iInter fun v => isClosed_iInter fun h => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply h).comp (continuous_apply v)) continuous_const

theorem closed_replaySupport : IsClosed {w : W | InReplay w} := by
  classical
  have eq : {w : W | InReplay w} =
      ⋃ f ∈ tetrahedra.toFinset, {w : W | PrismGluing.InCell (cell f) w} := by
    ext w
    simp [InReplay]
  rw [eq]
  exact isClosed_biUnion_finset fun f _ => closed_cell f

theorem closed_replaySet : IsClosed replaySet := by
  have pos : IsClosed (⋂ v : Nat, ⋂ h : Bool, {w : W | 0 ≤ w v h}) :=
    isClosed_iInter fun v => isClosed_iInter fun h =>
      isClosed_le continuous_const ((continuous_apply h).comp (continuous_apply v))
  have H := pos.inter ((closed_baseSet.preimage continuous_project).inter
    (((isClosed_Icc : IsClosed (Icc (0 : ℝ) 1)).preimage continuous_height).inter closed_replaySupport))
  convert H using 1
  ext w
  simp [replaySet,baseSet]

theorem vertex_bound (z : Nat → ℝ) (hz : BasePoint z) (v : Nat) : z v ≤ 1 := by
  by_cases hv : v < 9
  · have hs : z v ≤ ∑ j ∈ Finset.range 9, z j :=
      Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_range.mpr hv)
    change z v ≤ height (fun j _ => z j) at hs
    simpa only [hz.2.1] using hs
  · have hz0 : z v = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := hz.2.2
      obtain ⟨a,b,c,e,_,_,_,ha,hb,hc⟩ := unpack_order i
      have hm : v ∈ i.val := hi v hn
      rw [e] at hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    rw [hz0]
    exact zero_le_one

theorem replay_compact : IsCompact replaySet := by
  let inner : Set (Bool → ℝ) := Set.pi univ fun _ => Icc 0 1
  let box : Set W := Set.pi univ fun _ => inner
  have hc₁ : IsCompact inner := isCompact_univ_pi fun _ => isCompact_Icc
  have hc₂ : IsCompact box := isCompact_univ_pi fun _ => hc₁
  apply hc₂.of_isClosed_subset closed_replaySet
  intro w hw
  change _ ∧ _ ∧ _ ∧ _ at hw
  intro v _
  intro h _
  refine ⟨hw.1 v h, ?_⟩
  have hv := vertex_bound (project w) hw.2.1 v
  unfold project at hv
  cases h
  · exact le_trans (le_add_of_nonneg_right (hw.1 v true)) hv
  · exact le_trans (le_add_of_nonneg_left (hw.1 v false)) hv

noncomputable instance : CompactSpace Replay := isCompact_iff_compactSpace.mp replay_compact

noncomputable def projectToProduct (w : Replay) : Base × ↥(Icc (0 : ℝ) 1) :=
  (⟨project w.val,w.property.2.1⟩, ⟨height w.val,w.property.2.2.1⟩)

theorem project_continuous : Continuous projectToProduct := by
  exact ((continuous_project.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_height.comp continuous_subtype_val).subtype_mk _)

theorem project_bijective : Function.Bijective projectToProduct := by
  constructor
  · intro x y e
    have ez : project y.val = project x.val :=
      (congrArg (fun p : Base × ↥(Icc (0 : ℝ) 1) => p.1.val) e).symm
    have et : height y.val = height x.val :=
      (congrArg (fun p : Base × ↥(Icc (0 : ℝ) 1) => p.2.val) e).symm
    obtain ⟨w,_,hu⟩ := replay_unique_lift (project x.val) (height x.val)
      x.property.2.1 x.property.2.2.1.1 x.property.2.2.1.2
    have hx := hu x.val ⟨⟨⟨x.property.1,fun _ => rfl⟩,rfl⟩,x.property.2.2.2⟩
    have hy := hu y.val ⟨⟨⟨y.property.1,fun v => congrFun ez v⟩,et⟩,y.property.2.2.2⟩
    exact Subtype.ext (hx.trans hy.symm)
  · rintro ⟨z,t⟩
    obtain ⟨w,⟨⟨fit,ht⟩,hr⟩,_⟩ := replay_unique_lift z.val t.val z.property
      t.property.1 t.property.2
    have ez : project w = z.val := funext fit.2
    have H : w ∈ replaySet := ⟨fit.1,ez.symm ▸ z.property,ht.symm ▸ t.property,hr⟩
    exact ⟨⟨w,H⟩,Prod.ext (Subtype.ext ez) (Subtype.ext ht)⟩

/-- The exact product projection is a homeomorphism for the coordinate carriers. -/
noncomputable def replayHomeomorph : Replay ≃ₜ Base × ↥(Icc (0 : ℝ) 1) :=
  (Equiv.ofBijective projectToProduct project_bijective).toHomeomorphOfContinuousClosed
    project_continuous project_continuous.isClosedMap

#print axioms replayHomeomorph
end DunceTopology
namespace DunceTopology
open DunceLift DunceOverlap CollapseReplay StaircaseBridge Set
open scoped BigOperators

/-- The usual coordinate carrier: nonnegative weights with total mass one,
supported on the given tetrahedra, with no extra vertices in the ambient space. -/
def StandardReplay (w : W) : Prop :=
  (∀ v h, 0 ≤ w v h) ∧
  (∀ v, ¬ (1 ≤ v ∧ v ≤ 8) → ∀ h, w v h = 0) ∧
  height (fun v _ => project w v) = 1 ∧ InReplay w

theorem bound_in_chart (i : Chart) {v : Nat} (hv : v ∈ i.val) : 1 ≤ v ∧ v ≤ 8 := by
  obtain ⟨a,b,c,e,_,_,_,ha,hb,hc⟩ := unpack_order i
  rw [e] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

theorem chart_of_standard {w : W} (hr : InReplay w)
    (hz : ∀ v, ¬ (1 ≤ v ∧ v ≤ 8) → ∀ h, w v h = 0) :
    ∃ i, PrismGluing.LiesOver (base i) (project w) := by
  obtain ⟨f,hf,H⟩ := hr
  rw [same_tetrahedra_as_replay] at hf
  obtain ⟨g,hg,hfg⟩ := List.mem_flatMap.mp hf
  let i : Chart := ⟨g,hg⟩
  refine ⟨i,?_⟩
  intro v hv
  have bv : 1 ≤ v ∧ v ≤ 8 := by
    by_contra hn
    apply hv
    simp [project,hz v hn false,hz v hn true]
  have hn : ∃ h : Bool, w v h ≠ 0 := by
    by_cases h : w v false = 0
    · refine ⟨true, ?_⟩
      intro h'
      exact hv (by simp [project,h,h'])
    · exact ⟨false,h⟩
  obtain ⟨h,hn⟩ := hn
  have hlabel : label v h ∈ f := H v h hn
  obtain ⟨p,q,r,ei,_,_,_,_,_,_⟩ := unpack_order i
  change f ∈ prismFacets i.val at hfg
  rw [ei] at hfg
  change f ∈ [sortFace (labels (highPairs p q r)),
    sortFace (labels (midPairs p q r)),sortFace (labels (lowPairs p q r))] at hfg
  have head {ss : List (Nat × Bool)} (hs : ∀ pair ∈ ss, pair.1 ∈ [p,q,r])
      (hf' : label v h ∈ sortFace (labels ss)) : v ∈ [p,q,r] := by
    obtain ⟨⟨u,k⟩,hus,hu⟩ := List.mem_map.mp ((mem_sortFace _ _).mp hf')
    have ub := hs (u,k) hus
    have bu := bound_in_chart i (ei.symm ▸ ub)
    change label u k = label v h at hu
    have eq : u = v := by cases k <;> cases h <;> simp [label] at hu <;> omega
    simpa [eq] using ub
  change v ∈ i.val
  rw [ei]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hfg
  rcases hfg with rfl | rfl | rfl
  · exact head (by simp [highPairs]) hlabel
  · exact head (by simp [midPairs]) hlabel
  · exact head (by simp [lowPairs]) hlabel

theorem replaySet_eq_standard : replaySet = {w | StandardReplay w} := by
  ext w
  constructor
  · intro H
    obtain ⟨hpos,hb,_,hr⟩ := H
    refine ⟨hpos,?_,hb.2.1,hr⟩
    intro v hv h
    by_contra hn
    obtain ⟨i,hi⟩ := hb.2.2
    have fit : PrismGluing.Fits (project w) w := ⟨hpos,fun _ => rfl⟩
    exact hv (bound_in_chart i (hi v (PrismGluing.base_nonzero_of_lift_nonzero fit hn)))
  · intro H
    obtain ⟨hpos,hzero,hmass,hr⟩ := H
    refine ⟨hpos,⟨fun v => add_nonneg (hpos v false) (hpos v true),hmass,
      chart_of_standard hr hzero⟩,⟨?_,?_⟩,hr⟩
    · exact Finset.sum_nonneg fun v _ => hpos v true
    · rw [← hmass]
      exact Finset.sum_le_sum fun v _ => le_add_of_nonneg_left (hpos v false)

theorem baseSet_eq_published_triangles :
    baseSet = {z | (∀ v, 0 ≤ z v) ∧ height (fun v _ => z v) = 1 ∧
      ∃ f ∈ baseTriangles, PrismGluing.LiesOver {v | v ∈ f} z} := by
  ext z
  change BasePoint z ↔ _
  unfold BasePoint
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨sortFace i.val, ?_, fun v hv => (mem_sortFace _ _).mpr (hi v hv)⟩
    rw [← local_orders_match_base]
    exact List.mem_map.mpr ⟨i.val,i.property,rfl⟩
  · rintro ⟨f,hf,H⟩
    rw [← local_orders_match_base] at hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact ⟨⟨g,hg⟩, fun v hv => (mem_sortFace _ _).mp (H v hv)⟩

/-- The homeomorphism stated on the standard barycentric carrier. -/
noncomputable def standardReplayHomeomorph :
    ↥{w | StandardReplay w} ≃ₜ Base × ↥(Icc (0 : ℝ) 1) := by
  rw [← replaySet_eq_standard]
  exact replayHomeomorph

#print axioms replaySet_eq_standard
#print axioms baseSet_eq_published_triangles
#print axioms standardReplayHomeomorph
end DunceTopology
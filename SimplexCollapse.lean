import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open unitInterval
namespace SimplexCollapse

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Weights (V : Type*) := V → ℝ

def Supported (x : Weights V) (f : Finset V) : Prop := ∀ i ∉ f, x i = 0

def Carrier (K : Set (Finset V)) : Set (Weights V) := {x |
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∃ f ∈ K, Supported x f}

def Remain (K : Set (Finset V)) (s : Finset V) (v : V) : Set (Finset V) :=
  {f | f ∈ K ∧ f ≠ s ∧ f ≠ insert v s}

/-- Apart from the free face itself, only its codimension-one coface contains it. -/
structure FreePair (K : Set (Finset V)) (s : Finset V) (v : V) : Prop where
  nonempty : s.Nonempty
  outside : v ∉ s
  coface : insert v s ∈ K
  unique : ∀ {f}, f ∈ K → s ⊆ f → f = s ∨ f = insert v s
  closedDown : ∀ {f q}, f ∈ K → q ⊆ f → q.Nonempty → q ∈ K

noncomputable def amount (s : Finset V) (hs : s.Nonempty) (t : ℝ) (x : Weights V) :=
  min t (s.inf' hs x)

/-- Clamp the amount by time, so the formula is continuous on the entire ambient space. -/
noncomputable def slide (s : Finset V) (hs : s.Nonempty) (v : V)
    (t : ℝ) (x : Weights V) : Weights V := fun i =>
  x i + (if i = v then (s.card : ℝ) * amount s hs t x else 0) -
    (if i ∈ s then amount s hs t x else 0)

omit [Fintype V] [DecidableEq V] in
theorem amount_nonneg {s : Finset V} {hs : s.Nonempty} {t : ℝ} {x : Weights V}
    (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) : 0 ≤ amount s hs t x := by
  exact le_min ht ((Finset.le_inf'_iff hs x).2 (fun i _ => hx i))

omit [Fintype V] [DecidableEq V] in
theorem amount_le {s : Finset V} {hs : s.Nonempty} {t : ℝ} {x : Weights V}
    {i : V} (hi : i ∈ s) : amount s hs t x ≤ x i :=
  (min_le_right _ _).trans (Finset.inf'_le x hi)

omit [Fintype V] in
theorem slide_zero_of_amount {s : Finset V} {hs : s.Nonempty} {v : V} {t : ℝ} {x : Weights V}
    (h : amount s hs t x = 0) : slide s hs v t x = x := by
  funext i
  by_cases hi : i ∈ s <;> by_cases hv : i = v <;> simp [slide, h, hi, hv]

omit [Fintype V] [DecidableEq V] in
theorem amount_zero_if_omits {s f : Finset V} {hs : s.Nonempty}
    {t : ℝ} {x : Weights V} (hf : Supported x f) (hsub : ¬ s ⊆ f)
    (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) : amount s hs t x = 0 := by
  have H : ∃ i ∈ s, i ∉ f := by
    classical
    by_contra h
    exact hsub (fun i hi => Classical.byContradiction (fun hn => h ⟨i,hi,hn⟩))
  obtain ⟨i,hi,hout⟩ := H
  have le := amount_le (hs := hs) (t := t) (x := x) hi
  rw [hf i hout] at le
  exact le_antisymm le (amount_nonneg ht hx)

omit [Fintype V] in
theorem continuous_slide (s : Finset V) (hs : s.Nonempty) (v : V) :
    Continuous (fun q : ℝ × Weights V => slide s hs v q.1 q.2) := by
  have hc : Continuous (fun q : ℝ × Weights V => amount s hs q.1 q.2) := by
    apply continuous_fst.min
    exact Continuous.finset_inf'_apply hs (fun i _ => (continuous_apply i).comp continuous_snd)
  apply continuous_pi
  intro i
  have hi : Continuous (fun q : ℝ × Weights V => q.2 i) := (continuous_apply i).comp continuous_snd
  have ha : Continuous (fun q : ℝ × Weights V =>
      if i = v then (s.card : ℝ) * amount s hs q.1 q.2 else 0) := by
    by_cases h : i = v
    · simp only [ite_eq_left h]
      exact (continuous_const (y := (s.card : ℝ))).mul hc
    · simpa [h] using (continuous_const (y := (0 : ℝ)))
  have hb : Continuous (fun q : ℝ × Weights V =>
      if i ∈ s then amount s hs q.1 q.2 else 0) := by
    by_cases h : i ∈ s
    · simpa [h] using hc
    · simpa [h] using (continuous_const (y := (0 : ℝ)))
  exact (hi.add ha).sub hb

theorem slide_sum (s : Finset V) (hs : s.Nonempty) (v : V) (t : ℝ) (x : Weights V) :
    (∑ i, slide s hs v t x i) = ∑ i, x i := by
  classical
  let d := amount s hs t x
  have hsub : (∑ i : V, (if i ∈ s then d else 0)) = (s.card : ℝ) * d := by
    rw [← Finset.sum_filter]
    simp
  have ha : (∑ i : V, if i = v then (s.card : ℝ)*d else 0) = (s.card : ℝ)*d := by simp
  simp only [slide, ← show d = amount s hs t x from rfl, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [hsub,ha]
  ring

omit [Fintype V] in
theorem slide_nonneg {s : Finset V} {hs : s.Nonempty} {v : V} {t : ℝ} {x : Weights V}
    (hex : v ∉ s) (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) (i : V) :
    0 ≤ slide s hs v t x i := by
  by_cases hv : i = v
  · subst i
    simpa [slide, hex] using add_nonneg (hx v) (mul_nonneg (Nat.cast_nonneg _) (amount_nonneg (hs := hs) ht hx))
  · by_cases hi : i ∈ s
    · simpa [slide, hv, hi] using sub_nonneg.mpr (amount_le (hs := hs) (t := t) (x := x) hi)
    · simpa [slide,hv,hi] using hx i

omit [Fintype V] in
theorem slide_into_coface {s f : Finset V} {hs : s.Nonempty} {v : V} {t : ℝ}
    {x : Weights V} (hf : Supported x f) (hsub : f ⊆ insert v s) :
    Supported (slide s hs v t x) (insert v s) := by
  intro i hi
  have hv : i ≠ v := fun e => hi (e.symm ▸ Finset.mem_insert_self _ _)
  have hsi : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
  simp [slide,hv,hsi,hf i (fun h => hi (hsub h))]

variable {K : Set (Finset V)} {s : Finset V} {v : V}

theorem slide_mem (H : FreePair K s v) {t : ℝ} (ht : 0 ≤ t)
    {x : Weights V} (hx : x ∈ Carrier K) :
    slide s H.nonempty v t x ∈ Carrier K := by
  obtain ⟨hx0,hx1,f,hf,hxs⟩ := hx
  by_cases h : s ⊆ f
  · have sub : f ⊆ insert v s := by
      rcases H.unique hf h with rfl | rfl
      · exact fun _ hi => Finset.mem_insert_of_mem hi
      · exact fun _ hi => hi
    exact ⟨slide_nonneg H.outside ht hx0, (slide_sum _ _ _ _ _).trans hx1,
      insert v s,H.coface,slide_into_coface hxs sub⟩
  · rw [slide_zero_of_amount (amount_zero_if_omits hxs h ht hx0)]
    exact ⟨hx0,hx1,f,hf,hxs⟩

theorem slide_fixed (H : FreePair K s v) {t : ℝ} (ht : 0 ≤ t)
    {x : Weights V} (hx : x ∈ Carrier (Remain K s v)) :
    slide s H.nonempty v t x = x := by
  obtain ⟨hx0,_,f,⟨hf,hs,htop⟩,hxs⟩ := hx
  have hsub : ¬ s ⊆ f := by
    intro h
    exact (H.unique hf h).elim hs htop
  exact slide_zero_of_amount (amount_zero_if_omits hxs hsub ht hx0)

theorem slide_start (H : FreePair K s v) {x : Weights V} (hx : x ∈ Carrier K) :
    slide s H.nonempty v 0 x = x :=
  slide_zero_of_amount (le_antisymm (min_le_left _ _) (amount_nonneg le_rfl hx.1))

theorem slide_finish (H : FreePair K s v) {x : Weights V} (hx : x ∈ Carrier K) :
    slide s H.nonempty v 1 x ∈ Carrier (Remain K s v) := by
  obtain ⟨hx0,hx1,f,hf,hxs⟩ := hx
  by_cases h : s ⊆ f
  · have sub : f ⊆ insert v s := by
      rcases H.unique hf h with rfl | rfl
      · exact fun _ hi => Finset.mem_insert_of_mem hi
      · exact fun _ hi => hi
    obtain ⟨i,hi,hmin⟩ := Finset.exists_mem_eq_inf' H.nonempty x
    have hi1 : x i ≤ 1 := by
      rw [← hx1]
      exact Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_univ i)
    have hd : amount s H.nonempty 1 x = x i := by
      simp [amount, hmin, min_eq_right hi1]
    have hiv : i ≠ v := by
      intro he
      exact H.outside (he ▸ hi)
    have hi0 : slide s H.nonempty v 1 x i = 0 := by simp [slide,hiv,hi,hd]
    let q := (insert v s).erase i
    have hvq : v ∈ q := Finset.mem_erase.mpr ⟨Ne.symm hiv,Finset.mem_insert_self _ _⟩
    have hq : q ∈ K := H.closedDown H.coface (Finset.erase_subset _ _) ⟨v,hvq⟩
    have qi : i ∉ q := Finset.notMem_erase _ _
    refine ⟨slide_nonneg H.outside zero_le_one hx0, (slide_sum _ _ _ _ _).trans hx1, q,
      ⟨hq,fun e => qi (e.symm ▸ hi),
        fun e => qi (e.symm ▸ Finset.mem_insert_of_mem hi)⟩, ?_⟩
    intro j hj
    by_cases hji : j = i
    · simpa [hji] using hi0
    · exact slide_into_coface hxs sub j (fun hj' => hj (Finset.mem_erase.mpr ⟨hji,hj'⟩))
  · rw [slide_zero_of_amount (amount_zero_if_omits hxs h zero_le_one hx0)]
    refine ⟨hx0,hx1,f,⟨hf,?_,?_⟩,hxs⟩
    · intro e
      subst f
      exact h (fun _ hi => hi)
    · intro e
      subst f
      exact h (fun _ hi => Finset.mem_insert_of_mem hi)

omit [DecidableEq V] in
theorem carrier_mono {J : Set (Finset V)} (h : J ⊆ K) : Carrier J ⊆ Carrier K := by
  rintro x ⟨h0,h1,f,hf,hs⟩
  exact ⟨h0,h1,f,h hf,hs⟩

omit [Fintype V] in
theorem remain_le : Remain K s v ⊆ K := fun _ hf => hf.1

omit [Fintype V] in
/-- After one legal step, the face family is still closed under nonempty subfaces. -/
theorem remain_closedDown (H : FreePair K s v)
    {f q : Finset V} (hf : f ∈ Remain K s v) (hq : q ⊆ f)
    (hne : q.Nonempty) : q ∈ Remain K s v := by
  obtain ⟨hK,hs,ht⟩ := hf
  have hinder : ¬ s ⊆ f := fun h => (H.unique hK h).elim hs ht
  refine ⟨H.closedDown hK hq hne, ?_, ?_⟩
  · intro he
    exact hinder (he ▸ hq)
  · intro he
    exact hinder (fun i hi => hq (he.symm ▸ Finset.mem_insert_of_mem hi))

noncomputable def inclusion : C(↥(Carrier (Remain K s v)), ↥(Carrier K)) :=
  ⟨fun x => ⟨x.val,carrier_mono remain_le x.property⟩, continuous_subtype_val.subtype_mk _⟩

noncomputable def retract (H : FreePair K s v) :
    C(↥(Carrier K), ↥(Carrier (Remain K s v))) :=
  ⟨fun x => ⟨slide s H.nonempty v 1 x.val,slide_finish H x.property⟩,
    ((continuous_slide s H.nonempty v).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

theorem retract_inclusion (H : FreePair K s v) (x : ↥(Carrier (Remain K s v))) :
    retract H (inclusion x) = x := by
  exact Subtype.ext (slide_fixed H zero_le_one x.property)

/-- The elementary-collapse deformation fixes the smaller realization pointwise. -/
noncomputable def deformation (H : FreePair K s v) :
    ContinuousMap.HomotopyRel (ContinuousMap.id ↥(Carrier K))
      (inclusion.comp (retract H)) {x | x.val ∈ Carrier (Remain K s v)} where
  toFun q := ⟨slide s H.nonempty v q.1.val q.2.val, slide_mem H q.1.property.1 q.2.property⟩
  continuous_toFun := ((continuous_slide s H.nonempty v).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (slide_start H x.property)
  map_one_left _ := rfl
  prop' t _x hx := Subtype.ext (slide_fixed H t.property.1 hx)

#print axioms remain_closedDown
#print axioms retract_inclusion
#print axioms deformation
end SimplexCollapse

namespace SimplexCollapse.Example

private def edgeFaces : Set (Finset (Fin 2)) := {f | f.Nonempty}
private def freeEnd : Finset (Fin 2) := {0}

/-- The smallest smoke test: an edge retracts to its opposite endpoint. -/
theorem edgePair : FreePair edgeFaces freeEnd (1 : Fin 2) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · change (insert (1 : Fin 2) freeEnd).Nonempty
    exact ⟨1,Finset.mem_insert_self _ _⟩
  · have allFaces : ∀ f : Finset (Fin 2), freeEnd ⊆ f →
        f = freeEnd ∨ f = insert 1 freeEnd := by decide +kernel
    intro f _ hf
    exact allFaces f hf
  · intro _ _ _ _ hn
    exact hn

noncomputable def edgeDeformation := deformation edgePair
#print axioms edgeDeformation

end SimplexCollapse.Example

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

/-! Gluing in a common barycentric coordinate space.
A cell only declares which coordinates may be nonzero.
Height is evaluated in the ambient space, independently of the chart. -/
namespace PrismGluing

abbrev Weights (V : Type*) := V → Bool → ℝ

def Fits {V : Type*} (z : V → ℝ) (w : Weights V) : Prop :=
  (∀ v h, 0 ≤ w v h) ∧ ∀ v, w v false + w v true = z v

def InCell {V : Type*} (cell : Set (V × Bool)) (w : Weights V) : Prop :=
  ∀ v h, w v h ≠ 0 → (v,h) ∈ cell

def InChart {V : Type*} (cells : Set (Set (V × Bool))) (w : Weights V) : Prop :=
  ∃ c ∈ cells, InCell c w

def LiesOver {V : Type*} (base : Set V) (z : V → ℝ) : Prop :=
  ∀ v, z v ≠ 0 → v ∈ base

def Compatible {I V : Type*} (base : I → Set V)
    (cells : I → Set (Set (V × Bool))) : Prop :=
  ∀ i j c, c ∈ cells i → ∃ d ∈ cells j,
    ∀ p ∈ c, p.1 ∈ base i → p.1 ∈ base j → p ∈ d

theorem base_nonzero_of_lift_nonzero {V : Type*} {z : V → ℝ} {w : Weights V}
    (hw : Fits z w) {v : V} {h : Bool} (hn : w v h ≠ 0) : z v ≠ 0 := by
  have hl := hw.1 v false
  have hu := hw.1 v true
  have hz := hw.2 v
  intro hzero
  cases h <;> apply hn <;> linarith

theorem transfer {I V : Type*} {base : I → Set V}
    {cells : I → Set (Set (V × Bool))} (glue : Compatible base cells)
    {i j : I} {z : V → ℝ} {w : Weights V}
    (hi : LiesOver (base i) z) (hj : LiesOver (base j) z)
    (hw : Fits z w) (wi : InChart (cells i) w) : InChart (cells j) w := by
  obtain ⟨c,hc,hin⟩ := wi
  obtain ⟨d,hd,hsub⟩ := glue i j c hc
  refine ⟨d, hd, ?_⟩
  intro v h hne
  have hz := base_nonzero_of_lift_nonzero hw hne
  exact hsub (v,h) (hin v h hne) (hi v hz) (hj v hz)

theorem existsUnique_glued_lift {I V : Type*} {base : I → Set V}
    {cells : I → Set (Set (V × Bool))} (glue : Compatible base cells)
    (height : Weights V → ℝ) (z : V → ℝ) (t : ℝ)
    (cover : ∃ i, LiesOver (base i) z)
    (localLift : ∀ i, LiesOver (base i) z →
      ∃! w : Weights V, Fits z w ∧ height w = t ∧ InChart (cells i) w) :
    ∃! w : Weights V, Fits z w ∧ height w = t ∧
      (∃ i, LiesOver (base i) z ∧ InChart (cells i) w) := by
  obtain ⟨i,hi⟩ := cover
  obtain ⟨w,hw,hu⟩ := localLift i hi
  refine ⟨w, ⟨hw.1, hw.2.1, i, hi, hw.2.2⟩, ?_⟩
  intro w' h'
  obtain ⟨j,hj,hcell⟩ := h'.2.2
  exact hu w' ⟨h'.1, h'.2.1, transfer glue hj hi h'.1 hcell⟩

#print axioms existsUnique_glued_lift
end PrismGluing
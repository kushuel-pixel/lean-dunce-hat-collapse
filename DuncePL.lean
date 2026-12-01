import DunceTopology
import Mathlib.LinearAlgebra.Pi

open CollapseReplay DunceLift DunceOverlap DunceTopology
open scoped BigOperators
namespace DuncePL

abbrev Z := (Nat → ℝ) × ℝ

noncomputable def projection : W →ₗ[ℝ] Z where
  toFun w := (project w, height w)
  map_add' x y := by
    apply Prod.ext
    · funext v
      change x v false + y v false + (x v true + y v true) =
        (x v false + x v true) + (y v false + y v true)
      ring
    · simp [height, Finset.sum_add_distrib]
  map_smul' c x := by
    apply Prod.ext
    · funext v
      change c * x v false + c * x v true = c * (x v false + x v true)
      ring
    · simp [height, Finset.mul_sum]

def pivotOK (f : Face) (p : Nat) : Bool :=
  (label p false ∈ f : Bool) && (label p true ∈ f : Bool) &&
  (List.range 9).all (fun v => v == p || !(decide (label v false ∈ f) && decide (label v true ∈ f)))

theorem checkPivots : tetrahedra.all (fun f => (List.range 9).any (pivotOK f)) = true := by
  decide +kernel

theorem pivot_exists {f : Face} (hf : f ∈ tetrahedra) :
    ∃ p < 9, ∀ v < 9, v ≠ p → label v true ∈ f → label v false ∉ f := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp checkPivots f hf)
  refine ⟨p,List.mem_range.mp hp,?_⟩
  simp only [pivotOK, Bool.and_eq_true] at h
  intro v hv hne ht hb
  have H := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
  simp [hne, ht, hb] at H

noncomputable def topWeight (f : Face) (p : Nat) (q : Z) (v : Nat) : ℝ :=
  if v = p then q.2 - ∑ u ∈ (Finset.range 9).erase p,
    (if label u true ∈ f then q.1 u else 0)
  else if label v true ∈ f then q.1 v else 0

theorem top_add (f : Face) (p : Nat) (x y : Z) (v : Nat) :
    topWeight f p (x + y) v = topWeight f p x v + topWeight f p y v := by
  have H : (∑ u ∈ (Finset.range 9).erase p, (if label u true ∈ f then (x+y).1 u else 0)) =
      (∑ u ∈ (Finset.range 9).erase p, (if label u true ∈ f then x.1 u else 0)) +
      (∑ u ∈ (Finset.range 9).erase p, (if label u true ∈ f then y.1 u else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : label u true ∈ f <;> simp [h]
  by_cases h : v = p
  · simp only [topWeight, ite_eq_left h, H, Prod.snd_add]
    ring
  · by_cases hv : label v true ∈ f <;> simp [topWeight, h, hv]

theorem top_smul (f : Face) (p : Nat) (c : ℝ) (x : Z) (v : Nat) :
    topWeight f p (c • x) v = c * topWeight f p x v := by
  have H : (∑ u ∈ (Finset.range 9).erase p, (if label u true ∈ f then (c • x).1 u else 0)) =
      c * (∑ u ∈ (Finset.range 9).erase p, (if label u true ∈ f then x.1 u else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : label u true ∈ f <;> simp [h, smul_eq_mul]
  by_cases h : v = p
  · have E : (c • x).2 = c * x.2 := rfl
    simp only [topWeight, ite_eq_left h, H, E]
    ring
  · by_cases hv : label v true ∈ f <;> simp [topWeight, h, hv, smul_eq_mul]

/-- Linear extension of the inverse on the image of a tetrahedron. -/
noncomputable def inversePiece (f : Face) (p : Nat) : Z →ₗ[ℝ] W where
  toFun q v h := if h then topWeight f p q v else q.1 v - topWeight f p q v
  map_add' x y := by
    funext v h
    cases h <;> simp [top_add]
    ring
  map_smul' c x := by
    funext v h
    cases h <;> simp [top_smul, smul_eq_mul]
    ring

theorem piece_leftInverse {f : Face} {p : Nat} (hp : p < 9)
    (hP : ∀ v < 9, v ≠ p → label v true ∈ f → label v false ∉ f)
    {w : W} (hs : PrismGluing.InCell (cell f) w)
    (hout : ∀ v, ¬ (1 ≤ v ∧ v ≤ 8) → ∀ h, w v h = 0) :
    inversePiece f p (projection w) = w := by
  have off (v : Nat) (hne : v ≠ p) :
      (if label v true ∈ f then project w v else 0) = w v true := by
    by_cases ht : label v true ∈ f
    · have hb : w v false = 0 := by
        by_cases hv : v < 9
        · by_contra hn
          exact hP v hv hne ht (hs v false hn)
        · exact hout v (by omega) false
      simp [ht, project, hb]
    · have hz : w v true = 0 := by
        by_contra hn
        exact ht (hs v true hn)
      simp [ht, hz]
  have sumE : (∑ u ∈ (Finset.range 9).erase p,
      (if label u true ∈ f then project w u else 0)) =
      ∑ u ∈ (Finset.range 9).erase p, w u true := by
    apply Finset.sum_congr rfl
    intro u hu
    exact off u (Finset.mem_erase.mp hu).1
  have splitH := Finset.sum_erase_add (Finset.range 9) (fun u => w u true)
    (Finset.mem_range.mpr hp)
  have topE (v : Nat) : topWeight f p (projection w) v = w v true := by
    by_cases hv : v = p
    · subst v
      simp only [topWeight]
      change height w - (∑ u ∈ (Finset.range 9).erase p, (if label u true ∈ f then project w u else 0)) = _
      rw [sumE, height, ← splitH]
      ring
    · simpa only [topWeight, ite_eq_right hv] using (show (if label v true ∈ f then (projection w).1 v else 0) = _ from off v hv)
  funext v h
  cases h
  · change project w v - topWeight f p (projection w) v = w v false
    rw [topE, project]
    ring
  · exact topE v

/-- Every tetrahedron in the actual collapse certificate admits a linear
inverse of the product projection on its supported part of the realization. -/
theorem linear_inverse_on_each_piece {f : Face} (hf : f ∈ tetrahedra) :
    ∃ L : Z →ₗ[ℝ] W, ∀ w : W, StandardReplay w →
      PrismGluing.InCell (cell f) w → L (projection w) = w := by
  obtain ⟨p,hp,hP⟩ := pivot_exists hf
  exact ⟨inversePiece f p, fun _ H hs => piece_leftInverse hp hP hs H.2.1⟩

abbrev Product := Base × ↥(Set.Icc (0 : ℝ) 1)

def productCoords (q : Product) : Z := (q.1.val, q.2.val)

theorem forward_coordinates (w : Replay) :
    productCoords (replayHomeomorph w) = projection w := rfl

/-- The target pieces are the images of the very same tetrahedra. On
each one the inverse homeomorphism is the restriction of a linear map. -/
theorem homeomorph_inverse_on_each_image {f : Face} (hf : f ∈ tetrahedra) :
    ∃ L : Z →ₗ[ℝ] W, ∀ q : Product,
      (∃ w : Replay, PrismGluing.InCell (cell f) w.val ∧ replayHomeomorph w = q) →
      L (productCoords q) = (replayHomeomorph.symm q).val := by
  obtain ⟨L,hL⟩ := linear_inverse_on_each_piece hf
  refine ⟨L,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [forward_coordinates, Homeomorph.symm_apply_apply]
  have H (z : W) (hz : z ∈ replaySet) : StandardReplay z := by
    rw [replaySet_eq_standard] at hz
    exact hz
  exact hL w.val (H w.val w.property) hw

theorem images_cover (q : Product) :
    ∃ f ∈ tetrahedra, ∃ w : Replay,
      PrismGluing.InCell (cell f) w.val ∧ replayHomeomorph w = q := by
  let w := replayHomeomorph.symm q
  obtain ⟨f,hf,hw⟩ := w.property.2.2.2
  exact ⟨f,hf,w,hw,replayHomeomorph.apply_symm_apply q⟩

#print axioms linear_inverse_on_each_piece
#print axioms forward_coordinates
#print axioms homeomorph_inverse_on_each_image
#print axioms images_cover
end DuncePL

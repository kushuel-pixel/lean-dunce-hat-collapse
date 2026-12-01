import RealPrism
import DunceOverlap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open CollapseReplay DunceOverlap StaircaseBridge
namespace DunceLift
open CollapseReplay DunceOverlap
open scoped BigOperators

abbrev W := PrismGluing.Weights Nat

noncomputable def height (w : W) : ℝ := ∑ v ∈ Finset.range 9, w v true

def pull (a b c : Nat) (w : W) : RealPrism.Weights :=
  ⟨w a false, w b false, w c false, w a true, w b true, w c true⟩

def push (a b c : Nat) (q : RealPrism.Weights) : W := fun v h =>
  if v = a then (if h then q.a1 else q.a0) else
  if v = b then (if h then q.b1 else q.b0) else
  if v = c then (if h then q.c1 else q.c0) else 0

theorem pull_push {a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (q : RealPrism.Weights) : pull a b c (push a b c q) = q := by
  cases q
  simp [pull, push, Ne.symm ab, Ne.symm ac, Ne.symm bc]

theorem push_pull {a b c : Nat} {w : W}
    (zero : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    push a b c (pull a b c w) = w := by
  funext v h
  by_cases ha : v = a
  · subst v
    cases h <;> simp [push, pull]
  · by_cases hb : v = b
    · subst v
      cases h <;> simp [push, pull, ha]
    · by_cases hc : v = c
      · subst v
        cases h <;> simp [push, pull, ha, hb]
      · have hzero := zero v (by simp [ha,hb,hc]) h
        simp [push, ha,hb,hc,hzero]

theorem height_eq {a b c : Nat} {w : W}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (hz : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    height w = w a true + w b true + w c true := by
  unfold height
  have hsub : ({a,b,c} : Finset Nat) ⊆ Finset.range 9 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simpa using ‹_ < 9›
  have hs := Finset.sum_subset hsub (f := fun v => w v true)
    (fun v _ hv => hz v (by simpa using hv) true)
  rw [← hs]
  simp [Finset.sum_insert, ab, ac, bc, add_assoc]

theorem mem_insertVertex (v n : Nat) (f : Face) :
    v ∈ insertVertex n f ↔ v = n ∨ v ∈ f := by
  induction f with
  | nil => simp [insertVertex]
  | cons a f ih =>
    unfold insertVertex
    split <;> simp_all <;> grind

theorem mem_sortFace (v : Nat) (f : Face) : v ∈ sortFace f ↔ v ∈ f := by
  induction f with
  | nil => simp [sortFace]
  | cons a f ih => simp [sortFace, mem_insertVertex, ih]

theorem label_mem_bounds {a b c v : Nat} {h : Bool}
    (ha : 1 ≤ a ∧ a ≤ 8) (hb : 1 ≤ b ∧ b ≤ 8) (hc : 1 ≤ c ∧ c ≤ 8)
    (hv : v ∈ [a,b,c]) (k : Nat) (hk : k ∈ [a,b,c]) (side : Bool) :
    label v h = label k side ↔ v = k ∧ h = side := by
  have bv : 1 ≤ v ∧ v ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have bk : 1 ≤ k ∧ k ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> assumption
  cases h <;> cases side <;> simp [label] <;> omega

end DunceLift
open CollapseReplay DunceOverlap StaircaseBridge
namespace DunceLift
open CollapseReplay DunceOverlap StaircaseBridge

def labels (s : List (Nat × Bool)) : Face := s.map fun p => label p.1 p.2

theorem cell_of_pairs {a b c : Nat} {w : W} (s : List (Nat × Bool))
    (ha : 1 ≤ a ∧ a ≤ 8) (hb : 1 ≤ b ∧ b ≤ 8) (hc : 1 ≤ c ∧ c ≤ 8)
    (hs : ∀ p ∈ s, p.1 ∈ [a,b,c])
    (hz : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    PrismGluing.InCell (cell (sortFace (labels s))) w ↔
      PrismGluing.InCell {p | p ∈ s} w := by
  constructor
  · intro H v h hn
    have hv : v ∈ [a,b,c] := by
      by_contra Hout
      exact hn (hz v Hout h)
    have hm : label v h ∈ sortFace (labels s) := H v h hn
    obtain ⟨⟨u,k⟩,hu,he⟩ := List.mem_map.mp ((mem_sortFace _ _).mp hm)
    have E := (label_mem_bounds ha hb hc hv u (hs _ hu) k).mp he.symm
    obtain ⟨rfl,rfl⟩ := E
    exact hu
  · intro H v h hn
    exact (mem_sortFace _ _).mpr (List.mem_map.mpr ⟨(v,h), H v h hn, rfl⟩)

def lowPairs (a b c : Nat) := [(a,false),(b,false),(c,false),(c,true)]
def midPairs (a b c : Nat) := [(a,false),(b,false),(b,true),(c,true)]
def highPairs (a b c : Nat) := [(a,false),(a,true),(b,true),(c,true)]

theorem low_pairs_iff {a b c : Nat} {w : W}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hz : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    PrismGluing.InCell {p | p ∈ lowPairs a b c} w ↔
      RealPrism.Low (pull a b c w) := by
  constructor
  · intro H
    change w a true = 0 ∧ w b true = 0
    constructor
    · by_contra hn
      have hm : (a,true) ∈ lowPairs a b c := H _ _ hn
      simp [lowPairs, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at hm
    · by_contra hn
      have hm : (b,true) ∈ lowPairs a b c := H _ _ hn
      simp [lowPairs, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at hm
  · intro H v h hn
    change w a true = 0 ∧ w b true = 0 at H
    have hv : v ∈ [a,b,c] := by
      by_contra Hout
      exact hn (hz v Hout h)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    change (v,h) ∈ lowPairs a b c
    rcases hv with rfl | rfl | rfl <;> cases h <;>
      simp_all [lowPairs]

theorem mid_pairs_iff {a b c : Nat} {w : W}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hz : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    PrismGluing.InCell {p | p ∈ midPairs a b c} w ↔
      RealPrism.Mid (pull a b c w) := by
  constructor
  · intro H
    change w a true = 0 ∧ w c false = 0
    constructor
    · by_contra hn
      have hm : (a,true) ∈ midPairs a b c := H _ _ hn
      simp [midPairs, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at hm
    · by_contra hn
      have hm : (c,false) ∈ midPairs a b c := H _ _ hn
      simp [midPairs, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at hm
  · intro H v h hn
    change w a true = 0 ∧ w c false = 0 at H
    have hv : v ∈ [a,b,c] := by
      by_contra Hout
      exact hn (hz v Hout h)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    change (v,h) ∈ midPairs a b c
    rcases hv with rfl | rfl | rfl <;> cases h <;>
      simp_all [midPairs]

theorem high_pairs_iff {a b c : Nat} {w : W}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hz : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    PrismGluing.InCell {p | p ∈ highPairs a b c} w ↔
      RealPrism.High (pull a b c w) := by
  constructor
  · intro H
    change w b false = 0 ∧ w c false = 0
    constructor
    · by_contra hn
      have hm : (b,false) ∈ highPairs a b c := H _ _ hn
      simp [highPairs, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at hm
    · by_contra hn
      have hm : (c,false) ∈ highPairs a b c := H _ _ hn
      simp [highPairs, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc] at hm
  · intro H v h hn
    change w b false = 0 ∧ w c false = 0 at H
    have hv : v ∈ [a,b,c] := by
      by_contra Hout
      exact hn (hz v Hout h)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    change (v,h) ∈ highPairs a b c
    rcases hv with rfl | rfl | rfl <;> cases h <;>
      simp_all [highPairs]

theorem spatial_iff {a b c : Nat} {i : Chart} (hi : i.val = [a,b,c]) {w : W}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 1 ≤ a ∧ a ≤ 8) (hb : 1 ≤ b ∧ b ≤ 8) (hc : 1 ≤ c ∧ c ≤ 8)
    (hz : ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0) :
    PrismGluing.InChart (cells i) w ↔
      (RealPrism.Low (pull a b c w) ∨ RealPrism.Mid (pull a b c w) ∨
       RealPrism.High (pull a b c w)) := by
  have low := (cell_of_pairs (lowPairs a b c) ha hb hc
    (by simp [lowPairs]) hz).trans (low_pairs_iff ab ac bc hz)
  have mid := (cell_of_pairs (midPairs a b c) ha hb hc
    (by simp [midPairs]) hz).trans (mid_pairs_iff ab ac bc hz)
  have high := (cell_of_pairs (highPairs a b c) ha hb hc
    (by simp [highPairs]) hz).trans (high_pairs_iff ab ac bc hz)
  have H : PrismGluing.InChart (cells i) w ↔
      ∃ f ∈ prismFacets i.val, PrismGluing.InCell (cell f) w := by
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,H⟩
      exact ⟨f,hf,H⟩
    · rintro ⟨f,hf,H⟩
      exact ⟨cell f, ⟨f,hf,rfl⟩,H⟩
  rw [H, hi]
  change (∃ f ∈ [sortFace (labels (highPairs a b c)),
    sortFace (labels (midPairs a b c)),sortFace (labels (lowPairs a b c))],
      PrismGluing.InCell (cell f) w) ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
  rw [low,mid,high]
  tauto

end DunceLift
open CollapseReplay DunceOverlap StaircaseBridge
namespace DunceLift
open CollapseReplay DunceOverlap StaircaseBridge

theorem expand_zero (a b c : Nat) (q : RealPrism.Weights) :
    ∀ v, v ∉ [a,b,c] → ∀ h, push a b c q v h = 0 := by
  intro v hv h
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hv
  simp [push,hv.1,hv.2.1,hv.2.2]

theorem restrict_zero {z : Nat → ℝ} {w : W} {a b c : Nat}
    (hw : PrismGluing.Fits z w) (hz : ∀ v, v ∉ [a,b,c] → z v = 0) :
    ∀ v, v ∉ [a,b,c] → ∀ h, w v h = 0 := by
  intro v hv h
  by_contra hn
  exact PrismGluing.base_nonzero_of_lift_nonzero hw hn (hz v hv)

def FitsAt (z : Nat → ℝ) (t : ℝ) (w : W) :=
  PrismGluing.Fits z w ∧ height w = t

theorem localLift_of_order {i : Chart} {a b c : Nat} (hi : i.val = [a,b,c])
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 1 ≤ a ∧ a ≤ 8) (hb : 1 ≤ b ∧ b ≤ 8) (hc : 1 ≤ c ∧ c ≤ 8)
    (z : Nat → ℝ) (t : ℝ) (hn : ∀ v, 0 ≤ z v)
    (hz : ∀ v, v ∉ [a,b,c] → z v = 0) (ht : 0 ≤ t) (hu : t ≤ z a + z b + z c) :
    ∃! w : W, FitsAt z t w ∧ PrismGluing.InChart (cells i) w := by
  have ha9 : a < 9 := by omega
  have hb9 : b < 9 := by omega
  have hc9 : c < 9 := by omega
  obtain ⟨q,⟨qf,qs⟩,uniq⟩ := RealPrism.prism_unique_lift
    (z a) (z b) (z c) t (hn a) (hn b) (hn c) ht hu
  let w := push a b c q
  have w0 := expand_zero a b c q
  have pullw : pull a b c w = q := pull_push ab ac bc q
  have wf : PrismGluing.Fits z w := by
    rcases qf with ⟨f1,f2,f3,f4,f5,f6,fa,fb,fc,ft⟩
    constructor
    · intro v h
      by_cases va : v = a
      · subst v
        cases h <;> simp [w,push] <;> assumption
      · by_cases vb : v = b
        · subst v
          cases h <;> simp [w,push,va] <;> assumption
        · by_cases vc : v = c
          · subst v
            cases h <;> simp [w,push,va,vb] <;> assumption
          · simp [w,push,va,vb,vc]
    · intro v
      by_cases va : v = a
      · subst v
        simpa [w,push] using fa
      · by_cases vb : v = b
        · subst v
          simpa [w,push,va] using fb
        · by_cases vc : v = c
          · subst v
            simpa [w,push,va,vb] using fc
          · simp [w,push,va,vb,vc,hz v (by simp [va,vb,vc])]
  have wh : height w = t := by
    rw [height_eq ab ac bc ha9 hb9 hc9 w0]
    exact congrArg (fun p : RealPrism.Weights => p.a1 + p.b1 + p.c1) pullw |>.trans
      qf.2.2.2.2.2.2.2.2.2
  refine ⟨w, ⟨⟨wf,wh⟩,(spatial_iff hi ab ac bc ha hb hc w0).mpr ?_⟩, ?_⟩
  · rw [pull_push ab ac bc]; exact qs
  · intro w' ⟨⟨wf',wh'⟩,ws'⟩
    have z' := restrict_zero wf' hz
    have wh3 := height_eq ab ac bc ha9 hb9 hc9 z'
    have qf' : RealPrism.Fits (z a) (z b) (z c) t (pull a b c w') :=
      ⟨wf'.1 a false,wf'.1 b false,wf'.1 c false,wf'.1 a true,wf'.1 b true,wf'.1 c true,
       wf'.2 a,wf'.2 b,wf'.2 c,wh3.symm.trans wh'⟩
    have qs' := (spatial_iff hi ab ac bc ha hb hc z').mp ws'
    have eq := uniq _ ⟨qf',qs'⟩
    rw [← push_pull z',eq]

def OrderOK (f : Face) : Bool :=
  match f with
  | [a,b,c] => a != b && a != c && b != c &&
      (1 ≤ a && a ≤ 8) && (1 ≤ b && b ≤ 8) && (1 ≤ c && c ≤ 8)
  | _ => false

theorem ordersOK : localOrders.all OrderOK = true := by decide +kernel

theorem unpack_order (i : Chart) :
    ∃ a b c, i.val = [a,b,c] ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (1 ≤ a ∧ a ≤ 8) ∧ (1 ≤ b ∧ b ≤ 8) ∧ (1 ≤ c ∧ c ≤ 8) := by
  have h := List.all_eq_true.mp ordersOK i.val i.property
  rcases e : i.val with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;> rw [e] at h
  all_goals try contradiction
  have H : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (1 ≤ a ∧ a ≤ 8) ∧
      (1 ≤ b ∧ b ≤ 8) ∧ (1 ≤ c ∧ c ≤ 8) := by
    simp [OrderOK, Bool.and_eq_true] at h
    tauto
  exact ⟨a,b,c,rfl,H⟩

/-- The base point is normalized, nonnegative, and carried by a base triangle. -/
def BasePoint (z : Nat → ℝ) : Prop :=
  (∀ v, 0 ≤ z v) ∧ height (fun v _ => z v) = 1 ∧
    ∃ i, PrismGluing.LiesOver (base i) z

theorem full_unique_lift (z : Nat → ℝ) (t : ℝ) (hz : BasePoint z)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃! w : W, FitsAt z t w ∧
      ∃ i, PrismGluing.LiesOver (base i) z ∧ PrismGluing.InChart (cells i) w := by
  have hl : ∀ i, PrismGluing.LiesOver (base i) z →
      ∃! w, PrismGluing.Fits z w ∧ height w = t ∧ PrismGluing.InChart (cells i) w := by
    intro i hi
    obtain ⟨a,b,c,e,ab,ac,bc,ha,hb,hc⟩ := unpack_order i
    have hzero : ∀ v, v ∉ [a,b,c] → z v = 0 := by
      intro v hv
      by_contra hn
      have H : v ∈ i.val := hi v hn
      exact hv (e ▸ H)
    have hs := height_eq (w := fun v _ => z v) ab ac bc
      (by omega) (by omega) (by omega) (fun v h _ => hzero v h)
    have H : t ≤ z a + z b + z c := by rw [← hs,hz.2.1]; exact hu
    simpa [FitsAt, and_assoc] using localLift_of_order e ab ac bc ha hb hc z t hz.1 hzero ht H
  simpa [FitsAt, and_assoc] using DunceOverlap.glued_lift height z t hz.2.2 hl

#print axioms full_unique_lift
end DunceLift
namespace DunceLift

/-- The ambient lift is supported in a tetrahedron of the exact collapse input. -/
def InReplay (w : W) : Prop :=
  ∃ f ∈ tetrahedra, PrismGluing.InCell (cell f) w

theorem inReplay_iff {z : Nat → ℝ} {w : W}
    (hz : BasePoint z) (hw : PrismGluing.Fits z w) :
    InReplay w ↔
      ∃ i, PrismGluing.LiesOver (base i) z ∧ PrismGluing.InChart (cells i) w := by
  constructor
  · rintro ⟨f,hf,H⟩
    rw [same_tetrahedra_as_replay] at hf
    obtain ⟨g,hg,hfg⟩ := List.mem_flatMap.mp hf
    let i : Chart := ⟨g,hg⟩
    refine ⟨i, ?_, cell f, ⟨f,hfg,rfl⟩, H⟩
    intro v hv
    obtain ⟨j,hj⟩ := hz.2.2
    have vj : v ∈ j.val := hj v hv
    obtain ⟨a,b,c,ej,_,_,_,ha,hb,hc⟩ := unpack_order j
    rw [ej] at vj
    have bv : 1 ≤ v ∧ v ≤ 8 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at vj
      rcases vj with rfl | rfl | rfl <;> assumption
    have hn : ∃ h : Bool, w v h ≠ 0 := by
      by_cases h : w v false = 0
      · refine ⟨true, ?_⟩
        intro h'
        exact hv (by simpa [h,h'] using (hw.2 v).symm)
      · exact ⟨false,h⟩
    obtain ⟨h,hn⟩ := hn
    have hlabel : label v h ∈ f := H v h hn
    obtain ⟨p,q,r,ei,_,_,_,hp,hq,hr⟩ := unpack_order i
    change f ∈ prismFacets i.val at hfg
    rw [ei] at hfg
    change f ∈ [sortFace (labels (highPairs p q r)),
      sortFace (labels (midPairs p q r)),sortFace (labels (lowPairs p q r))] at hfg
    have head {ss : List (Nat × Bool)} (hs : ∀ pair ∈ ss, pair.1 ∈ [p,q,r])
        (hf' : label v h ∈ sortFace (labels ss)) : v ∈ [p,q,r] := by
      obtain ⟨⟨u,k⟩,hus,hu⟩ := List.mem_map.mp ((mem_sortFace _ _).mp hf')
      have ub := hs (u,k) hus
      have bu : 1 ≤ u ∧ u ≤ 8 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ub
        rcases ub with rfl | rfl | rfl <;> assumption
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
  · rintro ⟨i,_,_,⟨f,hf,rfl⟩,H⟩
    exact ⟨f, same_tetrahedra_as_replay.symm ▸ List.mem_flatMap.mpr ⟨i.val,i.property,hf⟩,H⟩

/-- Existence and uniqueness over the very tetrahedra used by the 131-step certificate. -/
theorem replay_unique_lift (z : Nat → ℝ) (t : ℝ) (hz : BasePoint z)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃! w : W, FitsAt z t w ∧ InReplay w := by
  obtain ⟨w,⟨hw,hs⟩,hu'⟩ := full_unique_lift z t hz ht hu
  refine ⟨w, ⟨hw,(inReplay_iff hz hw.1).mpr hs⟩, ?_⟩
  intro w' h
  exact hu' w' ⟨h.1,(inReplay_iff hz h.1.1).mp h.2⟩

#print axioms replay_unique_lift
end DunceLift
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
namespace RealPrism

structure Weights where
  a0 : ℝ
  b0 : ℝ
  c0 : ℝ
  a1 : ℝ
  b1 : ℝ
  c1 : ℝ


def Fits (a b c t : ℝ) (w : Weights) : Prop :=
  0 ≤ w.a0 ∧ 0 ≤ w.b0 ∧ 0 ≤ w.c0 ∧
  0 ≤ w.a1 ∧ 0 ≤ w.b1 ∧ 0 ≤ w.c1 ∧
  w.a0 + w.a1 = a ∧ w.b0 + w.b1 = b ∧
  w.c0 + w.c1 = c ∧ w.a1 + w.b1 + w.c1 = t

def Low (w : Weights) : Prop := w.a1 = 0 ∧ w.b1 = 0
def Mid (w : Weights) : Prop := w.a1 = 0 ∧ w.c0 = 0
def High (w : Weights) : Prop := w.b0 = 0 ∧ w.c0 = 0

def low (a b c t : ℝ) : Weights := ⟨a,b,c-t,0,0,t⟩
def mid (a b c t : ℝ) : Weights := ⟨a,b+c-t,0,0,t-c,c⟩
def high (a b c t : ℝ) : Weights := ⟨a+b+c-t,0,0,t-b-c,b,c⟩

theorem low_fits (a b c t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hle : t ≤ c) : Fits a b c t (low a b c t) ∧ Low (low a b c t) := by
  simp [Fits, Low, low]
  repeat' apply And.intro
  all_goals linarith

theorem mid_fits (a b c t : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hlo : c ≤ t) (hhi : t ≤ b+c) : Fits a b c t (mid a b c t) ∧ Mid (mid a b c t) := by
  simp [Fits, Mid, mid]
  repeat' apply And.intro
  all_goals linarith

theorem high_fits (a b c t : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hlo : b+c ≤ t) (hhi : t ≤ a+b+c) :
    Fits a b c t (high a b c t) ∧ High (high a b c t) := by
  simp [Fits, High, high]
  repeat' apply And.intro
  all_goals linarith

-- Normalizing a+b+c to 1 gives the usual triangle prism.
theorem covers_prism (a b c t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ a+b+c) :
    ∃ w : Weights, Fits a b c t w ∧ (Low w ∨ Mid w ∨ High w) := by
  by_cases h : t ≤ c
  · obtain ⟨h1,h2⟩ := low_fits a b c t ha hb ht h
    exact ⟨_, h1, Or.inl h2⟩
  · by_cases h' : t ≤ b+c
    · obtain ⟨h1,h2⟩ := mid_fits a b c t ha hc (by linarith) h'
      exact ⟨_, h1, Or.inr (Or.inl h2)⟩
    · obtain ⟨h1,h2⟩ := high_fits a b c t hb hc (by linarith) hu
      exact ⟨_, h1, Or.inr (Or.inr h2)⟩

theorem low_mid_agree (a b c : ℝ) : low a b c c = mid a b c c := by
  simp [low, mid]


theorem mid_high_agree (a b c : ℝ) : mid a b c (b+c) = high a b c (b+c) := by
  simp [mid, high]


theorem unique_low (a b c t : ℝ) (w : Weights)
    (h : Fits a b c t w) (hs : Low w) : w = low a b c t := by
  cases w
  simp [Fits, Low, low] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  rcases hs with ⟨hs1,hs2⟩
  repeat' apply And.intro
  all_goals linarith

theorem unique_mid (a b c t : ℝ) (w : Weights)
    (h : Fits a b c t w) (hs : Mid w) : w = mid a b c t := by
  cases w
  simp [Fits, Mid, mid] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  rcases hs with ⟨hs1,hs2⟩
  repeat' apply And.intro
  all_goals linarith

theorem unique_high (a b c t : ℝ) (w : Weights)
    (h : Fits a b c t w) (hs : High w) : w = high a b c t := by
  cases w
  simp [Fits, High, high] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  rcases hs with ⟨hs1,hs2⟩
  repeat' apply And.intro
  all_goals linarith

#print axioms covers_prism
#print axioms low_mid_agree
#print axioms mid_high_agree
#print axioms unique_low
#print axioms unique_mid
#print axioms unique_high



/-- A canonical lift, with either choice giving the same lift at a seam. -/
noncomputable def liftPrism (a b c t : ℝ) : Weights :=
  if t ≤ c then low a b c t else
  if t ≤ b + c then mid a b c t else high a b c t

theorem liftPrism_valid (a b c t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ a+b+c) :
    Fits a b c t (liftPrism a b c t) ∧
      (Low (liftPrism a b c t) ∨ Mid (liftPrism a b c t) ∨ High (liftPrism a b c t)) := by
  unfold liftPrism
  split
  · rename_i h
    have H := low_fits a b c t ha hb ht h
    exact ⟨H.1, Or.inl H.2⟩
  · rename_i h
    split
    · rename_i h'
      have H := mid_fits a b c t ha hc (by linarith) h'
      exact ⟨H.1, Or.inr (Or.inl H.2)⟩
    · rename_i h'
      have H := high_fits a b c t hb hc (by linarith) hu
      exact ⟨H.1, Or.inr (Or.inr H.2)⟩

theorem liftPrism_unique (a b c t : ℝ) (w : Weights)
    (h : Fits a b c t w) (hs : Low w ∨ Mid w ∨ High w) :
    w = liftPrism a b c t := by
  have hl (H : Low w) : t ≤ c := by
    simp [Fits, Low] at *
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    rcases H with ⟨hs1,hs2⟩
    repeat' apply And.intro
    all_goals linarith
  have hm (H : Mid w) : c ≤ t ∧ t ≤ b+c := by
    simp [Fits, Mid] at *
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    rcases H with ⟨hs1,hs2⟩
    repeat' apply And.intro
    all_goals linarith
  have hh (H : High w) : b+c ≤ t ∧ 0 ≤ b := by
    simp [Fits, High] at *
    rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    rcases H with ⟨hs1,hs2⟩
    repeat' apply And.intro
    all_goals linarith
  rcases hs with H | H | H
  · simpa [liftPrism, hl H] using unique_low a b c t w h H
  · obtain ⟨Hlo,Hhi⟩ := hm H
    rw [unique_mid a b c t w h H]
    by_cases ht : t ≤ c
    · have he : t = c := by linarith
      subst t
      simpa [liftPrism] using (low_mid_agree a b c).symm
    · simp [liftPrism, ht, Hhi]
  · obtain ⟨Hlo,Hb⟩ := hh H
    rw [unique_high a b c t w h H]
    by_cases ht : t ≤ c
    · have he : t = c := by linarith
      have hb : b = 0 := by linarith
      subst b
      subst t
      have hmh := (mid_high_agree a 0 c).symm
      have H' : high a 0 c c = mid a 0 c c := by simpa only [zero_add] using hmh
      simpa [liftPrism] using H'.trans (low_mid_agree a 0 c).symm
    · by_cases htb : t ≤ b+c
      · have he : t = b+c := by linarith
        subst t
        simpa [liftPrism, ht] using (mid_high_agree a b c).symm
      · simp [liftPrism, ht, htb]

/-- One point of the entire glued prism, not just uniqueness within a chart. -/
theorem prism_unique_lift (a b c t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ a+b+c) :
    ∃ w : Weights, (Fits a b c t w ∧ (Low w ∨ Mid w ∨ High w)) ∧
      ∀ w' : Weights, Fits a b c t w' ∧ (Low w' ∨ Mid w' ∨ High w') → w' = w := by
  refine ⟨liftPrism a b c t, liftPrism_valid a b c t ha hb hc ht hu, ?_⟩
  intro w' H
  exact liftPrism_unique a b c t w' H.1 H.2

#print axioms prism_unique_lift
end RealPrism
import SimplexCollapse
import DunceProductChunk
open unitInterval
open scoped BigOperators

namespace CollapseSequence
open SimplexCollapse
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Family (V : Type*) := Set (Finset V)
abbrev Realize (K : Family V) := ↥(Carrier K)

noncomputable def includeFace {K L : Family V} (h : L ⊆ K) : C(Realize L, Realize K) :=
  ⟨fun x => ⟨x.val,carrier_mono h x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- A retraction together with a homotopy stationary on the entire final subcomplex. -/
structure Strong (K L : Family V) where
  sub : L ⊆ K
  collapse : C(Realize K, Realize L)
  deform : ContinuousMap.HomotopyRel (ContinuousMap.id (Realize K))
    ((includeFace sub).comp collapse) {x | x.val ∈ Carrier L}

omit [DecidableEq V] in
theorem Strong.keeps {K L : Family V} (D : Strong K L)
    (x : Realize K) (h : x.val ∈ Carrier L) : (D.collapse x).val = x.val :=
  congrArg Subtype.val (D.deform.fst_eq_snd h).symm

noncomputable def Strong.refl (K : Family V) : Strong K K where
  sub := fun _ h => h
  collapse := ContinuousMap.id (Realize K)
  deform := (ContinuousMap.HomotopyRel.refl _ _).cast rfl (by ext x; rfl)

noncomputable def Strong.one {K : Family V} {s : Finset V} {v : V}
    (h : FreePair K s v) : Strong K (Remain K s v) :=
  ⟨remain_le,retract h,deformation h⟩

noncomputable def Strong.trans {K L M : Family V}
    (A : Strong K L) (B : Strong L M) : Strong K M := by
  let i : C(Realize L, Realize K) := includeFace A.sub
  let r : C(Realize K, Realize L) := A.collapse
  let sub : M ⊆ K := fun _ hx => A.sub (B.sub hx)
  let S : Set (Realize K) := {x | x.val ∈ Carrier M}
  let first : ContinuousMap.HomotopyRel (ContinuousMap.id (Realize K)) (i.comp r) S :=
    { toHomotopy := A.deform.toHomotopy
      prop' := fun t x hx => A.deform.eq_fst t (carrier_mono B.sub hx) }
  let second : ContinuousMap.HomotopyRel (i.comp r)
      ((includeFace sub).comp (B.collapse.comp r)) S :=
    { toFun := fun q => i (B.deform (q.1,r q.2))
      continuous_toFun := i.continuous.comp
        (B.deform.toHomotopy.continuous.comp
          (continuous_fst.prodMk (r.continuous.comp continuous_snd)))
      map_zero_left := fun x => congrArg i (B.deform.toHomotopy.map_zero_left (r x))
      map_one_left := fun x => by
        have E := congrArg i (B.deform.toHomotopy.map_one_left (r x))
        exact E
      prop' := fun t x hx => by
        have E : (r x).val = x.val := A.keeps x (carrier_mono B.sub hx)
        have H : (r x).val ∈ Carrier M := E.symm ▸ hx
        exact congrArg i (B.deform.eq_fst t H) }
  exact ⟨sub, B.collapse.comp r, first.trans second⟩

#print axioms Strong.trans
end CollapseSequence

namespace CollapseSequence
open SimplexCollapse
open CollapseReplay (Face Complex Legal StrictFace erasePair ValidTrace)

abbrev Vertex := Fin 17

def code (a : Nat) : Vertex := Fin.ofNat 17 a
def encode (f : Face) : Finset Vertex := (f.map code).toFinset

def AsFamily (K : Complex) : Family Vertex := {s | ∃ f ∈ K, encode f = s}
def Good (f : Face) : Prop := f.Pairwise (· < ·) ∧ ∀ i ∈ f, i < 17
def AllGood (K : Complex) : Prop := ∀ f ∈ K, Good f

theorem encode_cons (a : Nat) (f : Face) :
    encode (a :: f) = insert (code a) (encode f) := by simp [encode]

theorem encode_mem {v : Vertex} {f : Face} :
    v ∈ encode f ↔ ∃ n ∈ f, code n = v := by simp [encode, List.mem_map]

theorem code_inj {a b : Nat} (ha : a < 17) (hb : b < 17) (e : code a = code b) : a = b := by
  have H := congrArg Fin.val e
  simpa [code, Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using H

theorem good_nodup {f : Face} (h : Good f) : f.Nodup :=
  h.1.imp (fun hlt => Nat.ne_of_lt hlt)

theorem encode_card {f : Face} (h : Good f) : (encode f).card = f.length := by
  have hn := (good_nodup h).map_on (f := code) (fun a ha b hb => code_inj (h.2 a ha) (h.2 b hb))
  simpa [encode] using List.toFinset_card_of_nodup hn

theorem encode_subset_iff {a b : Face} (ha : Good a) (hb : Good b) :
    encode a ⊆ encode b ↔ ∀ n ∈ a, n ∈ b := by
  constructor
  · intro h n hn
    obtain ⟨m,hm,e⟩ := encode_mem.mp (h (encode_mem.mpr ⟨n,hn,rfl⟩))
    exact code_inj (hb.2 m hm) (ha.2 n hn) e ▸ hm
  · intro h v hv
    obtain ⟨n,hn,rfl⟩ := encode_mem.mp hv
    exact encode_mem.mpr ⟨n,h n hn,rfl⟩

theorem encode_inj {a b : Face} (ha : Good a) (hb : Good b)
    (e : encode a = encode b) : a = b := by
  have hab := (encode_subset_iff ha hb).mp (e ▸ Finset.Subset.rfl)
  have hba := (encode_subset_iff hb ha).mp (e.symm ▸ Finset.Subset.rfl)
  have H : a.toFinset = b.toFinset := by
    ext i
    simpa using (show i ∈ a ↔ i ∈ b from ⟨hab i,hba i⟩)
  have P := List.perm_of_nodup_nodup_toFinset_eq (good_nodup ha) (good_nodup hb) H
  exact P.eq_of_pairwise (fun _ _ _ _ ab ba => (Nat.lt_asymm ab ba).elim) ha.1 hb.1

theorem erase_family {K : Complex} {a b : Face} (G : AllGood K)
    (ha : a ∈ K) (hb : b ∈ K) :
    AsFamily (erasePair K a b) =
      {q | q ∈ AsFamily K ∧ q ≠ encode a ∧ q ≠ encode b} := by
  ext q
  constructor
  · rintro ⟨f,hf,rfl⟩
    have h : f ∈ K ∧ f ≠ a ∧ f ≠ b := by simpa [erasePair] using hf
    exact ⟨⟨f,h.1,rfl⟩,fun E => h.2.1 (encode_inj (G f h.1) (G a ha) E),
      fun E => h.2.2 (encode_inj (G f h.1) (G b hb) E)⟩
  · rintro ⟨⟨f,hf,rfl⟩,hna,hnb⟩
    exact ⟨f, by simpa [erasePair] using
      (show f ∈ K ∧ f ≠ a ∧ f ≠ b from ⟨hf,fun e => hna (congrArg encode e),fun e => hnb (congrArg encode e)⟩),rfl⟩

def Down (K : Family Vertex) : Prop :=
  ∀ {f q}, f ∈ K → q ⊆ f → q.Nonempty → q ∈ K

theorem legal_freePair {K : Complex} {a b : Face}
    (G : AllGood K) (D : Down (AsFamily K)) (h : Legal K a b) :
    ∃ v, encode b = insert v (encode a) ∧ FreePair (AsFamily K) (encode a) v := by
  obtain ⟨hne,ha,hb,⟨hlt,hsub⟩,hlen,hu⟩ := h
  have GA := G a ha
  have GB := G b hb
  have inc := (encode_subset_iff GA GB).2 hsub
  have small : (encode a).card < (encode b).card := by simpa [encode_card GA,encode_card GB] using hlt
  obtain ⟨v,hvb,hva⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun e => (small.ne (congrArg Finset.card e))⟩)
  have eq : insert v (encode a) = encode b := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hvb inc)
    rw [Finset.card_insert_of_notMem hva,encode_card GA,encode_card GB,hlen]
  refine ⟨v,eq.symm,⟨?_,hva,⟨b,hb,eq.symm⟩,?_,fun hq hsub' hn => D hq hsub' hn⟩⟩
  · cases a with
    | nil => exact (hne rfl).elim
    | cons n ns => rw [encode_cons]; exact ⟨code n,Finset.mem_insert_self _ _⟩
  · rintro q ⟨f,hf,rfl⟩ hs
    by_cases e : encode f = encode a
    · exact Or.inl e
    · right
      rw [eq]
      apply congrArg encode
      apply hu f hf
      have GF := G f hf
      have H := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm e⟩)
      rw [encode_card GA,encode_card GF] at H
      exact ⟨H,(encode_subset_iff GA GF).1 hs⟩

theorem finite_trace {K L : Complex} {ms : List CollapseReplay.Move}
    (trace : ValidTrace K ms L) (G : AllGood K) (D : Down (AsFamily K)) :
    Nonempty (Strong (AsFamily K) (AsFamily L)) := by
  induction trace with
  | done => exact ⟨Strong.refl _⟩
  | @step K L a b ms hl _ ih =>
    obtain ⟨v,eq,free⟩ := legal_freePair G D hl
    have next : AsFamily (erasePair K a b) = Remain (AsFamily K) (encode a) v := by
      rw [erase_family G hl.2.1 hl.2.2.1, eq]
      rfl
    have GN : AllGood (erasePair K a b) := by
      intro f hf
      exact G f (List.mem_filter.mp hf).1
    have DN : Down (AsFamily (erasePair K a b)) := by
      rw [next]
      exact fun hf hs hn => remain_closedDown free hf hs hn
    obtain ⟨B⟩ := ih GN DN
    have A : Strong (AsFamily K) (AsFamily (erasePair K a b)) := next.symm ▸ Strong.one free
    exact ⟨A.trans B⟩

#print axioms finite_trace
end CollapseSequence

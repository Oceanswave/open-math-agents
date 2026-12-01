import Mathlib

namespace ExtremalQuotient

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- An extremal subcone in the sense of Datta, Schwede and Tucker. -/
def Extremal (C F : ConvexCone K V) : Prop :=
  F ≤ C ∧ ∀ {x y : V}, x ∈ C → y ∈ C → x+y ∈ F → x ∈ F ∧ y ∈ F

private lemma span_difference
    (F : ConvexCone K V) (h₀ : 0 ∈ F) {x : V} (hx : x ∈ Submodule.span K (F : Set V)) :
    ∃ a ∈ F, ∃ b ∈ F, x = a - b := by
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨x,h,0,h₀,(sub_zero x).symm⟩
  | zero => exact ⟨0,h₀,0,h₀,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    obtain ⟨c,hc,d,hd,rfl⟩ := jh
    exact ⟨a+c,F.add_mem ha hc,b+d,F.add_mem hb hd,by abel⟩
  | smul r x _ ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ih
    rcases lt_trichotomy r 0 with h | rfl | h
    · exact ⟨_,F.smul_mem (neg_pos.mpr h) hb,_,F.smul_mem (neg_pos.mpr h) ha, by rw [smul_sub, neg_smul, neg_smul]; abel⟩
    · exact ⟨0,h₀,0,h₀,by simp⟩
    · exact ⟨_,F.smul_mem h ha,_,F.smul_mem h hb,smul_sub ..⟩

omit [IsStrictOrderedRing K] in
/-- A linear image is salient precisely when the kernel cuts out an extremal subcone. -/
theorem salient_iff_kernel {U : Type*} [AddCommGroup U] [Module K U]
    (C : ConvexCone K V) (f : V →ₗ[K] U) :
    (C.map f).Salient ↔ ∀ x ∈ C, ∀ y ∈ C, f (x+y) = 0 → f x = 0 := by
  constructor
  · intro h x hx y hy hsum
    by_contra hne
    apply h (f x) ⟨x,hx,rfl⟩ hne
    exact ⟨y,hy, eq_neg_of_add_eq_zero_right (by simpa using hsum)⟩
  · rintro h _ ⟨x,hx,rfl⟩ hne ⟨y,hy,heq⟩
    exact hne (h x hx y hy (by rw [map_add, heq, add_neg_cancel]))

variable (C F : ConvexCone K V)

abbrev W := Submodule.span K (F : Set V)

/-- Inside the ambient cone an extremal subcone above `F` contains whole projection fibers. -/
theorem mem_of_same_image (h₀ : 0 ∈ F) {G : ConvexCone K V} (hG : Extremal C G)
    (hFG : F ≤ G) {x z : V} (hx : x ∈ C) (hz : z ∈ G)
    (heq : (W F).mkQ x = (W F).mkQ z) : x ∈ G := by
  have hd : x-z ∈ W F := (Submodule.Quotient.mk_eq_zero _).mp (by
    change (W F).mkQ (x-z) = 0; rw [map_sub, heq, sub_self])
  obtain ⟨a,ha,b,hb,e⟩ := span_difference F h₀ hd
  have he : x+b=z+a := by linear_combination (norm := abel) e
  exact (hG.2 hx (hG.1 (hFG hb)) (he ▸ G.add_mem hz (hFG ha))).1

private theorem image_extremal (h₀ : 0 ∈ F) {G : ConvexCone K V} (hG : Extremal C G)
    (hFG : F ≤ G) : Extremal (C.map (W F).mkQ) (G.map (W F).mkQ) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hG.1 hx,rfl⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    have hxy := mem_of_same_image C F h₀ hG hFG (C.add_mem hx hy) hz
      (by simpa only [map_add] using he.symm)
    exact ⟨⟨x,(hG.2 hx hy hxy).1,rfl⟩, ⟨y,(hG.2 hx hy hxy).2,rfl⟩⟩

/-- Quotienting by `span F` identifies the interval above `F` with the extremal
subcones of the image that contain zero. The inverse intersects the preimage with `C`. -/
def correspondence (hF : Extremal C F) (h₀ : 0 ∈ F) :
    {G : ConvexCone K V // Extremal C G ∧ F ≤ G} ≃o
    {H : ConvexCone K (V ⧸ W F) // Extremal (C.map (W F).mkQ) H ∧ 0 ∈ H} where
  toFun G := ⟨G.1.map (W F).mkQ, image_extremal C F h₀ G.2.1 G.2.2,
    ⟨0,G.2.2 h₀,map_zero _⟩⟩
  invFun H := ⟨C ⊓ H.1.comap (W F).mkQ, ⟨inf_le_left, by
    intro x y hx hy hxy
    obtain ⟨hu,hv⟩ := H.2.1.2 (show (W F).mkQ x ∈ C.map _ from ⟨x,hx,rfl⟩)
      (show (W F).mkQ y ∈ C.map _ from ⟨y,hy,rfl⟩)
      (by rw [← map_add]; exact hxy.2)
    exact ⟨⟨hx,hu⟩,⟨hy,hv⟩⟩⟩, fun x hx => ⟨hF.1 hx, by
      change (W F).mkQ x ∈ H.1
      rw [show (W F).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)]
      exact H.2.2⟩⟩
  left_inv G := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨hx,z,hz,he⟩
      exact mem_of_same_image C F h₀ G.2.1 G.2.2 hx hz he.symm
    · intro hx; exact ⟨G.2.1.1 hx, x,hx,rfl⟩
  right_inv H := by
    apply Subtype.ext
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx.2
    · intro hq
      obtain ⟨x,hx,rfl⟩ := H.2.1.1 hq
      exact ⟨x,⟨hx,hq⟩,rfl⟩
  map_rel_iff' := by
    intro G H
    constructor
    · intro h x hx
      obtain ⟨z,hz,he⟩ := h (show (W F).mkQ x ∈ G.1.map _ from ⟨x,hx,rfl⟩)
      exact mem_of_same_image C F h₀ H.2.1 H.2.2 (G.2.1.1 hx) hz he.symm
    · rintro h _ ⟨x,hx,rfl⟩; exact ⟨x,h hx,rfl⟩

/-- An exposed subcone is the zero section of a linear form nonnegative on the cone. -/
def Exposed {U : Type*} [AddCommGroup U] [Module K U] (D H : ConvexCone K U) :=
  ∃ φ : U →ₗ[K] K, (∀ x ∈ D, 0 ≤ φ x) ∧ ∀ x, x ∈ H ↔ x ∈ D ∧ φ x = 0

/-- The correspondence preserves exactly those subcones cut out by supporting linear forms. -/
theorem exposed_iff (h₀ : 0 ∈ F) {G : ConvexCone K V} (hG : Extremal C G) (hFG : F ≤ G) :
    Exposed C G ↔ Exposed (C.map (W F).mkQ) (G.map (W F).mkQ) := by
  constructor
  · rintro ⟨φ,hpos,hker⟩
    have hann : W F ≤ LinearMap.ker φ := Submodule.span_le.mpr (fun x hx => ((hker x).mp (hFG hx)).2)
    refine ⟨(W F).liftQ φ hann, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩; exact hpos x hx
    · intro q
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hG.1 hx,rfl⟩, ((hker x).mp hx).2⟩
      · rintro ⟨⟨x,hx,rfl⟩,hzero⟩
        exact ⟨x,(hker x).mpr ⟨hx,hzero⟩,rfl⟩
  · rintro ⟨ψ,hpos,hker⟩
    refine ⟨ψ.comp (W F).mkQ, fun x hx => hpos _ ⟨x,hx,rfl⟩, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨hG.1 hx, ((hker _).mp ⟨x,hx,rfl⟩).2⟩
    · rintro ⟨hx,hzero⟩
      obtain ⟨z,hz,he⟩ := (hker _).mpr ⟨⟨x,hx,rfl⟩,hzero⟩
      exact mem_of_same_image C F h₀ hG hFG hx hz he.symm

#print axioms salient_iff_kernel
#print axioms correspondence
#print axioms exposed_iff
end ExtremalQuotient

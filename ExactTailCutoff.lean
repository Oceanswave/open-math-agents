import DirectedRationalTails
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def tailCutoff (N D:ℕ):ℕ:=Nat.sqrt ((D-1)/N)

theorem tail_cutoff_iff {N D Q:ℕ} (np:0<N) (dp:0<D):
    tailCutoff N D≤Q ↔ D≤(Q+1)^2*N:=by
  change Nat.sqrt ((D-1)/N)≤Q ↔ _
  rw [←Nat.lt_succ_iff,Nat.sqrt_lt',Nat.div_lt_iff_lt_mul np]
  change D-1 < (Q+1)^2*N ↔ D≤(Q+1)^2*N
  omega

theorem tail_cutoff_real {N D Q:ℕ} (np:0<N) (dp:0<D):
    tailCutoff N D≤Q ↔ 1/((Q:ℝ)+1)^2≤(N:ℝ)/D:=by
  rw [tail_cutoff_iff np dp,div_le_div_iff₀ (by positivity) (by exact_mod_cast dp)]
  rw [one_mul,mul_comm]
  exact_mod_cast Iff.rfl

theorem sided_cutoff_mono {f:ℝ→ℝ} {P Q:ℕ} (le_:P≤Q) (dir:Bool) (v:ℚ⊕(ℕ×ℕ)):
    sidedArc f Q dir v ⊆ sidedArc f P dir v:=by
  cases v with
  | inl r=>exact Subset.rfl
  | inr v=>
    obtain ⟨p,q⟩:=v
    intro x hit
    obtain ⟨large,fit,close,side⟩:=signed_conditions.mp hit
    exact signed_conditions.mpr ⟨le_.trans_lt large,fit,close,side⟩

theorem rational_tail_mono {f:ℝ→ℝ} {P Q:ℕ} (le_:P≤Q) {dir:Bool} {l h:ℚ}
    (tail:rationalTail f Q dir l h):rationalTail f P dir l h:=by
  obtain ⟨S,test⟩:=tail
  refine ⟨S,?_⟩
  intro x w
  obtain ⟨v,in_,hit⟩:=test x w
  exact ⟨v,in_,sided_cutoff_mono le_ dir v hit⟩

theorem effective_at_minimum {f:ℝ→ℝ} {r y:ℚ} {N D:ℕ}
    (np:0<N) (dp:0<D) (gap:|(y:ℝ)-r|=(N:ℝ)/D):effectiveTail f r y ↔
    (if r < y then rationalTail f (tailCutoff N D) false y (3/7)
     else rationalTail f (tailCutoff N D) true (5/12) y):=by
  constructor
  · rintro ⟨Q,scale,test⟩
    rw [gap] at scale
    have le_:tailCutoff N D≤Q:=(tail_cutoff_real np dp).mpr scale
    by_cases sg:r < y
    · rw [if_pos sg] at test ⊢;exact rational_tail_mono le_ test
    · rw [if_neg sg] at test ⊢;exact rational_tail_mono le_ test
  · intro tail
    refine ⟨_,?_,tail⟩
    rw [gap];exact (tail_cutoff_real np dp).mp le_rfl

theorem unique_rational_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (unique:¬twoLower f):
    ∀ Q:ℕ,∀ dir:Bool,rationalSignedCover f Q dir:=by
  intro Q dir
  exact (rational_signed_iff hf Q dir).mpr ((signed_cover_iff f Q dir).mpr (fun _=>cover_if_unique hf unique Q dir))

theorem certified_tail_range {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r y:ℚ}
    (seed:y∈Icc (5/12:ℚ) (3/7)) (scale:1/((↑((2:ℕ)^5716230):ℝ)+1)^2≤|(y:ℝ)-r|):effectiveTail f r y:=by
  exact tail_from_full_at seed scale (fun dir=>rational_signed_range hf (Q:=2^5716230) le_rfl dir)

#print axioms tail_cutoff_iff
#print axioms tail_cutoff_real
#print axioms effective_at_minimum
#print axioms certified_tail_range
end MinkowskiSeparation.MixedGrowth.Chords


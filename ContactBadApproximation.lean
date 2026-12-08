import NondyadicRecurrence
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem graph_bad_of_mix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Ioo (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) {B:ℕ} (mix:∀ m:ℕ,Mixed (bit (f x)) m (m+B)):
    BadlyApproximable x:=by
  let C:ℝ:=(2*2^B:ℕ)
  have cp:0 < C:=by dsimp [C];positivity
  refine ⟨min (1/C) x,lt_min (by positivity) dom.1,?_⟩
  intro p q qp
  cases p with
  | ofNat k=>
    apply (min_le_left ..).trans
    apply (div_le_iff₀ cp).mpr
    have h:=graph_gap_of_mixed hf ⟨dom.1.le,dom.2.le⟩ unit nd mix k q qp
    change 1≤C*(q:ℝ)^2*|x-(k:ℝ)/q| at h
    change 1≤(q:ℝ)^2*|x-((k:ℤ):ℝ)/q| *C
    rw [Int.cast_natCast];linarith only [h]
  | negSucc k=>
    apply (min_le_right ..).trans
    have nz:((Int.negSucc k:ℤ):ℝ)≤0:=by rw [Int.cast_negSucc];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k]
    have dx:=div_nonpos_of_nonpos_of_nonneg nz (show (0:ℝ)≤q by positivity)
    have sep:x≤|x-((Int.negSucc k:ℤ):ℝ)/q|:=(show x≤x-((Int.negSucc k:ℤ):ℝ)/q by linarith only [dx]).trans (le_abs_self _)
    have one:1≤(q:ℝ):=by exact_mod_cast qp
    exact sep.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one))

theorem signed_bad_of_mix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {B:ℕ} (mix:∀ m:ℕ,Mixed (bit x) m (m+B)):
    BadlyApproximable x:=by
  have xu:x<1:=by linarith [half.2]
  have nd:Nondyadic x:=fun t j=>Orbit.no_left_dyadic hf half fx t j
  exact graph_bad_of_mix hf ⟨half.1,xu⟩ (by rw [fx];exact ⟨half.1.le,xu⟩) (by rwa [fx]) (by simpa only [fx] using mix)

theorem tangent_badly_approximable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):BadlyApproximable x:=by
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have recur:=nondyadic_recurrent half.1.le nd
  rcases contact with peak|valley
  · have words:=max_forbidden hf ⟨half.1.le,by linarith [half.2]⟩ fx nd peak
    obtain ⟨B,mix⟩:=spacing_mix (oriented_spacing words recur) recur
    exact signed_bad_of_mix hf half fx mix
  · have recur':=recurrence_flip recur
    obtain ⟨B,mix⟩:=spacing_mix (oriented_spacing (min_forbidden hf half fx valley) recur') recur'
    apply signed_bad_of_mix hf half fx (B:=B)
    intro m v;obtain ⟨j,low,hi,val⟩:=mix m (!v)
    exact ⟨j,low,hi,by simpa using congrArg Bool.not val⟩

#print axioms signed_bad_of_mix
#print axioms tangent_badly_approximable
end MinkowskiSeparation.MixedGrowth.Chords


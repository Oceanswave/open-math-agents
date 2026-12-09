import OrbitSixSteps
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem normalized_abs (b h:ℕ) (s:Bool) (x:ℝ):
    |imageCoord b h s x|=(2:ℝ)^level b*|x-ordinate b h|:=by
  have E:(2:ℝ)^level b*ordinate b h=anchor h:=by unfold ordinate;field_simp
  have nz:0≤(2:ℝ)^level b:=by positivity
  rw [←abs_of_nonneg nz,←abs_mul,mul_sub,E]
  cases s <;> simp [imageCoord,orient]
  exact abs_sub_comm ..

theorem boxed_fixed_location {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} (win:inner b h)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ 3/256 ≤ imageCoord b h s x ∧ imageCoord b h s x ≤ 1/64:=by
  let i:=if s then 2^6*anchor h else 2^6*anchor h-1
  have E:reversedEdge (level b+6) i:=window_at_six win s box
  obtain ⟨x,⟨fx,path⟩,_⟩:=descending_fixed hf E
  have cell:x∈Bisection.cell (level b+6) i:=by simpa [descentCell,descent] using path 0
  have ineq:=(position_in_fan b h 6 s).mp cell
  have seed:=(reversed_cell_images hf E cell).2.1
  have U:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have H:=(advance_six_from hf win box x U ineq.1).2.2.2.2.2
  have F:(f^[6]) x=x:=Function.iterate_fixed fx 6
  rw [F] at H
  exact ⟨x,seed,fx,H,by norm_num [imageCoord] at ineq ⊢;exact ineq.2⟩

theorem rational_or_dyadic_orbit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    (∃p q:ℕ,2^11432737<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃n j:ℕ,22865462<n ∧ Odd j ∧ j<2^n ∧
      let y:ℝ:=(j:ℝ)/2^n
      (∀k:ℕ,(2:ℝ)^n*|(f^[k]) y-y| ≤ 1/64) ∧
      (∀k:ℕ,3/256 ≤ (2:ℝ)^n*|(f^[k+6]) y-y|) ∧
      (7/1024 ≤ (2:ℝ)^n*|f y-y| ∧ (2:ℝ)^n*|f y-y| ≤ 127/16384) ∧
      (∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ 3/256 ≤ (2:ℝ)^n*|x-y| ∧ (2:ℝ)^n*|x-y| ≤ 1/64):=by
  have rev:reversedRow:=by
    by_contra none
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>none (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
  by_cases fl:floorBound (49/400)
  · right
    obtain ⟨b,h,s,win,edge,edge6,box,_,trap⟩:=trapped_anchor hf fl rev
    have pos (k:ℕ):0 ≤ imageCoord b h s ((f^[k]) (ordinate b h)):=(trap k).1
    have late:22865466<level b+4:=reversal_frontier_20000000 edge
    refine ⟨level b,anchor h,by omega,⟨h,rfl⟩,inner_fit win,?_,?_,?_,?_⟩
    · intro k
      rw [←show ordinate b h=(anchor h:ℝ)/2^level b from rfl,←normalized_abs b h s,abs_of_nonneg (pos k)]
      exact (trap k).2
    · intro k
      rw [←show ordinate b h=(anchor h:ℝ)/2^level b from rfl,←normalized_abs b h s,abs_of_nonneg (pos (k+6))]
      exact (after_six_lower hf win box edge6 k).2.2.2.2.2
    · change 7/1024 ≤ (2:ℝ)^level b*|f (ordinate b h)-ordinate b h| ∧ (2:ℝ)^level b*|f (ordinate b h)-ordinate b h| ≤ 127/16384
      have H:= (after_six_lower hf win box edge6 0).1
      have G:= (first_three_upper hf win box).1
      have p:0 ≤ imageCoord b h s (f (ordinate b h)):=by simpa only [Function.iterate_one] using pos 1
      rw [←normalized_abs b h s,abs_of_nonneg p]
      exact ⟨H,G⟩
    · obtain ⟨x,seed,fx,l,u⟩:=boxed_fixed_location hf win box
      refine ⟨x,seed,fx,?_⟩
      rw [←show ordinate b h=(anchor h:ℝ)/2^level b from rfl,←normalized_abs b h s,abs_of_nonneg (by linarith only [l])]
      exact ⟨l,u⟩
  left
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (c:=49/400) (by norm_num) (fun all_=>False.elim (fl all_)) hf rev
  refine ⟨p,q,?_,cop,win,by linarith only [hit]⟩
  have huge:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
  by_contra! bounded
  have base:=Jump.global11432737 hf pp pq cop (huge.trans large) bounded
  have g:=(div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos qp))).mp base
  linarith only [hit,g]
#print axioms boxed_fixed_location
#print axioms rational_or_dyadic_orbit
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

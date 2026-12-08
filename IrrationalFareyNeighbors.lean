import OneSidedFareyApproximants
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem irrational_neighbors {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (domain:x∈Icc (0:ℝ) 1) (irr:Irrational x) (Q:ℕ) (dir:Bool):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
      (if dir then x < (p:ℝ)/q else (p:ℝ)/q < x) := by
  let y:=f x
  have different (n j:ℕ):x≠point n j:=by
    intro eq;apply irr
    refine ⟨((vertex n j).1:ℚ)/(vertex n j).2,?_⟩
    rw [eq];push_cast;rfl
  have nd:Nondyadic y:=fun n j h=>different n j (Orbit.dyadic_fiber hf domain _ _ h)
  obtain ⟨i,fit,_,_,low,high⟩:=locate hf domain 0
  have i0:i=0:=by simpa using fit
  rw [i0] at low high
  have yp:0≤y:=by simpa [y] using low
  have top:y≤1:=by simpa [y] using high
  have yu:y<1:=top.lt_of_ne (by simpa using nd 0 1)
  have all_ (n:ℕ):let i:=address y n;i<2^n ∧ point n i < x ∧ x < point n (i+1):=by
    obtain ⟨sz,L,R⟩:=located_address hf domain yp nd n
    let i:=address y n
    have B:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
    have D:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
    have l:point n i≤x:=(div_le_iff₀ B).mpr L
    have r:x≤point n (i+1):=(le_div_iff₀ D).mpr R
    exact ⟨sz,l.lt_of_ne (different n i).symm,r.lt_of_ne (different n (i+1))⟩
  obtain ⟨N,size⟩:=eventual_height_of_late_bits (bit y) (nondyadic_late_bit yp nd) Q
  obtain ⟨n,late,digit⟩:=nondyadic_late_bit yp nd N dir
  let i:=address y (n+1)
  let j:=if dir then i+1 else i
  have hit:=matched_endpoint_approx (x:=x) (y:=y) ⟨yp,yu⟩ all_ n
  rw [digit] at hit
  obtain ⟨cop,near,side⟩:=hit
  have h:=size (n+1) (by omega)
  unfold height at h;rw [pair_address yp yu] at h
  change Q < min (vertex (n+1) i).2 (vertex (n+1) (i+1)).2 at h
  have large:Q < (vertex (n+1) j).2:=by
    cases dir
    · exact h.trans_le (min_le_left ..)
    · exact h.trans_le (min_le_right ..)
  exact ⟨_,_,large,cop,near,side⟩

theorem neighbors_near {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a b:ℝ}
    (domain:x∈Icc (0:ℝ) 1) (irr:Irrational x) (loc:x∈Ioo a b) (Q:ℕ) (dir:Bool):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo a b ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < 1 ∧
      (if dir then x < (p:ℝ)/q else (p:ℝ)/q < x) := by
  obtain ⟨T,stay⟩:=good_approximants_eventually_inside loc
  obtain ⟨p,q,large,cop,small,side⟩:=irrational_neighbors hf domain irr (max Q T) dir
  exact ⟨p,q,by omega,cop,stay p q (by omega) small.le,small,side⟩

#print axioms irrational_neighbors
#print axioms neighbors_near
end MinkowskiSeparation.MixedGrowth.Chords


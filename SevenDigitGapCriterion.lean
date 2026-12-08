import SignedDyadicFans
import FiniteDyadicStepCensus
open private MinkowskiSeparation.MixedGrowth.signed_strip from SignedDyadicFans
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
theorem signed_dyadic_gap_at {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (fit : i+1 < 2^n) (t : ℕ) :
    let y:=((i+1:ℕ):ℝ)/(2^n:ℕ)
    |f y-y| < 1/(2:ℝ)^(n+t) ↔
      -(2:ℤ)^n<(den n i+(t:ℤ)*den n (i+1))*fanResidual n i ∧
      (den n (i+2)+(t:ℤ)*den n (i+1))*fanResidual n i<(2:ℤ)^n := by
  let b:=vertex n i
  let v:=vertex n (i+1)
  let d:=vertex n (i+2)
  have L:(b.2:ℤ)*v.1-b.1*v.2=1:=by
    have h:(b.2:ℤ)*v.1=b.1*v.2+1:=by exact_mod_cast oriented n i (by omega)
    omega
  have R:(v.2:ℤ)*d.1-v.1*d.2=1:=by
    have h:(v.2:ℤ)*d.1=v.1*d.2+1:=by exact_mod_cast oriented n (i+1) fit
    omega
  have vp:0<(v.2:ℤ):=by exact_mod_cast positive n (i+1)
  have crit:=MinkowskiSeparation.MixedGrowth.signed_strip (j:=((i+1:ℕ):ℤ)) (Q:=(2:ℤ)^n) (t:=(t:ℤ)) vp L R
  let lower:=fanNeighbor b v t
  let upper:=fanNeighbor d v t
  dsimp only
  have key:=dyadic_fan_gap_at hf fit t
  dsimp only at key
  apply key.trans
  dsimp only [lower,upper,fanNeighbor,b,v,d]
  unfold fanResidual den
  dsimp only [b,v,d] at crit
  exact_mod_cast crit

#print axioms signed_dyadic_gap_at
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
theorem five_from_seven_digits {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (noc : ¬lowerContact f)
    (escape : ∀ j n : ℕ,j%2=1 → 11432464<n → (j:ℝ)/2^n∈Ioo (5/12:ℝ) (3/7) →
      1/128 ≤ normalizedStep f n j) : (unitFixed f).Finite ∧ (unitFixed f).ncard=5 := by
  have none : ¬reversedRow:=by
    intro present
    obtain ⟨j,n,odd,deep,win,small⟩:=reversal_needs_late_return hf present
    exact not_lt_of_ge (escape j n odd deep win) small
  have all_ (k:ℕ):(reversedEdges (5+k)).card≤0:=by
    have eq:reversedEdges (5+k)=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun j hit=>
      none (integer_row_adjacent.mpr ⟨5+k,j,mem_reversedEdges.mp hit⟩)
    simp [eq]
  obtain ⟨fin,ub⟩:=(census_cap hf noc 0).mpr all_
  have lb:=reversal_lower_card hf fin 0
  exact ⟨fin,by omega⟩

#print axioms five_from_seven_digits
end MinkowskiSeparation.MixedGrowth.Chords

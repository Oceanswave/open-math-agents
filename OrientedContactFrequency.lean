import TransientContactFactors
import TraceSlopeEnclosure
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket Set Filter OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
open scoped Topology
noncomputable section

theorem zero_prefix_flip (s:ℕ→Bool) (n:ℕ):zeroPrefix (fun j=>!(s j)) n=(n:ℤ)-zeroPrefix s n:=by
  induction n with
  | zero=>simp [zeroPrefix]
  | succ i ih=>simp only [zeroPrefix,ih,Nat.cast_add_one];rcases Bool.eq_false_or_eq_true (s i) with e|e <;> simp [e] <;> omega

theorem zero_count_flip (s:ℕ→Bool) (p r:ℕ):
    subcounts (zeroPrefix (fun j=>!(s j))) p r=(r:ℤ)-subcounts (zeroPrefix s) p r:=by
  unfold subcounts;rw [zero_prefix_flip,zero_prefix_flip,Nat.cast_add];ring

theorem lower_minimum_zero_frequency {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x) {ε:ℝ} (ep:0 < ε):
    ∃N:ℕ,∀l≥N,∀p:ℕ,|(subcounts (zeroPrefix (bit x)) p l:ℝ)/(l:ℝ)-(1-traceSlope)| < ε:=by
  have c:=reflected_peak hf half fx valley
  obtain ⟨N,all_⟩:=uniform_contact_frequency_interior hf c ep
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have eq:bit (1-x)=(fun j=>!(bit x j)):=funext (reflected_bit unit nd)
  refine ⟨max N 1,?_⟩
  intro l fit p
  have h:=all_ l (by omega) p
  rw [eq,zero_count_flip,Int.cast_sub,Int.cast_natCast,sub_div,div_self (by exact_mod_cast (by omega : l≠0))] at h
  rw [show (subcounts (zeroPrefix (bit x)) p l:ℝ)/(l:ℝ)-(1-traceSlope)=
    -(1-(subcounts (zeroPrefix (bit x)) p l:ℝ)/(l:ℝ)-traceSlope) by ring,abs_neg]
  exact h

theorem suffix_prefixes_at_extremum {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (edge:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):
    ∃C:ℕ,∀T:ℕ,∃K:ℕ,∀p≥K,block (bit x) p (400*(T+C+3))≠block (bit x) T (400*(T+C+3)):=by
  rcases edge with peak|valley
  · exact transient_suffix_prefixes hf (lower_peak hf half fx peak)
  · obtain ⟨C,each⟩:=transient_suffix_prefixes hf (reflected_peak hf half fx valley)
    have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
    have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
    have eq:bit (1-x)=(fun j=>!(bit x j)):=funext (reflected_bit unit nd)
    refine ⟨C,?_⟩
    intro T
    obtain ⟨K,absent⟩:=each T
    refine ⟨K,?_⟩
    intro p pk same
    apply absent p pk
    rw [eq]
    have a:=flipped_block (bit x) p (400*(T+C+3))
    have b:=flipped_block (bit x) T (400*(T+C+3))
    omega

#print axioms uniform_contact_frequency_interior
#print axioms lower_minimum_zero_frequency
#print axioms necessary_cutoff_growth
#print axioms finite_occurrence_factors
#print axioms suffix_prefixes_at_extremum
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


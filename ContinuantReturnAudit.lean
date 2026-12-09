import CalibratedDyadicReturn
import HundredTrillionPhase
import GrowingPhasePeriods
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem rational_or_period_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)) :
    (∃p q:ℕ,2^18293230<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃b h:ℕ,∃s:Bool,HistoryPacket b h s ∧ 36586453<level b ∧
      (∀n:ℕ,n≤b → let v:=backWeights (recentBits n (rowCode h s)) 1 1;
                    49*v.2^2+400*v.1*v.2 < 50+504*2^(n+1)) ∧
      ∀t r:ℕ,qden b h=2^t*r → Odd r → 100000000000000<r := by
  rcases sharp_frontier_alternative hf extra with g|⟨b,h,s,D,late,_,_,_,_,_⟩
  · exact Or.inl g
  by_cases fl:floorBound (49/400)
  · exact Or.inr ⟨b,h,s,D,late,D.index_budget fl,fun t r F O=>oddPart197 fl D F O⟩
  left
  have rev:reversedRow:=by
    by_contra h
    exact extra (five_iff_no_reversed_edge.mpr (fun n i e=>h (integer_row_adjacent.mpr ⟨n,i,e⟩)))
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (c:=49/400) (by norm_num) (fun all_=>False.elim (fl all_)) hf rev
  have hq:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨p,q,outside_checked_denominators hf cop win (hq.trans large) (by linarith only [hit]),cop,win,by linarith only [hit]⟩

#print axioms endpoint_displacement_exact
#print axioms endpoint_modulus
#print axioms calibrated_return
#print axioms HistoryPacket.index_budget
#print axioms primitive_phase_budget
#print axioms growing_period_limits_depth
#print axioms oddPart197
#print axioms rational_or_period_budget
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

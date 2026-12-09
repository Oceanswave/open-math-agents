import OddPartHundredThousand
import PeriodicPrimitivePhases
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem rational_or_periodic_phase {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    (∃p q:ℕ,2^11432737<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃b h:ℕ,∃s:Bool,HistoryPacket b h s ∧
      ∀ t r:ℕ,qden b h=2^t*r → Odd r → 100000<r:=by
  have rev:reversedRow:=by
    by_contra none
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>none (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
  by_cases fl:floorBound (49/400)
  · exact Or.inr (first_reversal_odd_100000 fl rev)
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

#print axioms rational_or_periodic_phase
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

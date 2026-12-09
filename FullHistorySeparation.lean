import FullFirstReversalData
import Hist63x512
import FareyFrontier20000000Audit
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem no_reversal_of_history_floor (all_:floorBound historyFloor):¬reversedRow:=by
  intro rev
  obtain ⟨θ,z,M,t,tp,data,past⟩:=full_trace_data all_ rev (by norm_num [historyFloor])
  have pos:0 < (historyFloor:ℝ):=by norm_num [historyFloor]
  have h:=first_age_bound pos data
  norm_num [historyFloor] at h
  have lt:t<9:=by exact_mod_cast (show (t:ℝ)<9 by linarith only [h])
  obtain ⟨p,s,rows⟩:=table_realizable pos.le data
  let k:Fin 8:=⟨t-1,by omega⟩
  have eq:k.val+1=t:=by dsimp[k];omega
  have check:=history_checked k p s
  rw [eq] at check
  apply full_intervals_sound (pos.le.trans data.center) data.mass_pos.le _ rows _ 0 1 (by norm_num)
    (by exact_mod_cast data.theta_pos.le) (by exact_mod_cast data.theta_lt.le) (by norm_num) check
  simpa [SymbolicAncestor.eval,sub_eq_add_neg] using past

theorem history_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃p q:ℕ,2^11432737<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      512*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<63:=by
  have rev:reversedRow:=by
    by_contra h
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>h (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (by norm_num [historyFloor]) no_reversal_of_history_floor hf rev
  refine ⟨p,q,?_,cop,win,?_⟩
  · have huge:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
    have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
    by_contra! bounded
    have base:=Jump.global11432737 hf pp pq cop (huge.trans large) bounded
    have h:=(div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos qp))).mp base
    linarith only [hit,h,show (historyFloor:ℝ)≤1/2 by norm_num [historyFloor]]
  · norm_num [historyFloor] at hit;linarith only [hit]

#print axioms no_reversal_of_history_floor
#print axioms history_witness
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

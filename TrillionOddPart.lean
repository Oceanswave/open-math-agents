import ConfinedLatticeScale
import RationalOrPeriodicPhase
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem trillion_odd_part {b h t r:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (factor:qden b h=2^t*r) (odd:Odd r):9689446214675 ≤ r:=by
  obtain ⟨k,e,S⟩:=primitive_scale D.packet factor odd
  have first:=confined_lattice_scale fl D S
  by_contra! cap
  have code:=confined_residual fl D S
  have Z:=Int.modEq_iff_dvd.mp code
  obtain ⟨j,H⟩:=Z
  let m:ℤ:=69273666*r-2147483647*j
  have eq:2147483647*(e:ℤ)+69273665*r=147573952589676412928*m:=by
    dsimp only [m];linear_combination -2147483647*H
  have low:=S.ratio_lo
  have hi:=S.ratio_hi
  have E:m=19:=by omega
  rw [E] at eq
  have I:r%2147483647=2147483058:=by omega
  omega

theorem rational_or_trillion {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    (∃p q:ℕ,2^11432737<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃b h:ℕ,∃s:Bool,HistoryPacket b h s ∧ (locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ) ∧
      signedAnchor h s ≡ 4760450081321191489 [ZMOD 147573952589676412928] ∧
      ∀ t r:ℕ,qden b h=2^t*r → Odd r → 9689446214675 ≤ r:=by
  by_cases fl:floorBound (49/400)
  · have rev:reversedRow:=by
      by_contra none
      exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>none (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
    obtain ⟨b,h,s,D⟩:=history_packet_at_first_reversal fl rev
    obtain ⟨L,U⟩:=confined_history_angle fl D
    exact Or.inr ⟨b,h,s,D,L,U,confined_anchor fl D,fun _ _ F O=>trillion_odd_part fl D F O⟩
  left
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (c:=49/400) (by norm_num) (fun all_=>False.elim (fl all_)) hf (by
    by_contra none
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>none (integer_row_adjacent.mpr ⟨n,i,edge⟩))))
  refine ⟨p,q,?_,cop,win,by linarith only [hit]⟩
  have huge:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
  by_contra! bounded
  have base:=Jump.global11432737 hf pp pq cop (huge.trans large) bounded
  have g:=(div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos qp))).mp base
  linarith only [hit,g]

#print axioms trillion_odd_part
#print axioms rational_or_trillion
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

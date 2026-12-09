import FareyFrontier32000000Audit
import ConfinedFanFloor
import TrappedFirstReversalOrbit
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem outside_checked_denominators {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (cop:p.Coprime q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)) (large:19<q)
    (gap:(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<1/2):2^18293230<q:=by
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have pp:0<p:=by exact_mod_cast (div_pos_iff_of_pos_right qp).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p<q:=by exact_mod_cast (div_lt_one qp).mp (win.2.trans (by norm_num))
  by_contra! bounded
  have base:=Jump.global18293230 hf pp pq cop large bounded
  have h:=(div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos qp))).mp base
  linarith only [gap,h]

theorem confined_frontier_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃p q:ℕ,2^18293230<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      1967*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<242:=by
  have rev:reversedRow:=by
    by_contra no
    exact extra (five_iff_no_reversed_edge.mpr fun n i e=>no (integer_row_adjacent.mpr ⟨n,i,e⟩))
  obtain ⟨p,q,large,cop,win,hit⟩:=local_floor_witness (c:=confinedFloor) (by norm_num [confinedFloor])
    confined_floor_excludes_reversal hf rev
  have huge:19<2^6859316:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  change _<(confinedFloor:ℝ) at hit
  norm_num [confinedFloor] at hit
  exact ⟨p,q,outside_checked_denominators hf cop win (huge.trans large) (by linarith only [hit]),cop,win,by linarith only [hit]⟩

theorem sharp_frontier_alternative {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    (∃p q:ℕ,2^18293230<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃b h:ℕ,∃s:Bool,HistoryPacket b h s ∧ 36586453<level b ∧
      (locusLower:ℝ) ≤ θ b h s ∧ θ b h s ≤ (locusUpper:ℝ) ∧
      signedAnchor h s ≡ 4760450081321191489 [ZMOD 147573952589676412928] ∧
      (∀ t r:ℕ,qden b h=2^t*r → Odd r → 9689446214675 ≤ r) ∧
      ∀k:ℕ,0≤orient s*((2:ℝ)^level b*(f^[k]) (ordinate b h)-anchor h) ∧
         orient s*((2:ℝ)^level b*(f^[k]) (ordinate b h)-anchor h)≤1/64:=by
  rcases rational_or_trillion hf extra with ⟨p,q,large,cop,win,hit⟩|⟨b,h,s,D,L,U,index,part⟩
  · have huge:19<2^11432737:=(show 19<2^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    exact Or.inl ⟨p,q,outside_checked_denominators hf cop win (huge.trans large) (by linarith only [hit]),cop,win,hit⟩
  · have late:=reversal_frontier_32000000 D.packet.edge
    exact Or.inr ⟨b,h,s,D,by omega,L,U,index,part,dyadic_orbit_trapped hf s (window_at_six D.packet.window s D.packet.box)⟩

#print axioms MinkowskiSeparation.Bisection.lower_forced_digits_32000000
#print axioms MinkowskiSeparation.Jump.global18293230
#print axioms reversal_frontier_32000000
#print axioms confined_floor_excludes_reversal
#print axioms confined_frontier_witness
#print axioms sharp_frontier_alternative
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

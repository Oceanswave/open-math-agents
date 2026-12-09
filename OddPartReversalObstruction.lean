import PrimitiveDyadicScale
import PrimitiveResidualSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem large_odd_part {b h t r:ℕ} {s:Bool} (D:ReversalPacket b h s)
    (factor:qden b h=2^t*r) (odd:Odd r):36133 ≤ r:=by
  by_contra! cap
  obtain ⟨k,e,S⟩:=primitive_scale D factor odd
  have branch:∃w:Bool,signedAnchor h s ≡ (indexCode w:ℤ) [ZMOD (indexMod w:ℤ)] ∧
      admissibleRows (lowerBand w) (upperBand w) (z b h s) (mass b h):=by
    rcases D.branch with ⟨c,a⟩|⟨c,a⟩
    · exact ⟨false,c,a⟩
    · exact ⟨true,c,a⟩
  obtain ⟨w,A,B⟩:=branch
  have bits:=S.bits
  have dvd:(indexMod w:ℤ)∣(2:ℤ)^(t+k):=by
    cases w
    · exact pow_dvd_pow 2 bits
    · exact pow_dvd_pow 2 (show 12≤t+k by omega)
  have code: (e:ℤ)≡(indexCode w:ℤ)*r [ZMOD (indexMod w:ℤ)]:=(S.code.of_dvd dvd).trans (A.mul_right _)
  have enc:e ≡ indexCode w*r [MOD indexMod w]:=Int.natCast_modEq_iff.mp (by push_cast;exact code)
  have ratioL:=S.ratio_lo
  have ratioH:=S.ratio_hi
  have size:e < indexMod w:=by cases w <;> change e<_ <;> norm_num [indexMod] <;> omega
  have ec:e=indexCode w*r%indexMod w:=by
    change e%indexMod w=_ at enc
    rwa [Nat.mod_eq_of_lt size] at enc
  have low:=D.box.massLow
  have high:=D.box.massHigh
  rw [S.mass_eq] at low high
  have P:0<(2:ℝ)^k:=by positivity
  have L:121*2^k<100*r*r:=by
    have X:=(lt_div_iff₀ P).mp low
    exact_mod_cast (show (121:ℝ)*2^k<100*r*r by nlinarith only [X])
  have H:50*r*r<63*2^k:=by
    have X:=(div_lt_iff₀ P).mp high
    exact_mod_cast (show (50:ℝ)*r*r<63*2^k by nlinarith only [X])
  have log:(r*r).log2=k:=by
    rw [Nat.log2_eq_log_two]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [Nat.mul_assoc] at L;omega
    · rw [Nat.mul_assoc] at H;rw [pow_succ];omega
  rw [S.mass_eq,S.disp_eq] at B
  have yes:=primitiveRows_sound B
  have cc:=S.coprime.gcd_eq_one
  have ok:primitiveCandidate w r=true:=by
    simp [primitiveCandidate,←ec,ratioL,ratioH,log,L,H,cc,yes]
  rw [no_primitive_candidate cap odd w] at ok
  contradiction

theorem odd_part_or_rational {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):
    (∃p q:ℕ,2^11432737<q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      400*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<49) ∨
    ∃b h:ℕ,∃s:Bool,ReversalPacket b h s ∧
      ∀ t r:ℕ,qden b h=2^t*r → Odd r → 36133≤r:=by
  have rev:reversedRow:=by
    by_contra none
    exact extra (five_iff_no_reversed_edge.mpr (fun n i edge=>none (integer_row_adjacent.mpr ⟨n,i,edge⟩)))
  by_cases fl:floorBound (49/400)
  · obtain ⟨b,h,s,D⟩:=packet_at_first_reversal fl rev
    exact Or.inr ⟨b,h,s,D,fun _ _=>large_odd_part D⟩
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

#print axioms large_odd_part
#print axioms odd_part_or_rational
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

import PrimitivePhaseLock
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def phaseEligible (w:Bool) (r e:ℕ):Bool:=
  (39*r<400*e && 400*e<41*r) &&
    (let N:=2^(r*r).log2
     (121*N<100*r*r && 50*r*r<63*N) && (e.gcd r==1 && primitiveRows w r e N))

theorem phase_eligible {b h t r k e:ℕ} {s:Bool} (D:ReversalPacket b h s) (S:PrimitiveScale b h s t r k e):
    (r*r).log2=k ∧ ∃w:Bool, e%indexMod w=indexCode w*r%indexMod w ∧ phaseEligible w r e=true:=by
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
  exact ⟨log,w,enc,by simp [phaseEligible,log,S.ratio_lo,S.ratio_hi,L,H,S.coprime.gcd_eq_one,yes]⟩

def testLifts (cases:List (ℕ×ℕ×ℕ)) (limit r:ℕ) (w:Bool):Bool:=
  (List.range limit).all fun i=>
    let e:=indexCode w*r%indexMod w+indexMod w*i
    !phaseEligible w r e || (r,e,(r*r).log2)∈cases

def testParts (cases:List (ℕ×ℕ×ℕ)) (cap limit r:ℕ):Bool:=
  (cap<r || r%2==0) || (testLifts cases limit r false && testLifts cases limit r true)

theorem sieve_inclusion {b h t r k e cap limit:ℕ} {s:Bool} {cases:List (ℕ×ℕ×ℕ)}
    (D:ReversalPacket b h s) (S:PrimitiveScale b h s t r k e) (odd:Odd r)
    (le:r≤cap) (lifts:∀w,e/indexMod w < limit) (ok:testParts cases cap limit r=true):
    (r,e,k)∈cases:=by
  obtain ⟨log,w,eq,fit⟩:=phase_eligible D S
  obtain ⟨j,J⟩:=odd
  have mod_:r%2=1:=by omega
  simp only [testParts,decide_eq_false le.not_gt,mod_,Nat.reduceBEq,Bool.false_or,Bool.and_eq_true] at ok
  have good:testLifts cases limit r w=true:=by cases w <;> first | exact ok.1 | exact ok.2
  have test:=List.all_eq_true.mp good _ (List.mem_range.mpr (lifts w))
  have E:indexCode w*r%indexMod w+indexMod w*(e/indexMod w)=e:=by rw [←eq];exact Nat.mod_add_div e (indexMod w)
  simpa [E,fit,log] using test

#print axioms phase_eligible
#print axioms sieve_inclusion
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

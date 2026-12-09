import OrientedSuffixCylinders
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold

def nextPhase (r c:ℕ):ℕ:=(c+c%2*r)/2
def rationalBand:ℕ→ℕ→ℕ→ℚ×ℚ
  | 0,_,_=>(0,1)
  | l+1,r,c=>
    let B:=rationalBand l r (nextPhase r c)
    (suffixMap (c%2==1) B.1,suffixMap (c%2==1) B.2)

theorem phase_from_congruence {r:ℕ} (odd:Odd r) (l:ℕ) (i:ℤ) (c:ℕ)
    (modulus:(2:ℤ)^l ∣ i*r+c):phaseBand l i=rationalBand l r c:=by
  induction l generalizing i c with
  | zero=>rfl
  | succ l ih=>
    obtain ⟨w,H⟩:=modulus
    rw [pow_succ'] at H
    have parity:r%2=1:=by obtain ⟨j,J⟩:=odd;omega
    have p:(r:ℤ)%2=1:=by omega
    have two:(i*(r:ℤ)+(c:ℤ))%2=0:=by rw [H];ring_nf;omega
    rw [Int.add_emod,Int.mul_emod,p,mul_one] at two
    have eq:i%2=(c%2:ℕ):=by omega
    have E:2*nextPhase r c=c+c%2*r:=by
      unfold nextPhase
      have evenNat:(c+c%2*r)%2=0:=by rw [Nat.add_mod,Nat.mul_mod,parity];omega
      omega
    have E':2*(nextPhase r c:ℤ)=(c:ℤ)+(c%2:ℕ)*r:=by exact_mod_cast E
    have I:i=2*(i/2)+(c%2:ℕ):=by omega
    have h: (2:ℤ)^l ∣ i/2*r+nextPhase r c:=by
      refine ⟨w,?_⟩
      apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
      linear_combination H+(r:ℤ)*(-I)+E'
    have bit:(i%2==1)=(c%2==1):=by rw [eq];simp;omega
    rw [phaseBand,rationalBand,bit,ih _ _ h]

theorem angle_eq_rowAngle (b h:ℕ) (s:Bool):θ b h s=rowAngle (5+b) h s:=by
  have l:den (level b) (2*h)=den (5+b) h:=den_even ..
  have u:den (level b) (2*h+2)=den (5+b) (h+1):=by
    rw [show 2*h+2=2*(h+1) by omega];exact den_even ..
  have mid:qden b h=den (5+b) h+den (5+b) (h+1):=den_mid ..
  cases s <;> simp only [θ,rowAngle,dden,neighbor,anchor,Bool.false_eq_true,if_false,if_true,l,u,mid,Nat.cast_add]

theorem phase_locked {b h t r k e:ℕ} {s:Bool} (S:PrimitiveScale b h s t r k e) (odd:Odd r)
    (l:ℕ) (room:l+1≤t+k):
    let B:=rationalBand l r ((r-e)/2)
    (B.1:ℝ)≤θ b h s ∧ θ b h s≤(B.2:ℝ):=by
  have dep:=S.depth
  have depth:l≤5+b:=by unfold level at dep;omega
  let i:=rowCode h s
  have J:signedAnchor h s=2*i+1:=by cases s <;> simp [i,rowCode,signedAnchor,anchor] <;> omega
  have P: (2:ℤ)^(l+1) ∣ (2:ℤ)^(t+k):=pow_dvd_pow 2 room
  obtain ⟨w,W⟩:=(S.code.of_dvd P).dvd
  rw [J,pow_succ'] at W
  have eu:(e:ℤ)≤r:=by have:=S.ratio_hi;omega
  have two:2∣(r:ℤ)-e:=⟨2^l*w-i*r,by linear_combination W⟩
  let c:=(r-e)/2
  have C:(r:ℤ)-e=2*(c:ℤ):=by dsimp [c];omega
  have H:(2:ℤ)^l∣i*r+(c:ℤ):=by
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination W-C
  have lock:=phase_from_congruence odd l i c H
  have band:=row_phase_band depth h s
  change phaseBand l (rowCode h s)=rationalBand l r c at lock
  dsimp only at band
  rw [lock,←angle_eq_rowAngle] at band
  exact ⟨band.2.1,band.2.2.1⟩

#print axioms phase_from_congruence
#print axioms phase_locked
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

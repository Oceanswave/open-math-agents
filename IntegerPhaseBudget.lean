import IndexContinuantBudget
import PeriodicPrimitivePhases
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def phaseWeights (r:ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ×ℕ
  | 0,_,A,B => (A,B)
  | n+1,c,A,B => if c%2=1 then phaseWeights r n (nextPhase r c) A (A+B)
                  else phaseWeights r n (nextPhase r c) (A+B) B

theorem phaseWeights_of_congruence {r:ℕ} (odd:Odd r) (n:ℕ) (i:ℤ) (c A B:ℕ)
    (modulus:(2:ℤ)^n ∣ i*r+c) :
    phaseWeights r n c A B=backWeights (recentBits n i) A B := by
  induction n generalizing i c A B with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨w,W⟩:=modulus
    rw [pow_succ'] at W
    have par:(r:ℤ)%2=1:=by obtain ⟨j,J⟩:=odd;omega
    have two:(i*(r:ℤ)+(c:ℤ))%2=0:=by rw [W];ring_nf;omega
    rw [Int.add_emod,Int.mul_emod,par,mul_one] at two
    have eq:i%2=(c%2:ℕ):=by omega
    have E:2*(nextPhase r c:ℤ)=(c:ℤ)+(c%2:ℕ)*r:=by exact_mod_cast phase_double odd c
    have I:i=2*(i/2)+(c%2:ℕ):=by omega
    have h:(2:ℤ)^n ∣ i/2*r+nextPhase r c:=by
      refine ⟨w,?_⟩
      apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
      linear_combination W+(r:ℤ)*(-I)+E
    rcases Nat.mod_two_eq_zero_or_one c with p|p <;>
      simp only [recentBits,eq,p,Nat.cast_zero, Nat.cast_one,
        beq_self_eq_true, phaseWeights,zero_ne_one,ite_false,ite_true,backWeights,
        show ((0:ℤ)==1)=false by decide] <;> exact ih _ _ _ _ h

theorem primitive_phase_budget {b h t r k e:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (odd:Odd r) (S:PrimitiveScale b h s t r k e) (n:ℕ) (room:n≤b) (size:n+1≤t+k) :
    let p:=phaseWeights r n ((r-e)/2) 1 1
    49*p.2^2+400*p.1*p.2 < 50+504*2^(n+1) := by
  let i:=rowCode h s
  have J:signedAnchor h s=2*i+1:=by cases s <;> simp [i,rowCode,signedAnchor,anchor] <;> omega
  have P:(2:ℤ)^(n+1) ∣ (2:ℤ)^(t+k):=pow_dvd_pow 2 size
  obtain ⟨w,W⟩:=(S.code.of_dvd P).dvd
  rw [J,pow_succ'] at W
  have eu:(e:ℤ)≤r:=by have:=S.ratio_hi;omega
  have two:2∣(r:ℤ)-e:=⟨2^n*w-i*r,by linear_combination W⟩
  let c:=(r-e)/2
  have C:(r:ℤ)-e=2*(c:ℤ):=by dsimp [c];omega
  have H:(2:ℤ)^n∣i*r+(c:ℤ):=by
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination W-C
  change let p:=phaseWeights r n c 1 1; _ < _
  dsimp only
  rw [phaseWeights_of_congruence odd n i c 1 1 H]
  exact D.index_budget fl n room

#print axioms phaseWeights_of_congruence
#print axioms primitive_phase_budget
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

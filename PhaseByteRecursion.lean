import PrunedPhaseBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def binaryColumns : ℕ → ℕ → ℕ → ℕ → ℕ×ℕ
  | 0,_,a,b => (a,b)
  | k+1,i,a,b => if i%2=1 then binaryColumns k (i/2) a (a+b)
                   else binaryColumns k (i/2) (a+b) b

theorem phase_prefix {r:ℕ} (odd:Odd r) (n k u c A B:ℕ) (small:u<2^k) (H:2^k ∣ c+u*r) :
    phaseWeights r (n+k) c A B =
    let v:=binaryColumns k u A B
    phaseWeights r n ((c+u*r)/2^k) v.1 v.2 := by
  induction k generalizing u c A B with
  | zero=>have z:u=0:=by simpa using small
          simp [binaryColumns,z]
  | succ k ih=>
    have double:=phase_double odd c
    have div2:2 ∣ c+u*r:=dvd_trans (by rw [pow_succ'];exact dvd_mul_right ..) H
    have even:(c+u*r)%2=0:=Nat.mod_eq_zero_of_dvd div2
    have par:r%2=1:=by obtain ⟨j,J⟩:=odd;omega
    rw [Nat.add_mod,Nat.mul_mod,par,mul_one] at even
    have bit:u%2=c%2:=by omega
    have val:u=2*(u/2)+u%2:=by omega
    have e:2*(nextPhase r c+(u/2)*r)=c+u*r:=by
      have U:=congrArg (·*r) val
      rw [bit] at U
      nlinarith only [double,U]
    have rem:2^k ∣ nextPhase r c+(u/2)*r:=by
      obtain ⟨w,W⟩:=H
      refine ⟨w,?_⟩
      rw [pow_succ'] at W
      nlinarith only [W,e]
    have step:(c+u*r)/2=nextPhase r c+(u/2)*r:=by omega
    have eq:(c+u*r)/2^(k+1)=(nextPhase r c+(u/2)*r)/2^k:=by
      rw [pow_succ',←Nat.div_div_eq_div_mul,step]
    rw [Nat.add_succ,phaseWeights,binaryColumns,bit,eq]
    have short:u/2<2^k:=by rw [pow_succ] at small;omega
    split <;> apply ih _ _ _ _ short rem

theorem binary_linear (k i A B:ℕ) :
    let x:=binaryColumns k i 1 0
    let y:=binaryColumns k i 0 1
    binaryColumns k i A B=(x.1*A+y.1*B,x.2*A+y.2*B) := by
  induction k generalizing i A B with
  | zero=>simp [binaryColumns]
  | succ k ih=>
    simp only [binaryColumns]
    split
    · rw [ih (i/2) A (A+B),ih (i/2) 1 (1+0),ih (i/2) 0 (0+1)]
      simp;constructor <;> ring
    · rw [ih (i/2) (A+B) B,ih (i/2) (1+0) 0,ih (i/2) (0+1) 1]
      simp;constructor <;> ring
#print axioms phase_prefix
#print axioms binary_linear
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

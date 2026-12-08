import ShortMomentMask
namespace FourthKernel.Moments
open PrimeFourthWide FourthBroadStrict

def strictStages : ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,_,x=>x
  | d+1,w,n,x=>forceNat (broad w ((n+1)/2) x) (strictStages d (2*w) ((n+1)/2))

theorem strict_stages_eq (d w n x:ℕ):strictStages d w n x=stages d w n x:=by
  induction d generalizing w n x with
  | zero=>rfl
  | succ d ih=>simp only [strictStages,force_eq,ih,stages]

def tightHigh (n x:ℕ):ℕ:=forceNat x fun t=>strictStages 6 1 n t%18446744073709551615^2/18446744073709551615
theorem tight_high_eq (n x:ℕ):tightHigh n x=packedHigh n x:=by simp only [tightHigh,packedHigh,force_eq,strict_stages_eq]

def tightStripe (n x j:ℕ):ℕ:=forceNat x fun t=>smallStripe n t j
theorem tight_stripe_eq (n x j:ℕ):tightStripe n x j=smallStripe n x j:=by simp [tightStripe]
#print axioms tight_high_eq
#print axioms tight_stripe_eq
end FourthKernel.Moments


import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1
import Mathlib
namespace PowerfulEuclid.LinkedTwistWalk
private def weight:ℕ→ℕ→ℤ:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4)
private def wt (b a l m:ℕ) (s:Bool):ℤ:=
  if a=0 then 0 else
    let t:=(b/a*m+l)%64
    weight (if s then 64-m else m) t+wt a (b%a) m t (!s)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

end PowerfulEuclid.LinkedTwistWalk
open PowerfulEuclid.LinkedTwistWalk
theorem PowerfulEuclid.VerifiedTwists.Walk : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1.H1:=by
  refine ⟨wt,?_,?_⟩
  · intro b a l m s
    rw [wt]
    rfl
  · intro u h
    funext b a l m s
    induction a using Nat.strong_induction_on generalizing b l m s with
    | h a ih=>
      rw [h b a l m s,wt]
      by_cases az:a=0
      · simp [az]
      · simp only [if_neg az,weight]
        rw [ih (b%a) (Nat.mod_lt _ (by omega))]


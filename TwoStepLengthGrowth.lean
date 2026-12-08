import NonlastTraceStep
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

def lengthBudget (i:ℕ):ℕ:=(stage i).length+(stage (i+1)).length
def ordinaryStep (i:ℕ):Prop:=(stage (i+1)).contracting=(stage i).contracting ∧
    9*retainedLength (stage i) ≤ updatedLength (stage i)

theorem next_retained_sum (v:TraceBracket):v.next.length=v.length+retainedLength v ∧
    v.length=updatedLength v+retainedLength v:=by
  by_cases h:v.contracting=true <;> simp [next,h,TraceBracket.length,updatedLength,retainedLength] <;> omega

theorem retained_at_switch {v:TraceBracket} (sw:v.next.contracting≠v.contracting):
    retainedLength v.next=v.length:=by
  cases a:v.contracting <;> cases b:v.next.contracting <;> simp_all [retainedLength,next]

theorem budget_increase (i:ℕ):lengthBudget i+retainedLength (stage i) ≤ lengthBudget (i+1):=by
  have h:=(next_retained_sum (stage i)).1
  have k:=(next_retained_sum (stage (i+1))).1
  change (stage (i+1)).length=_ at h
  change (stage (i+2)).length=_ at k
  change (stage i).length+(stage (i+1)).length+retainedLength (stage i) ≤ (stage (i+1)).length+(stage (i+2)).length
  omega

theorem budget_growth_at_slow_step (i:ℕ) (bad:¬ordinaryStep i):31*lengthBudget i ≤ 30*lengthBudget (i+1):=by
  let v:=stage i
  let a:=updatedLength v
  let b:=retainedLength v
  let c:=retainedLength v.next
  have ⟨h,l⟩:=next_retained_sum v
  have k:=(next_retained_sum v.next).1
  change v.next.length=v.length+b at h
  change v.length=a+b at l
  change v.next.next.length=v.next.length+c at k
  change 31*(v.length+v.next.length) ≤ 30*(v.next.length+v.next.next.length)
  by_cases sw:v.next.contracting=v.contracting
  · have small:¬9*b ≤ a:=fun e=>bad ⟨sw,e⟩
    omega
  · have big:c=v.length:=retained_at_switch sw
    omega

theorem power_budget_slow {X Y:ℕ} (grow:31*X ≤ 30*Y):3*X^64 ≤ Y^64:=by
  have bound:=Nat.pow_le_pow_left grow 64
  rw [mul_pow,mul_pow] at bound
  have exact_:3*30^64 ≤ 31^64:=(by decide)
  have low:=Nat.mul_le_mul_right (X^64) exact_
  have all_:30^64*(3*X^64) ≤ 30^64*Y^64:=by
    calc 30^64*(3*X^64)=(3*30^64)*X^64:=by ring
         _ ≤ 31^64*X^64:=low
         _ ≤ 30^64*Y^64:=bound
  exact Nat.le_of_mul_le_mul_left all_ (by positivity)

theorem power_budget_fast {X Y b:ℕ} (big:11 ≤ X) (grow:X+b ≤ Y):
    X^64+9*b ≤ Y^64:=by
  have xy:X ≤ Y:=by omega
  have pow_:X^63 ≤ Y^63:=Nat.pow_le_pow_left xy _
  have nine:9 ≤ X^63:=(by decide : 9 ≤ 11^63).trans (Nat.pow_le_pow_left big _)
  calc
    X^64+9*b ≤ X^63*X+X^63*b:=by rw [pow_succ];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ nine) _
    _ = X^63*(X+b):=by ring
    _ ≤ Y^63*Y:=Nat.mul_le_mul pow_ grow
    _ = Y^64:=(pow_succ Y 63).symm

#print axioms budget_growth_at_slow_step
#print axioms power_budget_slow
#print axioms power_budget_fast
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


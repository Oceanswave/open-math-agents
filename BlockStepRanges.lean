import BlockFareyJumps
import DyadicStepTo398
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
theorem generated_step_chain (hs:List ℕ) {s t:Box} {a:ℕ} (ls:Locked s) (rs:Reach s)
    (hm:s.m=2^a) (deep:16≤a) (prior:stepsFrom 18 a) (ok:blockJumps hs s=some t):
    ∃b:ℕ,t.m=2^b ∧ 16≤b ∧ Locked t ∧ stepsFrom 18 b:=by
  induction hs generalizing s a with
  | nil=>
    cases ok
    exact ⟨a,hm,deep,ls,prior⟩
  | cons h tail ih=>
    simp only [blockJumps] at ok
    split at ok
    · rename_i nested
      have rt:Reach (blockJump s h):=block_valid _ _ _ s rs
      obtain ⟨b,i,hi,eq⟩:=rt
      have target:(blockJump s h).m=2^b:=by rw [eq];rfl
      have le:a≤b:=by
        by_contra! lt
        have bad:(2:ℕ)^b<2^a:=Nat.pow_lt_pow_right (by decide) lt
        rw [←hm,←target] at bad
        exact bad.not_ge nested.1
      have step:=steps_of_nesting deep ls hm target nested
      exact ih (lock ls ⟨b,i,hi,eq⟩ nested) ⟨b,i,hi,eq⟩ target (deep.trans le) (steps_join prior step) ok
    · contradiction

theorem generated_step_range {ds:List ℕ} {n:ℕ} (ok:blockPrefix ds n=true):stepsFrom 18 n:=by
  unfold blockPrefix at ok
  split at ok
  · rename_i s eq
    have m:initialCell174.m=2^174:=by decide +kernel
    have rs:Reach initialCell174:=⟨174,initialCell174.j,by decide +kernel,(locked_depth locked174 m).1⟩
    obtain ⟨b,scale,deep,ls,ss⟩:=generated_step_chain ds locked174 rs m (by decide) certifiedSteps174 eq
    obtain ⟨_,_,l,r⟩:=of_decide_eq_true ok
    exact steps_join ss (steps_in_gap deep ls scale l r)
  · contradiction
#print axioms generated_step_range
end MinkowskiSeparation.CenterGrowth

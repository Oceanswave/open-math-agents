import FixedAndRational12000000
import ForcedFareyPrefix
import LowerFixedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump OMA.S_oeis_a048820
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The common prefix inferred directly from the two Farey endpoints at depth 12,000,000. -/
def forcedIndex12000000:ℕ:=2^13718631*cell12000000.a/cell12000000.b

private theorem lock_index_12000000 {s:Box} {n j:ℕ} (prior:Locked s) (jb:j < 2^n)
    (h:s.m ≤ 2^n ∧ j*s.b < 2^n*s.a ∧ 2^n*s.c < (j+1)*s.d):Locked (mesh n j):=
  lock prior ⟨n,j,jb,rfl⟩ h

private theorem locked_forced_12000000:Locked (mesh 13718631 forcedIndex12000000):=
  lock_index_12000000 (s:=cell12000000) (n:=13718631) (j:=forcedIndex12000000) locked12000000
    (by decide +kernel) (by decide +kernel)

theorem lower_forced_digits_12000000 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Set.Ioo (0:ℝ) (1/2)) (fx:f x=x):
    ⌊(2:ℝ)^13718631*x⌋₊=forcedIndex12000000:=by
  have seed_:=lower_seed hf half fx
  obtain ⟨i,hi,loc,active⟩:=fixed_live hf seed_ fx 13718631
  have eq:i=forcedIndex12000000:=(locked_depth locked_forced_12000000 (n:=13718631) rfl).2 i hi active
  obtain ⟨l,r⟩:=mem_cell.mp loc
  rw [←eq]
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) half.1.le)).mpr
  refine ⟨l,lt_of_le_of_ne r ?_⟩
  intro same
  apply Orbit.no_left_dyadic hf half fx 13718631 (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^13718631≠0)).mpr
  rw [mul_comm,Nat.cast_add,Nat.cast_one];exact same

theorem endpoints_split_next_12000000:
    2^13718632*cell12000000.a/cell12000000.b+1=2^13718632*cell12000000.c/cell12000000.d:=by decide +kernel

#print axioms lower_forced_digits_12000000
#print axioms endpoints_split_next_12000000
end MinkowskiSeparation.Bisection


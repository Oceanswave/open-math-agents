import FixedAndRational10000000
import ForcedFareyPrefix
import LowerFixedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump OMA.S_oeis_a048820
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The common prefix inferred directly from the two Farey endpoints at depth ten million. -/
def forcedIndexTenMillion:ℕ:=2^11432464*cell10000000.a/cell10000000.b

private theorem lock_index_ten {s:Box} {n j:ℕ} (prior:Locked s) (jb:j < 2^n)
    (h:s.m ≤ 2^n ∧ j*s.b < 2^n*s.a ∧ 2^n*s.c < (j+1)*s.d):Locked (mesh n j):=
  lock prior ⟨n,j,jb,rfl⟩ h

private theorem locked_forced_ten:Locked (mesh 11432464 forcedIndexTenMillion):=
  lock_index_ten (s:=cell10000000) (n:=11432464) (j:=forcedIndexTenMillion) locked10000000
    (by decide +kernel) (by decide +kernel)

theorem lower_forced_digits_ten {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Set.Ioo (0:ℝ) (1/2)) (fx:f x=x):
    ⌊(2:ℝ)^11432464*x⌋₊=forcedIndexTenMillion:=by
  have seed_:=lower_seed hf half fx
  obtain ⟨i,hi,loc,active⟩:=fixed_live hf seed_ fx 11432464
  have eq:i=forcedIndexTenMillion:=(locked_depth locked_forced_ten (n:=11432464) rfl).2 i hi active
  obtain ⟨l,r⟩:=mem_cell.mp loc
  rw [←eq]
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) half.1.le)).mpr
  refine ⟨l,lt_of_le_of_ne r ?_⟩
  intro same
  apply Orbit.no_left_dyadic hf half fx 11432464 (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^11432464≠0)).mpr
  rw [mul_comm,Nat.cast_add,Nat.cast_one];exact same

theorem endpoints_split_next_ten:
    2^11432465*cell10000000.a/cell10000000.b+1=2^11432465*cell10000000.c/cell10000000.d:=by decide +kernel

#print axioms lower_forced_digits_ten
#print axioms endpoints_split_next_ten
end MinkowskiSeparation.Bisection


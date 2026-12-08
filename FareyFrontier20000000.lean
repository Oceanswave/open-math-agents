import FixedAndRational20000000
import ForcedFareyPrefix
import LowerFixedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump OMA.S_oeis_a048820
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The common prefix inferred directly from the two Farey endpoints at depth 20,000,000. -/
def forcedIndex20000000:ℕ:=2^22865466*cell20000000.a/cell20000000.b

private theorem lock_index_20000000 {s:Box} {n j:ℕ} (prior:Locked s) (jb:j < 2^n)
    (h:s.m ≤ 2^n ∧ j*s.b < 2^n*s.a ∧ 2^n*s.c < (j+1)*s.d):Locked (mesh n j):=
  lock prior ⟨n,j,jb,rfl⟩ h

private theorem locked_forced_20000000:Locked (mesh 22865466 forcedIndex20000000):=
  lock_index_20000000 (s:=cell20000000) (n:=22865466) (j:=forcedIndex20000000) locked20000000
    (by decide +kernel) (by decide +kernel)

theorem lower_forced_digits_20000000 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Set.Ioo (0:ℝ) (1/2)) (fx:f x=x):
    ⌊(2:ℝ)^22865466*x⌋₊=forcedIndex20000000:=by
  have seed_:=lower_seed hf half fx
  obtain ⟨i,hi,loc,active⟩:=fixed_live hf seed_ fx 22865466
  have eq:i=forcedIndex20000000:=(locked_depth locked_forced_20000000 (n:=22865466) rfl).2 i hi active
  obtain ⟨l,r⟩:=mem_cell.mp loc
  rw [←eq]
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) half.1.le)).mpr
  refine ⟨l,lt_of_le_of_ne r ?_⟩
  intro same
  apply Orbit.no_left_dyadic hf half fx 22865466 (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^22865466≠0)).mpr
  rw [mul_comm,Nat.cast_add,Nat.cast_one];exact same

theorem endpoints_split_next_20000000:
    2^22865467*cell20000000.a/cell20000000.b+1=2^22865467*cell20000000.c/cell20000000.d:=by decide +kernel

#print axioms lower_forced_digits_20000000
#print axioms endpoints_split_next_20000000
end MinkowskiSeparation.Bisection


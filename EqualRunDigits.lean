import EqualRunGrowth
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open SlidingFour Finset

def equalSuffix (bits word:ℕ):ℕ:=if word%2^bits=0 ∨ word%2^bits=2^bits-1 then 1 else 0
noncomputable def equalAt (x:ℝ) (n width:ℕ):ℕ:=equalSuffix width (indexAt x (n+width))

private theorem four_table:∀ j:Fin 16,equalSuffix 3 (j.val/2)+equalSuffix 4 j.val=
    2*(if pairClass j.val=0 then 1 else 0)+(if pairClass j.val=1 then 1 else 0):=by decide +kernel

theorem equal_digit_increment (x:ℝ) (n:ℕ):equalAt x n 3+equalAt x n 4=
    2*(if cls x n=0 then 1 else 0)+(if cls x n=1 then 1 else 0):=by
  let u:=indexAt x (n+4)
  have trunc:u/2=indexAt x (n+3):=index_truncate x (n+3) 1
  have h:=four_table ⟨u%16,Nat.mod_lt _ (by decide)⟩
  have cls_eq:pairClass (u%16)=cls x n:=by unfold cls pairClass;apply Fin.ext;simp [u]
  change equalSuffix 3 (u%16/2)+equalSuffix 4 (u%16)=_ at h
  rw [cls_eq] at h
  unfold equalAt
  rw [←trunc]
  change equalSuffix 3 (u/2)+equalSuffix 4 u=_
  convert h using 1
  unfold equalSuffix
  norm_num
  have eq:u/2%8=u%16/2%8:=by omega
  rw [eq]

theorem equal_digit_count (x:ℝ) (n:ℕ):constantWindows x n=∑ i∈range n,(equalAt x i 3+equalAt x i 4):=by
  induction n with
  | zero=>simp [constantWindows,visits]
  | succ n ih=>
    rw [sum_range_succ,←ih,equal_digit_increment]
    simp only [constantWindows,visits]
    omega
#print axioms equal_digit_count
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency


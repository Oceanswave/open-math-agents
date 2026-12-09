import BlockStepRanges
import SmallDyadicReturns
import PeriodicLevelTest
import QuestionExistence
import SplitTwoStepCensus
open private MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open from SplitTwoStepCensus
namespace MinkowskiSeparation.CenterGrowth
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem near_in_parent {n i:ℕ} (fit:i<2^n)
    (l:2*2^n*(mesh n i).a<(2*i+1)*(mesh n i).b)
    (r:(2*i+1)*(mesh n i).d<2*2^n*(mesh n i).c)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    |f z-z|<1/(2:ℝ)^(n+1):=by
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  have mp:0<(2:ℝ)^(n+1):=by positivity
  have b:0<((mesh n i).b:ℝ):=by exact_mod_cast positive n i
  have d:0<((mesh n i).d:ℝ):=by exact_mod_cast positive n (i+1)
  have A:point n i<z:=(div_lt_div_iff₀ b mp).mpr (by
    rw [pow_succ];exact_mod_cast (show (mesh n i).a*(2^n*2)<(2*i+1)*(mesh n i).b by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using l))
  have B:z<point n (i+1):=(div_lt_div_iff₀ mp d).mpr (by
    rw [pow_succ];exact_mod_cast (show (2*i+1)*(mesh n i).d<(mesh n i).c*(2^n*2) by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using r))
  obtain ⟨ma,fa⟩:=mesh_value hf fit.le
  obtain ⟨mb,fb⟩:=mesh_value hf (Nat.succ_le_of_lt fit)
  have mem:z∈Icc (0:ℝ) 1:=⟨ma.1.trans A.le,B.le.trans mb.2⟩
  have left:=LevelTest.mono_strict hf ma mem A
  have right:=LevelTest.mono_strict hf mem mb B
  rw [fa] at left;rw [fb] at right
  change |f z-z|<1/(2:ℝ)^(n+1)
  have expr:(2:ℝ)^(n+1)*z=((2*i+1:ℕ):ℝ):=mul_div_cancel₀ _ mp.ne'
  have lo:((i:ℝ)/2^n)*(2:ℝ)^(n+1)=2*i:=by rw [pow_succ];field_simp
  have hi:(((i+1:ℕ):ℝ)/2^n)*(2:ℝ)^(n+1)=2*(i+1):=by rw [pow_succ];push_cast;field_simp
  have u:=mul_lt_mul_of_pos_right left mp
  have v:=mul_lt_mul_of_pos_right right mp
  rw [lo] at u;rw [hi] at v
  push_cast at expr
  apply (lt_div_iff₀ mp).mpr
  rw [←abs_of_pos mp,←abs_mul,abs_lt]
  rw [sub_mul,mul_comm z _,expr]
  constructor <;> linarith

theorem generated_census {ds:List ℕ} {H n i:ℕ} (ok:blockPrefix ds H=true) (early:n+1≤H)
    (fit:i<2^n) (l:2*2^n*(mesh n i).a<(2*i+1)*(mesh n i).b)
    (r:(2*i+1)*(mesh n i).d<2*2^n*(mesh n i).c)
    (seed:5*2^(n+1)≤12*(2*i+1) ∧ 7*(2*i+1)≤3*2^(n+1)):
    (n,i)∈([(5,13),(9,215),(10,430),(14,6887),(16,27549)]:List (ℕ×ℕ)):=by
  have hf:=MinkowskiConstruction.exists_question
  have mp:0<(2:ℝ)^(n+1):=by positivity
  have lo:(5:ℝ)*2^(n+1)≤12*((2*i+1:ℕ):ℝ):=by exact_mod_cast seed.1
  have hi:(7:ℝ)*((2*i+1:ℕ):ℝ)≤3*2^(n+1):=by exact_mod_cast seed.2
  have mem:((2*i+1:ℕ):ℝ)/2^(n+1)∈Icc (5/12:ℝ) (3/7):=⟨(div_le_div_iff₀ (by norm_num) mp).mpr (by linarith only [lo,mul_comm (12:ℝ) ((2*i+1:ℕ):ℝ)]),
    (div_le_div_iff₀ mp (by norm_num)).mpr (by linarith only [hi,mul_comm (7:ℝ) ((2*i+1:ℕ):ℝ)])⟩
  have win:=MinkowskiSeparation.MixedGrowth.LocalSplit.seed_open mem
  have close:=near_in_parent fit l r hf
  by_cases short:n+1<18
  · have h:=early_step_list hf (J:=2*i+1) (by omega) short win close
    simp only [fiveReturns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
    omega
  · exact False.elim ((generated_step_range ok _ hf (n+1) (2*i+1) (by omega) early win).not_gt close)
#print axioms near_in_parent
#print axioms generated_census
end MinkowskiSeparation.CenterGrowth

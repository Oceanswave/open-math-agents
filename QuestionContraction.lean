import OMAStatements.S_oeis_a048820
namespace MinkowskiConstruction
open Set
open scoped unitInterval NNReal
noncomputable section

abbrev J := Set.Icc (0:ℝ) 1
abbrev E := C(J,ℝ)
def endpoints : Set E := {f | f 0=0 ∧ f 1=1}
abbrev F := ↥endpoints

private theorem closed_both : IsClosed endpoints :=
  (isClosed_eq (show Continuous (fun f:E => f 0) by fun_prop) continuous_const).inter
  (isClosed_eq (show Continuous (fun f:E => f 1) by fun_prop) continuous_const)

noncomputable instance : CompleteSpace F := closed_both.completeSpace_coe
instance : Nonempty F := ⟨⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl⟩⟩

def flip (x:J) : J := ⟨1-x,by constructor <;> linarith [x.property.1,x.property.2]⟩

def fold (x:J) : J := Set.projIcc 0 1 zero_le_one ((x:ℝ)/max (1-(x:ℝ)) x)

private theorem denominator (x:J) : 0 < max (1-(x:ℝ)) x := by
  have := le_max_left (1-(x:ℝ)) x
  have := le_max_right (1-(x:ℝ)) x
  linarith

private theorem fold_val (x:J) : (fold x:ℝ)=(x:ℝ)/max (1-(x:ℝ)) x := by
  apply congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (show (x:ℝ)/max (1-(x:ℝ)) x∈Set.Icc 0 1 from
    ⟨div_nonneg x.property.1 (denominator x).le,(div_le_one (denominator x)).mpr (le_max_right _ _)⟩))

private theorem fold_cont : Continuous fold := by
  apply continuous_projIcc.comp
  exact continuous_subtype_val.div ((continuous_const.sub continuous_subtype_val).max continuous_subtype_val)
    (fun x => (denominator x).ne')

private theorem flip_cont : Continuous flip := (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem fold_mid {x:J} (h:(x:ℝ)=1-x) : fold x = 1 := by
  apply Subtype.ext
  rw [fold_val,max_eq_right h.ge]
  change (x:ℝ)/x=1
  exact div_self (by linarith)

private theorem flip_mid {x:J} (h:(x:ℝ)=1-x) : flip x=x := Subtype.ext h.symm

def raw (f:F) (x:J) : ℝ :=
  if (x:ℝ)≤1-x then f.val (fold x)/2 else 1-f.val (fold (flip x))/2

private theorem raw_cont (f:F) : Continuous (raw f) := by
  apply Continuous.if_le _ _ continuous_subtype_val (continuous_const.sub continuous_subtype_val)
  · intro x h
    rw [flip_mid h,fold_mid h,f.property.2]
    norm_num
  · exact (f.val.continuous.comp fold_cont).div_const _
  · exact continuous_const.sub ((f.val.continuous.comp (fold_cont.comp flip_cont)).div_const _)

private theorem fold_zero : fold 0=0 := by
  apply Subtype.ext
  rw [fold_val]
  norm_num
private theorem flip_one : flip 1=0 := by apply Subtype.ext; norm_num [flip]

def transfer (f:F) : F := ⟨⟨raw f,raw_cont f⟩,by
  constructor
  · change raw f 0=0
    norm_num [raw,fold_zero,f.property.1]
  · change raw f 1=1
    norm_num [raw,flip_one,fold_zero,f.property.1]⟩

private theorem shrink : ContractingWith (1/2:ℝ≥0) transfer := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  change dist (transfer f).val (transfer g).val ≤ _ * dist f.val g.val
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro x
  change dist (raw f x) (raw g x) ≤ _ * dist f.val g.val
  rw [raw,raw]
  split
  · have h:=ContinuousMap.dist_apply_le_dist (f:=f.val) (g:=g.val) (fold x)
    rw [Real.dist_eq] at h ⊢
    rw [←sub_div,abs_div]
    norm_num at *
    linarith
  · have h:=ContinuousMap.dist_apply_le_dist (f:=g.val) (g:=f.val) (fold (flip x))
    rw [dist_comm g.val f.val,Real.dist_eq] at h
    rw [Real.dist_eq,show 1-f.val (fold (flip x))/2-(1-g.val (fold (flip x))/2)=(g.val (fold (flip x))-f.val (fold (flip x)))/2 by ring,abs_div]
    norm_num at *
    linarith

def solution : F := shrink.fixedPoint transfer
theorem solution_eq (x:J) : solution.val x = raw solution x := by
  exact (congrArg (fun h:F => h.val x) shrink.fixedPoint_isFixedPt.eq).symm
end
end MinkowskiConstruction


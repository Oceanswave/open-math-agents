import OMAReductions.R_oeis_a048820_R1_H3_R11_H1_R1

/-! A rational inverse-square exception forces an expanded diagonal cell with a small endpoint denominator. Credit: @Oceanswave. -/
open private OMA.R_oeis_a048820_R1.right_branch OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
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
namespace MinkowskiConstruction
open Set OMA.S_oeis_a048820
noncomputable section

private theorem left_value (x:J) (h:(x:ℝ)≤1-x) :
    solution.val x = solution.val (fold x)/2 := by
  rw [solution_eq x,raw,if_pos h]

private theorem right_value (x:J) (h:1-(x:ℝ)≤x) :
    solution.val x = 1-solution.val (fold (flip x))/2 := by
  rcases eq_or_lt_of_le h with eq|lt
  · rw [left_value x eq.ge,MinkowskiConstruction.flip_mid eq.symm,MinkowskiConstruction.fold_mid eq.symm,solution.property.2]
    norm_num
  · rw [solution_eq x,raw,if_neg (not_le.mpr lt)]

private theorem reflection (x:J) : solution.val (flip x)=1-solution.val x := by
  have invol : flip (flip x)=x:=by apply Subtype.ext;change 1-(1-(x:ℝ))=x;ring
  by_cases h : (x:ℝ)≤1-x
  · have j : 1-((flip x):ℝ)≤flip x:=by change 1-(1-(x:ℝ))≤1-x;linarith
    rw [right_value _ j,invol,left_value x h]
  · have j : ((flip x):ℝ)≤1-(flip x:ℝ):=by change 1-(x:ℝ)≤1-(1-x);linarith
    rw [left_value _ j,right_value x (not_le.mp h).le]
    ring

private theorem image_mem (x:J) : (x:ℝ)/(1+x)∈Icc (0:ℝ) 1 := by
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  exact ⟨div_nonneg x.property.1 den.le,(div_le_one den).mpr (by linarith)⟩

private theorem transform (x:J) : solution.val ⟨(x:ℝ)/(1+x),image_mem x⟩ = solution.val x/2 := by
  let y:J:=⟨(x:ℝ)/(1+x),image_mem x⟩
  have den : 0<1+(x:ℝ):=by linarith [x.property.1]
  have low : (y:ℝ)≤1-y:=by
    change (x:ℝ)/(1+x)≤1-x/(1+x)
    have t : (x:ℝ)/(1+x)≤1/2:= (div_le_iff₀ den).mpr (by linarith [x.property.2])
    linarith
  have back : fold y=x:=by
    apply Subtype.ext
    rw [MinkowskiConstruction.fold_val,max_eq_left low]
    change (x:ℝ)/(1+x)/(1-x/(1+x))=x
    have nz : 1-(x:ℝ)/(1+x)≠0:=by
      have t:=(image_mem x).1
      change (x:ℝ)/(1+x)≤1-x/(1+x) at low
      linarith
    field_simp
    <;> ring
  change solution.val y=solution.val x/2
  rw [left_value y low,back]

def minkowski (x:ℝ) : ℝ := solution.val (projIcc (0:ℝ) 1 zero_le_one x)
private theorem evaluate {x:ℝ} (h:x∈Icc (0:ℝ) 1) : minkowski x=solution.val ⟨x,h⟩ := by
  rw [minkowski,projIcc_of_mem zero_le_one h]

theorem exists_question : IsMinkowskiQuestionMark minkowski := by
  refine ⟨(solution.val.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · exact (evaluate (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.1
  · exact (evaluate (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num)).trans solution.property.2
  · intro x hx
    have hm : 1-x∈Icc (0:ℝ) 1:=(flip ⟨x,hx⟩).property
    rw [evaluate hm,evaluate hx]
    exact reflection ⟨x,hx⟩
  · intro x hx
    rw [evaluate (image_mem ⟨x,hx⟩),evaluate hx]
    exact transform ⟨x,hx⟩
end
end MinkowskiConstruction
-- Credit: @Oceanswave.
-- The compactness argument for the range comes from the project's proof of R1.H2.
namespace CapturedTuple
open Set OMA.S_oeis_a048820
private lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩


abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ

def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def possible (n : ℕ) (u : Cell) : Bool :=
  decide (u.2.2.2.2*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) ∧
    2^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1))

def live : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Nat.rec [(0,1,1,1,0)] fun n prev =>
      (prev.flatMap fun (a,b,c,d,j) =>
        [(a,b,a+c,b+d,2*j),(a+c,b+d,c,d,2*j+1)]).filter fun (a,b,c,d,j) =>
        decide (j*(12*d-5*c) ≤ 2^(n+1)*(4*d+c) ∧
          2^(n+1)*(4*b+a) ≤ (j+1)*(12*b-5*a))

def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z

private theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩

private theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out

private theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]

private theorem checkPossible {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x))
    {n : ℕ} {u : Cell} (h : encodes f x n u) : possible n u = true := by
  obtain ⟨blo,dhi⟩ := bounds h
  obtain ⟨hb,hd,ha,hc,_,z,hz,_,val⟩ := h
  have pos := (minkRange hf x hx).1
  obtain ⟨flo,fhi⟩ := minkRange hf z hz
  have eq : f x*(12-5*x) = 4+x := (eq_div_iff (show (12:ℝ)-5*x ≠ 0 by linarith [hx.2])).mp cross
  have lb : 4*u.2.1+(u.1:ℝ) ≤ f x*(12*u.2.1-5*u.1) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr blo),congrArg (· * (u.2.1:ℝ)) eq]
  have ub : f x*(12*u.2.2.2.1-5*u.2.2.1) ≤ 4*u.2.2.2.1+(u.2.2.1:ℝ) := by
    nlinarith [mul_nonneg pos (sub_nonneg.mpr dhi),congrArg (· * (u.2.2.2.1:ℝ)) eq]
  have ba : 5*u.1 ≤ 12*u.2.1 := by omega
  have dc : 5*u.2.2.1 ≤ 12*u.2.2.2.1 := by omega
  have ba' : (0:ℝ) ≤ 12*u.2.1-5*u.1 := sub_nonneg.mpr (by exact_mod_cast ba)
  have dc' : (0:ℝ) ≤ 12*u.2.2.2.1-5*u.2.2.1 := sub_nonneg.mpr (by exact_mod_cast dc)
  have p : (0:ℝ) ≤ 2^n := by positivity
  have low : (u.2.2.2.2:ℝ)*(12*u.2.2.2.1-5*u.2.2.1) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) := calc
    _ ≤ (2^n*f x)*(12*u.2.2.2.1-5*u.2.2.1) := mul_le_mul_of_nonneg_right (by linarith) dc'
    _ = 2^n*(f x*(12*u.2.2.2.1-5*u.2.2.1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ub p
  have high : (2:ℝ)^n*(4*u.2.1+u.1) ≤ (u.2.2.2.2+1)*(12*u.2.1-5*u.1) := calc
    _ ≤ 2^n*(f x*(12*u.2.1-5*u.1)) := mul_le_mul_of_nonneg_left lb p
    _ = (2^n*f x)*(12*u.2.1-5*u.1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ba'
  unfold possible
  apply decide_eq_true
  constructor
  · exact_mod_cast (show (u.2.2.2.2:ℝ)*((12*u.2.2.2.1-5*u.2.2.1 : ℕ):ℝ) ≤ 2^n*(4*u.2.2.2.1+u.2.2.1) by
      push_cast [Nat.cast_sub dc];exact low)
  · exact_mod_cast (show (2:ℝ)^n*(4*u.2.1+u.1) ≤ ((u.2.2.2.2:ℝ)+1)*((12*u.2.1-5*u.1 : ℕ):ℝ) by
      push_cast [Nat.cast_sub ba];exact high)

theorem crossing_survives {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (cross : f x = (4+x)/(12-5*x)) (n : ℕ) :
    ∃ u ∈ live n, encodes f x n u := by
  induction n with
  | zero =>
    exact ⟨⟨0,1,1,1,0⟩,by simp [live],by
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    rcases u with ⟨a,b,c,d,j⟩
    rcases refineCell hf h with hl|hr
    · exact ⟨left (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hl⟩,hl⟩
    · exact ⟨right (a,b,c,d,j),List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(a,b,c,d,j),hu,by simp [left,right]⟩,checkPossible hf hx cross hr⟩,hr⟩

end CapturedTuple

open CapturedTuple OMA.S_oeis_a048820

theorem CapturedTuple.cover {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Set.Icc 0 1) (hit : f x=(4+x)/(12-5*x)) (n : ℕ) :
    ∃ u∈live n,(u.2.2.2.2:ℝ)≤2^n*f x ∧ 2^n*f x≤u.2.2.2.2+1 := by
  change ∃ u ∈ live n, (u.2.2.2.2:ℝ) ≤ 2^n*f x ∧ 2^n*f x ≤ u.2.2.2.2+1
  obtain ⟨u,hu,_,_,_,_,_,z,hz,_,eq⟩ := crossing_survives hf hx hit n
  have bound := minkRange hf z hz
  exact ⟨u,hu,by linarith [bound.1],by linarith [bound.2]⟩
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
private theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
private theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]

theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩

theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)

theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]

noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith

theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/- Integer numerator and binary denominator exponent of the image of p/q. -/
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega

noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2

theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp

end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation.Strong
open MinkowskiConstruction MinkowskiLocalSlopes.Mesh.Orbit

def Laws (Q : ℕ→ℕ→ℕ×ℕ) : Prop :=
  (∀ q,Q 0 q=(0,0)) ∧ (∀ p q,0<p → q≤p → Q p q=(1,0)) ∧
  (∀ p q,0<p → p<q → 2*p≤q → let v:=Q p (q-p); Q p q=(v.1,v.2+1)) ∧
  (∀ p q,0<p → p<q → q<2*p → let v:=Q (2*p-q) p; Q p q=(2^v.2+v.1,v.2+1))

theorem unique_recursion {Q : ℕ→ℕ→ℕ×ℕ} (laws:Laws Q) (p q : ℕ) : Q p q=question p q := by
  obtain ⟨zero,one,left,right⟩:=laws
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    conv_rhs=>rw [question]
    split
    · rename_i hp;subst p;exact zero q
    · split
      · rename_i hpq;exact one p q (by omega) hpq
      · split
        · rename_i side
          rw [left p q (by omega) (by omega) side,ih (q-p) (by omega)]
        · rename_i side
          rw [right p q (by omega) (by omega) (by omega),ih p (by omega)]

end MinkowskiSeparation.Strong
namespace MinkowskiSeparation.Shadow
theorem closed_den {a b c d p q:ℕ} (det:b*c=a*d+1) (qp:0<q)
    (lo:a*q≤b*p) (hi:p*d≤c*q) : min b d≤q:=by
  let u:=b*p-a*q
  let v:=c*q-p*d
  have eu : a*q+u=b*p:=by dsimp [u];omega
  have ev : p*d+v=c*q:=by dsimp [v];omega
  have sum : b*v+d*u=q:=by
    nlinarith only [congrArg (·*q) det,congrArg (d*·) eu,congrArg (b*·) ev]
  by_cases vz:v=0
  · rw [vz,Nat.mul_zero,Nat.zero_add] at sum
    have up : 1≤u:=by
      by_contra! h
      have zz : u=0:=by omega
      rw [zz,Nat.mul_zero] at sum
      omega
    exact (min_le_right ..).trans (sum ▸ (by simpa using Nat.mul_le_mul_left d up))
  · have vp : 1≤v:=by omega
    have bnd:=Nat.mul_le_mul_left b vp
    simp only [Nat.mul_one] at bnd
    exact (min_le_left ..).trans (by omega)

end MinkowskiSeparation.Shadow
namespace MinkowskiSeparation.ShellSearch
open Set MinkowskiConstruction MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Orbit MinkowskiSeparation.Strong

private theorem dist_of_integer {v s p q:ℕ} (qp:0<q)
    (lo:q*(v*q)<2^s+q*(p*2^s)) (hi:q*(p*2^s)<2^s+q*(v*q)) :
    |(v:ℝ)/2^s-(p:ℝ)/q|≤1/(q:ℝ)^2:=by
  have pos:0<(q:ℝ):=by exact_mod_cast qp
  have powpos:0<(2:ℝ)^s:=by positivity
  have l:(q:ℝ)*(v*q)<2^s+q*(p*2^s):=by exact_mod_cast lo
  have r:(q:ℝ)*(p*2^s)<2^s+q*(v*q):=by exact_mod_cast hi
  apply abs_le.mpr
  constructor
  · field_simp
    nlinarith only [r]
  · field_simp
    nlinarith only [l]

theorem shell_witness : OMA.R_oeis_a048820_R1_H3_R11_H1_R1.H2:=by
  refine ⟨vertex,⟨fun i=>rfl,even_vertex,odd_vertex⟩,?_⟩
  intro Q laws p q e left right height bad
  let n:=2*e
  let M:ℝ:=2^n
  let x:ℝ:=(p:ℝ)/q
  have qp:0<q:=by omega
  have pq:p≤q:=by omega
  have pos:0<(q:ℝ):=by exact_mod_cast qp
  have mp:0<M:=by dsimp [M];positivity
  have inside:x∈Icc (0:ℝ) 1:=⟨by dsimp [x];positivity,(div_le_one pos).mpr (by exact_mod_cast pq)⟩
  have val:minkowski x=dyad (Q p q):=by
    rw [unique_recursion laws];exact question_eq exists_question _ _ qp pq
  have gap:|minkowski x-x|≤1/(q:ℝ)^2:=by
    rw [val]
    exact dist_of_integer qp bad.1 bad.2
  have sc:M≤(q:ℝ)^2:=by
    dsimp [M,n];rw [Nat.mul_comm 2 e,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast height : (2:ℝ)^e≤q) 2
  have near:=gap.trans (one_div_le_one_div_of_le mp sc)
  have dl:=mul_le_mul_of_nonneg_left (abs_le.mp near).1 mp.le
  have du:=mul_le_mul_of_nonneg_left (abs_le.mp near).2 mp.le
  have unit:M*(1/M)=1:=by field_simp
  obtain ⟨i,hi,fa,fc,l,r⟩:=locate exists_question inside n
  change (i:ℝ)≤M*minkowski x at l
  change M*minkowski x≤(i:ℝ)+1 at r
  have low:(i:ℝ)≤M*x+1:=by linarith only [l,du,unit]
  have high:M*x≤(i:ℝ)+2:=by linarith only [r,dl,unit]
  have winl:(27549:ℝ)≤65536*x:=by
    dsimp [x];rw [←mul_div_assoc];exact (le_div_iff₀ pos).mpr (by exact_mod_cast left.le)
  have winr:65536*x≤(27550:ℝ):=by
    dsimp [x];rw [←mul_div_assoc];exact (div_le_iff₀ pos).mpr (by exact_mod_cast right.le)
  have bp:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have a:= (div_le_iff₀ bp).mp fa
  have c:= (le_div_iff₀ dp).mp fc
  have an:(vertex n i).1*q≤(vertex n i).2*p:=by
    have aa:((vertex n i).1:ℝ)*q≤(vertex n i).2*p:=by
      dsimp [x] at a
      rw [div_mul_eq_mul_div] at a
      simpa [mul_comm] using (le_div_iff₀ pos).mp a
    exact_mod_cast aa
  have cn:p*(vertex n (i+1)).2≤(vertex n (i+1)).1*q:=by
    dsimp [x] at c
    rw [div_mul_eq_mul_div] at c
    exact_mod_cast (div_le_iff₀ pos).mp c
  refine ⟨i,hi,⟨?_,?_,?_,?_⟩,Shadow.closed_den (oriented n i hi) qp an cn⟩
  · exact_mod_cast (show (27549:ℝ)*2^n≤65536*((i:ℝ)+2) by
      change 27549*M≤_
      nlinarith only [mul_le_mul_of_nonneg_right winl mp.le,high])
  · exact_mod_cast (show 65536*(i:ℝ)≤27550*(2:ℝ)^n+65536 by
      change _≤27550*M+65536
      nlinarith only [mul_le_mul_of_nonneg_right winr mp.le,low])
  · exact_mod_cast (show ((vertex n i).1:ℝ)*2^n≤((i:ℝ)+2)*(vertex n i).2 by
      change _*M≤_
      nlinarith only [mul_le_mul_of_nonneg_right a mp.le,mul_le_mul_of_nonneg_right high bp.le])
  · exact_mod_cast (show (i:ℝ)*(vertex n (i+1)).2≤(2:ℝ)^n*(vertex n (i+1)).1+(vertex n (i+1)).2 by
      change _≤M*_+_
      nlinarith only [mul_le_mul_of_nonneg_right c mp.le,mul_le_mul_of_nonneg_right low dp.le])
end MinkowskiSeparation.ShellSearch
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R11_H1_R1.H2 := MinkowskiSeparation.ShellSearch.shell_witness

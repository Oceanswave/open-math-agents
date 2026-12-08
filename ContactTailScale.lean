import ScaledContactSupport
import NondyadicRecurrence
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
noncomputable def suffixValue (x:ℝ) (n:ℕ):ℝ:=(2:ℝ)^n*x-address x n

theorem suffix_injective {x:ℝ} (irr:Irrational x):Function.Injective (suffixValue x):=by
  intro m n h
  by_contra different
  have ne:(2:ℤ)^m-(2:ℤ)^n≠0:=by
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne different with less|more
    · exact (pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) less).ne
    · exact (pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2) more).ne'
  apply (irrational_iff_ne_rational x).mp irr ((address x m:ℤ)-address x n) ((2:ℤ)^m-(2:ℤ)^n) ne
  apply (eq_div_iff (by exact_mod_cast ne : ((((2:ℤ)^m-2^n:ℤ)):ℝ)≠0)).mpr
  dsimp [suffixValue] at h
  push_cast
  linarith only [h]

theorem recurring_zero_one {s:ℕ→Bool} (rec_:recurrentDigits s) (N:ℕ):
    ∃ j≥N,s j=false ∧ s (j+1)=true:=by
  obtain ⟨a,ha,za⟩:=rec_ N false
  by_contra! gone
  have all_ (j:ℕ) (jge:a ≤ j):s j=false:=by
    induction j,jge using Nat.le_induction with
    | base=>exact za
    | succ i hi ih=>
      cases h:s (i+1)
      · rfl
      · exact False.elim ((gone i (by omega) ih) h)
  obtain ⟨b,hb,ob⟩:=rec_ a true
  rw [all_ b hb] at ob
  contradiction

theorem suffix_chart_bounds {x:ℝ} (xp:0 ≤ x) {m:ℕ}
    (zero:bit x m=false) (one:bit x (m+1)=true):1/4 ≤ suffixValue x m ∧ suffixValue x m < 1/2:=by
  have a:=address_succ xp m
  have b:=address_succ xp (m+1)
  simp only [zero,one,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at a b
  obtain ⟨l,r⟩:=cell_address xp (m+1+1)
  rw [b,a] at l r
  push_cast at l r
  simp only [pow_succ] at l r
  unfold suffixValue
  constructor <;> linarith only [l,r]

theorem ordinate_increasing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    MonotoneOn (ordinate f) (Ici 0):=by
  intro a ha b hb ab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have fit (x:ℝ) (h:0 ≤ x):x/(1+x)∈Icc (0:ℝ) 1:=
    ⟨div_nonneg h (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  apply Orbit.increasing hf (fit a ha) (fit b hb)
  apply (div_le_div_iff₀ (by linarith : 0 < 1+a) (by linarith : 0 < 1+b)).mpr
  nlinarith only [ab]

theorem ordinate_values {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ordinate f 0=0 ∧ ordinate f (1/3)=1/8 ∧ ordinate f 2=3/4:=by
  have a:point 3 1=(1/3:ℝ)/(1+1/3):=by norm_num [point,vertex,add]
  have b:point 2 3=(2:ℝ)/(1+2):=by norm_num [point,vertex,add]
  have l:=(mesh_value hf (by decide : 1 ≤ 2^3)).2
  have r:=(mesh_value hf (by decide : 3 ≤ 2^2)).2
  rw [a] at l;rw [b] at r
  refine ⟨by simp [ordinate,hf.2.1],?_,?_⟩
  · unfold ordinate;convert l using 1 <;> norm_num
  · unfold ordinate;convert r using 1 <;> norm_num

theorem compact_support_scale {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z p:ℝ}
    (zp:0 ≤ z) (val:1/4 ≤ ordinate f z ∧ ordinate f z ≤ 1/2)
    (sup:SupportingSlope.UpperLine (ordinate f) z p):1/8 ≤ p ∧ p ≤ 2:=by
  obtain ⟨zero,third,two⟩:=ordinate_values hf
  have zlo:1/3 < z:=by
    by_contra! no
    have cmp:=ordinate_increasing hf zp (by norm_num : (1/3:ℝ)∈Ici 0) no
    linarith only [cmp,third,val.1]
  have zhi:z < 2:=by
    by_contra! no
    have cmp:=ordinate_increasing hf (by norm_num : (2:ℝ)∈Ici 0) zp no
    linarith only [cmp,two,val.2]
  have above:=sup 2 (by norm_num)
  have below:=sup 0 (by norm_num)
  rw [two] at above;rw [zero] at below
  have pos:0 < p:=pos_of_mul_pos_left (show 0 < p*(2-z) by linarith only [above,val.2]) (by linarith)
  constructor
  · nlinarith only [above,val.2,mul_nonneg pos.le zp]
  · nlinarith only [below,val.2,mul_nonneg pos.le (sub_nonneg.mpr zlo.le)]

#print axioms suffix_injective
#print axioms recurring_zero_one
#print axioms suffix_chart_bounds
#print axioms compact_support_scale
end MinkowskiSeparation.MixedGrowth.Chords


import SurvivingWordRealization
import QuestionExistence
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem rayUnit_projective {x : ℝ} (low : 0 ≤ x) (hi : x < 1) : rayUnit (projective x)=x := by
  have nz:(1:ℝ)-x≠0:=(sub_pos.mpr hi).ne'
  have z0:0 ≤ projective x:=div_nonneg low (sub_pos.mpr hi).le
  apply (div_eq_iff (by linarith only [z0] : (1:ℝ)+projective x≠0)).mpr
  unfold projective
  field_simp
  <;> ring

theorem positive_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {z slope : ℝ} (zp : 0 < z) (hi : ordinate f z < 1) (line : Supports (ordinate f) z slope) : 0 < slope := by
  let x:=rayUnit z
  have dom:=rayUnit_mem zp.le
  let target:=(1+ordinate f z)/2
  have image:0 ≤ ordinate f z:=by
    have h:=Orbit.increasing hf (show (0:ℝ) ∈ Icc 0 1 by simp) (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) dom.1
    rw [hf.2.1] at h
    exact h
  have tgt:target∈Icc (f 0) (f 1):=by rw [hf.2.1,hf.2.2.1];dsimp[target];constructor <;> linarith only [image,hi]
  obtain ⟨u,du,eu⟩:=intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hf.1 tgt
  have upper:u < 1:=du.2.lt_of_ne (by intro eq;rw [eq,hf.2.2.1] at eu;dsimp[target] at eu;linarith only [eu,hi])
  have order:x < u:=by
    by_contra! le
    have h:=Orbit.increasing hf du (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) le
    rw [eu] at h
    change target ≤ ordinate f z at h
    dsimp[target] at h;linarith only [h,hi]
  have vp:0 ≤ projective u:=div_nonneg du.1 (sub_pos.mpr upper).le
  have left_:=projective_strict order upper
  change projective (rayUnit z) < projective u at left_
  rw [projective_rayUnit zp.le] at left_
  have bound:=line (projective u) vp
  change f (rayUnit (projective u))-ordinate f z ≤ slope*(projective u-z) at bound
  rw [rayUnit_projective du.1 upper,eu] at bound
  exact pos_of_mul_pos_left (by dsimp[target] at bound;linarith only [hi,bound] : 0 < slope*(projective u-z)) (sub_pos.mpr left_).le

theorem realizes_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {s : ℕ → Bool}
    (all_ : ∀ N,survives s N) :
    ∃ z slope : ℝ,0 < z ∧ 0 < slope ∧ Supports (ordinate f) z slope ∧ bit (ordinate f z)=s := by
  obtain ⟨x,dom,br⟩:=word_brackets f hf s
  obtain ⟨inside,dig⟩:=word_addresses br (fun n=>(all_ (n+8)).2 n le_rfl)
  have interval:0 < f x ∧ f x < 1:=by simpa [block] using inside 0
  have lo:0 < x:=dom.1.lt_of_ne (by intro eq;rw [←eq,hf.2.1] at interval;exact lt_irrefl _ interval.1)
  have hi:x < 1:=dom.2.lt_of_ne (by intro eq;rw [eq,hf.2.2.1] at interval;exact lt_irrefl _ interval.2)
  let z:=projective x
  have zp:0 < z:=div_pos lo (sub_pos.mpr hi)
  have back:rayUnit z=x:=rayUnit_projective dom.1 hi
  have ord:ordinate f z=f x:=congrArg f back
  have clear_ (n l k : ℕ) : ¬above n l (block s 0 n) k := by
    intro cert
    have free:=(all_ n).1 0 n (by omega)
    have ⟨jl,jk,lim,rest⟩:=cert
    exact free ⟨l,by omega⟩ ⟨k,by omega⟩ cert
  obtain ⟨slope,line⟩:=line_from_clear hf zp (back.symm ▸ br) clear_
  exact ⟨z,slope,zp,positive_support hf zp (ord ▸ interval.2) line,line,ord.symm ▸ dig⟩

theorem finite_test_of_supported_repeats (h : ∀ z slope : ℝ,0 < z → 0 < slope →
    Supports (ordinate MinkowskiConstruction.minkowski) z slope →
    ∀ C : ℕ,∃ N,repeatWithin (bit (ordinate MinkowskiConstruction.minkowski z)) C N) : finiteRepeatTest := by
  apply survives_forever_iff.mpr
  intro s all_ C
  obtain ⟨z,slope,zp,sp,line,dig⟩:=realizes_support MinkowskiConstruction.exists_question all_
  rw [←dig]
  exact h z slope zp sp line C

#print axioms realizes_support
#print axioms finite_test_of_supported_repeats
end MinkowskiSeparation.MixedGrowth.Chords.Rotation


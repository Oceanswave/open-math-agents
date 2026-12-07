import FareyExcursion
namespace MinkowskiSeparation.Bisection.Excursion
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

noncomputable def chart (s:Box) (t:ℝ):ℝ:=Chart.frac s (1-t) t

theorem chart_image {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Jump.Reach s)
    {u:ℝ} (hu:u∈Icc (0:ℝ) 1):(s.m:ℝ)*f (chart s u)=s.j+f u:=by
  have h:=Chart.reach_conjugacy reach f hf (1-u) u (sub_nonneg.mpr hu.2) hu.1 (by linarith)
  simpa only [chart,sub_add_cancel,div_one] using h

theorem chart_cont (s:Box) (b:0 < s.b) (d:0 < s.d):ContinuousOn (chart s) (Icc (0:ℝ) 1):=by
  unfold chart Chart.frac;apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro u hu;exact (blend_pos (by exact_mod_cast b) (by exact_mod_cast d) hu).ne'

private theorem unit_image {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):f t∈Icc (0:ℝ) 1:=by
  have a:=Orbit.increasing hf (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num) ht ht.1
  have b:=Orbit.increasing hf ht (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) ht.2
  exact ⟨by rwa [hf.2.1] at a,by rwa [hf.2.2.1] at b⟩

theorem sibling_chart_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    (∃ x∈discarded n,f x=x) ↔ ∃ u∈Icc (0:ℝ) 1,f (chart (siblingBox n) u)=chart (siblingBox n) u:=by
  let h:=16+n+1
  let j:=sibling n
  let s:=siblingBox n
  obtain ⟨eq,sz⟩:=sibling_shape n
  change s=mesh h j at eq
  change j < 2^h at sz
  have reach:Jump.Reach s:=⟨h,j,sz,eq⟩
  have bp:0 < s.b:=by rw [eq];exact positive h j
  have dp:0 < s.d:=by rw [eq];exact positive h (j+1)
  have end0:chart s 0=point h j:=by rw [eq];simp [chart,Chart.frac,mesh,point]
  have end1:chart s 1=point h (j+1):=by rw [eq];simp [chart,Chart.frac,mesh,point]
  constructor
  · rintro ⟨x,off,fix⟩
    obtain ⟨_,l,r⟩:=fixed_bounds hf (discarded_seed n off) fix (show x∈cell h j from off)
    have good:x∈Icc (chart s 0) (chart s 1):=by rw [end0,end1];exact ⟨l,r⟩
    obtain ⟨u,hu,v⟩:=intermediate_value_Icc zero_le_one (chart_cont s bp dp) good
    exact ⟨u,hu,by change f (chart s u)=chart s u;rw [v,fix]⟩
  · rintro ⟨u,hu,fix⟩
    have val:=chart_image hf reach hu
    change f (chart s u)=chart s u at fix
    rw [fix] at val
    have scale:s.m=2^h:=congrArg Box.m eq
    have idx:s.j=j:=congrArg Box.j eq
    rw [scale,idx,Nat.cast_pow,Nat.cast_ofNat] at val
    have bound:=unit_image hf hu
    refine ⟨chart s u,?_,fix⟩
    change chart s u∈cell h j
    apply mem_cell.mpr;change (j:ℝ) ≤ 2^h*chart s u ∧ 2^h*chart s u ≤ j+1
    rw [val];constructor <;> linarith only [bound.1,bound.2]

noncomputable def outMap (n:ℕ) (u:ℝ):ℝ:=
    if takeLeft (path n) then chart (path n).right u else chart (path n).left (1-u)

theorem oriented_chart_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    (∃ x∈discarded n,f x=x) ↔ ∃ u∈Icc (0:ℝ) 1,f (outMap n u)=outMap n u:=by
  rw [sibling_chart_iff hf]
  by_cases h:takeLeft (path n)
  · simp [outMap,siblingBox,h]
  · simp only [outMap,siblingBox,if_neg h]
    constructor <;> rintro ⟨u,hu,eq⟩
    · exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,by simpa using eq⟩
    · exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,eq⟩

#print axioms oriented_chart_iff
end MinkowskiSeparation.Bisection.Excursion



import RegisterRootCertificates
open private MinkowskiSeparation.Bisection.possible_fixed from SiblingExtinction
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Filter
open scoped Topology

def residual (n j : ℕ) : ℤ := (j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1

theorem sign_change_is_bracket (n i : ℕ) (flip : ¬(0<residual n i ↔ 0<residual n (i+1))) :
    straddling (encode (mesh n i))=true := by
  apply decide_eq_true
  change 0≤(((2^n:ℕ):ℤ)*(vertex n i).1-(i:ℤ)*(vertex n i).2)*
    (((i:ℤ)+1)*(vertex n (i+1)).2-((2^n:ℕ):ℤ)*(vertex n (i+1)).1)
  have e:(((2^n:ℕ):ℤ)*(vertex n i).1-(i:ℤ)*(vertex n i).2)= -residual n i:=by unfold residual;push_cast;ring
  rw [e]
  change 0≤(-residual n i)*(((i:ℤ)+1)*(vertex n (i+1)).2-((2^n:ℕ):ℤ)*(vertex n (i+1)).1)
  have er:((i:ℤ)+1)*(vertex n (i+1)).2-((2^n:ℕ):ℤ)*(vertex n (i+1)).1=residual n (i+1):=by unfold residual;push_cast;rfl
  rw [er];by_cases h:0<residual n i
  · have neg:residual n (i+1)≤0:=le_of_not_gt (fun u=>flip (iff_of_true h u))
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.le) neg
  · have pos:0<residual n (i+1):=by by_contra o;exact flip (iff_of_false h o)
    exact mul_nonneg (neg_nonneg.mpr (le_of_not_gt h)) pos.le

theorem found_at_descendant {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (t n j i : ℕ)
    (sub : cell n j⊆cell 16 27549) (fit : j<2^n)
    (lo : 2^t*j≤ i) (hi : i<2^t*(j+1)) (cert : straddling (encode (mesh (n+t) i))=true) :
    findBracket t (encode (mesh n j))=true := by
  induction t generalizing n j with
  | zero=>
    simp only [pow_zero,one_mul] at lo hi
    have same:i=j:=by omega
    subst j
    obtain ⟨x,loc,fx⟩:=bracket_sound hf n i fit cert
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (MinkowskiSeparation.Bisection.possible_fixed hf (sub loc) fx n i loc),cert⟩
  | succ t ih=>
    rw [show n+(t+1)=n+1+t by omega] at cert
    have mid:2^t*(2*j+1)=2^(t+1)*j+2^t:=by rw [pow_succ];ring
    have llim:2^t*(2*j)=2^(t+1)*j:=by rw [pow_succ];ring
    have rlim:2^t*(2*j+1+1)=2^(t+1)*(j+1):=by rw [pow_succ];ring
    have child:findBracket t (left (encode (mesh n j)))=true ∨ findBracket t (right (encode (mesh n j)))=true:=by
      by_cases h:i<2^t*(2*j+1)
      · left
        rw [←encode_left,←mesh_left]
        exact ih (n+1) (2*j) (fun y hy=>sub ((children n j) ▸ Or.inl hy)) (by rw [pow_succ];omega) (llim ▸ lo) h cert
      · right
        rw [←encode_right,←mesh_right]
        exact ih (n+1) (2*j+1) (fun y hy=>sub ((children n j) ▸ Or.inr hy)) (by rw [pow_succ];omega) (by omega) (rlim ▸ hi) cert
    have ex:∃ x∈cell n j,f x=x:=by
      rcases child with l|r
      · rw [←encode_left,←mesh_left] at l
        obtain ⟨x,mem,fx⟩:=find_sound hf t _ _ (by rw [pow_succ];omega) l
        exact ⟨_,children n j ▸ Or.inl mem,fx⟩
      · rw [←encode_right,←mesh_right] at r
        obtain ⟨x,mem,fx⟩:=find_sound hf t _ _ (by rw [pow_succ];omega) r
        exact ⟨_,children n j ▸ Or.inr mem,fx⟩
    obtain ⟨x,loc,fx⟩:=ex
    have live:=MinkowskiSeparation.Bisection.possible_fixed hf (sub loc) fx n j loc
    simp only [findBracket,decide_eq_true live,Bool.true_and,Bool.or_eq_true]
    tauto

theorem dyadic_approach {x : ℝ} (xp : 0≤x) :
    Tendsto (fun n:ℕ=>(address x n:ℝ)/2^n) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro e ep
  obtain ⟨k,big⟩:=pow_unbounded_of_one_lt (1/e) (by norm_num : (1:ℝ)<2)
  refine ⟨k,fun n hn=>?_⟩
  have p:0<(2:ℝ)^n:=by positivity
  have large:1<e*2^n:=by
    have b:= (div_lt_iff₀ ep).mp (big.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn))
    linarith only [b,mul_comm e ((2:ℝ)^n)]
  obtain ⟨l,r⟩:=cell_address xp n
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ p).mpr (by linarith only [l,mul_comm x ((2:ℝ)^n)]))),neg_sub]
  apply sub_lt_comm.mp
  exact (lt_div_iff₀ p).mpr (by nlinarith only [large,r])

#print axioms found_at_descendant
#print axioms dyadic_approach
end MinkowskiSeparation.Bisection.Occupancy


import BirthEndpointSecants
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

private theorem right_anchor {x r y t z K:ℝ} (xy:x≤y) (yr:y≤r) (rt:r≤t) (yz:y≤z)
    (one:1≤K) (cap:|z-y|≤K*|t-r|):|z-x|≤K*|t-x|:=by
  rw [abs_of_nonneg (sub_nonneg.mpr yz),abs_of_nonneg (sub_nonneg.mpr rt)] at cap
  rw [abs_of_nonneg (sub_nonneg.mpr (xy.trans yz)),abs_of_nonneg (sub_nonneg.mpr (xy.trans (yr.trans rt)))]
  nlinarith only [cap,yr,mul_le_mul_of_nonneg_right one (sub_nonneg.mpr (xy.trans yr))]

theorem sibling_exit_bound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x t:ℝ} (fx:f x=x)
    (unit_:t∈Icc (0:ℝ) 1) {n j c:ℕ} (fit:j<2^n) (child:c=2*j ∨ c=2*j+1)
    (rev:reversedEdge (n+1) c) (hit:x∈Bisection.cell (n+1) c)
    (parent:f t∈Bisection.cell n j) (exit_:f t∉Bisection.cell (n+1) c)
    {K:ℝ} (one:1≤K) (height:(6/5)*(den (n+1) (2*j+1):ℝ)^2≤K*2^(n+1)):
    |f t-x|≤K*|t-x|:=by
  let r:=point (n+1) (2*j+1)
  let M:ℝ:=2^(n+1)
  have mp:0<M:=by dsimp [M];positivity
  obtain ⟨fit2,L,R⟩:=birth_neighbors (q:=den (n+1) (2*j+1)) fit rfl
  have bound:2*j+1≤2^(n+1):=by omega
  obtain ⟨ru,V⟩:=mesh_value hf bound
  have mid:M*f r=2*j+1:=by
    change M*f (point (n+1) (2*j+1))=_
    rw [V]
    push_cast
    dsimp only [M]
    field_simp
  obtain ⟨lo,hi⟩:=mem_cell.mp parent
  have A:2*(j:ℝ)≤M*f t:=by dsimp only [M];rw [pow_succ];nlinarith only [lo]
  have B:M*f t≤2*(j:ℝ)+2:=by dsimp only [M];rw [pow_succ];nlinarith only [hi]
  have close:M*|f t-f r|≤1:=by
    rw [←abs_of_nonneg mp.le,←abs_mul,mul_sub,abs_le]
    constructor <;> linarith only [mid,A,B]
  have image:=birth_endpoint_secant hf fit2 L R close
  have cap:|f t-f r|≤K*|t-r|:=by
    apply (mul_le_mul_iff_right₀ mp).mp
    change M*|f t-f r|≤M*(K*|t-r|)
    exact image.trans ((mul_le_mul_of_nonneg_right height (abs_nonneg _)).trans_eq (by dsimp only [M];ring))
  obtain ⟨ll,ly,ry,rr⟩:=endpoint_toward hf fx rev hit
  rcases child with e|e
  · subst c
    have Y:f r<f t:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨A,by change M*f t≤_;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le]⟩
    have T:r<t:=(LevelTest.mono_strict hf).lt_iff_lt ru unit_ |>.mp Y
    exact right_anchor ry.le rr.le T.le Y.le one cap
  · subst c
    have Y:f t<f r:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨by change _≤M*f t;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le],by linarith only [B]⟩
    have T:t<r:=(LevelTest.mono_strict hf).lt_iff_lt unit_ ru |>.mp Y
    have neg:=right_anchor (x:= -x) (y:= -f r) (r:= -r) (t:= -t) (z:= -f t)
      (neg_le_neg ly.le) (neg_le_neg ll.le) (neg_le_neg T.le) (neg_le_neg Y.le) one (by simpa only [neg_sub_neg,abs_sub_comm (f r) (f t),abs_sub_comm r t] using cap)
    simpa only [neg_sub_neg,abs_sub_comm x (f t),abs_sub_comm x t] using neg
#print axioms sibling_exit_bound
end MinkowskiSeparation.CenterGrowth

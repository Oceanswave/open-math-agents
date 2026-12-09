import OrientedSiblingSlope
open private MinkowskiSeparation.CenterGrowth.right_anchor from DescendingSiblingSecant
open private MinkowskiSeparation.CenterGrowth.child_choice from DescendingThreeSlope
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

theorem calibrated_exit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x t:ℝ} (fx:f x=x)
    (unit_:t∈Icc (0:ℝ) 1) {n₀ i₀:ℕ} (start:reversedEdge n₀ i₀) (k:ℕ) (late:5 ≤ k)
    (hit:x∈descentCell n₀ i₀ (k+1)) (parent:f t∈descentCell n₀ i₀ k)
    (exit_:f t∉descentCell n₀ i₀ (k+1)) {K:ℝ} (one:1 ≤ K)
    (cost:(199/100)*(2:ℝ)^(n₀+k+1)+51*(heightPair n₀ i₀:ℝ)^2 ≤ K*2^(n₀+k+1)):
    |f t-x| ≤ K*|t-x|:=by
  let n:=n₀+k
  let j:=descent n₀ i₀ k
  let c:=reversedChild n j
  have rev:reversedEdge (n+1) c:=descent_reversed start (k+1)
  have fit:j<2^n:=(descent_reversed start k).1
  have child:c=2*j ∨ c=2*j+1:=MinkowskiSeparation.CenterGrowth.child_choice n j
  change x∈Bisection.cell (n+1) c at hit
  change f t∉Bisection.cell (n+1) c at exit_
  let r:=point (n+1) (2*j+1)
  let M:ℝ:=2^(n+1)
  have mp:0<M:=by dsimp [M];positivity
  obtain ⟨fit2,L,R⟩:=birth_neighbors (q:=den (n+1) (2*j+1)) fit rfl
  have bound:2*j+1 ≤ 2^(n+1):=by omega
  obtain ⟨ru,V⟩:=mesh_value hf bound
  have mid:M*f r=2*j+1:=by
    change M*f (point (n+1) (2*j+1))=_
    rw [V]
    push_cast
    dsimp only [M]
    field_simp
  obtain ⟨lo,hi⟩:=mem_cell.mp parent
  have A:2*(j:ℝ) ≤ M*f t:=by dsimp only [M];rw [pow_succ];nlinarith only [lo]
  have B:M*f t ≤ 2*(j:ℝ)+2:=by dsimp only [M];rw [pow_succ];nlinarith only [hi]
  let a:=den n j
  let b:=den n (j+1)
  have ap:0<a:=positive n j
  have bp:0<b:=positive n (j+1)
  have ld:den (n+1) (2*j)=a:=Fourfold.den_even n j
  have rd:den (n+1) (2*j+2)=b:=by rw [show 2*j+2=2*(j+1) by omega,Fourfold.den_even]
  have q:den (n+1) (2*j+1)=a+b:=Fourfold.den_mid n j
  have pleft:=mesh_value hf (show 2*j ≤ 2^(n+1) by omega)
  have pright:=mesh_value hf fit2
  have lbound:point (n+1) (2*j) ≤ t:=by
    apply ((LevelTest.mono_strict hf).le_iff_le pleft.1 unit_).mp
    rw [pleft.2]
    apply (div_le_iff₀ mp).mpr
    push_cast
    linarith only [A,mul_comm M (f t)]
  have rbound:t ≤ point (n+1) (2*j+2):=by
    apply ((LevelTest.mono_strict hf).le_iff_le unit_ pright.1).mp
    rw [pright.2]
    apply (le_div_iff₀ mp).mpr
    push_cast
    linarith only [B,mul_comm M (f t)]
  have image:=full_shaped_endpoint hf fit2 (by rw [ld,q];omega) (by rw [rd,q];omega) t lbound rbound
  have area:den (n+1) c*den (n+1) (c+1) ≤ 2^(n+1):=by
    have V:=reversed_edge_area rev
    dsimp only at V
    dsimp only [den]
    omega
  have transfer {d e:ℕ} (D:0<d) (E:0<e) (names:(d=a ∧ e=b) ∨ (e=a ∧ d=b)) (add_:a+b=d+e)
      (area':(d+e)*e ≤ 2^(n+1)) (dir:(if r ≤ t then b else a)=d):
      |f t-f r| ≤ K*|t-r|:=by
    have H:=calibrated_cost start k late d e D E names area'
    change M*|f t-f r| ≤ (caps[angle (den (n+1) (2*j+1)) (if r ≤ t then den (n+1) (2*j+2) else den (n+1) (2*j))/64]!:ℝ)/16384*(den (n+1) (2*j+1):ℝ)^2*|t-r| at image
    rw [ld,rd,q,dir,add_] at image
    apply (mul_le_mul_iff_right₀ mp).mp
    exact image.trans ((mul_le_mul_of_nonneg_right (H.trans cost) (abs_nonneg _)).trans_eq (by dsimp only [M,n];ring))
  obtain ⟨ll,ly,ry,rr⟩:=endpoint_toward hf fx rev hit
  rcases child with e|e
  · rw [e] at exit_ hit rev area ll ly ry rr
    have Y:f r<f t:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨A,by change M*f t ≤ _;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le]⟩
    have T:r<t:=(LevelTest.mono_strict hf).lt_iff_lt ru unit_ |>.mp Y
    have A':(b+a)*a ≤ 2^(n+1):=by rw [ld,q] at area;simpa only [Nat.add_comm b a,Nat.mul_comm (a+b)] using area
    exact MinkowskiSeparation.CenterGrowth.right_anchor ry.le rr.le T.le Y.le one (transfer bp ap (Or.inr ⟨rfl,rfl⟩) (Nat.add_comm ..) A' (if_pos T.le))
  · rw [e] at exit_ hit rev area ll ly ry rr
    have Y:f t<f r:=by
      by_contra! H
      apply exit_
      apply mem_cell.mpr
      unfold Located
      push_cast
      exact ⟨by change _ ≤ M*f t;linarith only [mid,mul_le_mul_of_nonneg_left H mp.le],by linarith only [B]⟩
    have T:t<r:=(LevelTest.mono_strict hf).lt_iff_lt unit_ ru |>.mp Y
    have A':(a+b)*b ≤ 2^(n+1):=by rw [q,rd] at area;exact area
    have cap:=transfer ap bp (Or.inl ⟨rfl,rfl⟩) rfl A' (if_neg (not_le.mpr T))
    have neg:=MinkowskiSeparation.CenterGrowth.right_anchor (x:= -x) (y:= -f r) (r:= -r) (t:= -t) (z:= -f t)
      (neg_le_neg ly.le) (neg_le_neg ll.le) (neg_le_neg T.le) (neg_le_neg Y.le) one (by simpa only [neg_sub_neg,abs_sub_comm (f r) (f t),abs_sub_comm r t] using cap)
    simpa only [neg_sub_neg,abs_sub_comm x (f t),abs_sub_comm x t] using neg
#print axioms calibrated_exit
end MinkowskiSeparation.CenterGrowth.Sibling

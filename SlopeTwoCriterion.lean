import CalibratedSiblingExit
import ThreeSlopeCover
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
theorem reverse_calibrated_with_area {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃N:ℕ,∀m≥N,areaPair m (indexAt x m)<2^m) ∧ ∀ε:ℝ,0<ε →
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(199/100+ε)*|t-x|:=by
  obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
  obtain ⟨x,⟨fx,path⟩,_⟩:=descending_fixed hf w
  have win: x∈Ioo (5/12:ℝ) (3/7):=(reversed_cell_images hf w (path 0)).2.1
  have unit_:x∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have area (m:ℕ) (hm:n ≤ m):areaPair m (indexAt x m)<2^m:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
    have w':=descent_reversed w k
    rw [located_index hf half fx (mem_cell.mp (path k))]
    have G:=reversed_edge_area w'
    dsimp only at G
    change (vertex (n+k) (descent n i k)).2*(vertex (n+k) (descent n i k+1)).2<2^(n+k)
    have p:=positive (n+k) (descent n i k)
    omega
  refine ⟨x,win,fx,⟨n,area⟩,?_⟩
  intro ε ep
  let init:ℝ:=(heightPair n i:ℝ)^2
  obtain ⟨K₀,large⟩:=pow_unbounded_of_one_lt (51*init/ε) (by norm_num : (1:ℝ)<2)
  let K:=K₀+5
  let j:=descent n i K
  let m:=n+K
  have V:=descent_reversed w K
  have E:=endpoint_toward hf fx V (path K)
  let e:=min (x-f (point m j)) (f (point m (j+1))-x)
  have epos:0<e:=lt_min (sub_pos.mpr E.2.1) (sub_pos.mpr E.2.2.1)
  obtain ⟨δ,dp,continuity⟩:=(Metric.continuousWithinAt_iff.mp (hf.1 x unit_)) e epos
  refine ⟨δ,dp,?_⟩
  intro t ut near_
  by_cases same:f t=x
  · rw [same,sub_self,abs_zero];positivity
  have d:|f t-x|<e:=by
    have h:=continuity ut (by simpa only [Real.dist_eq] using near_)
    simpa only [Real.dist_eq,fx] using h
  have inside:f t∈descentCell n i K:=by
    obtain ⟨l,u⟩:=abs_lt.mp d
    have L:f (point m j)≤f t:=by linarith only [l,min_le_left (x-f (point m j)) (f (point m (j+1))-x)]
    have R:f t≤f (point m (j+1)):=by linarith only [u,min_le_right (x-f (point m j)) (f (point m (j+1))-x)]
    rw [(mesh_value hf V.1.le).2] at L
    rw [(mesh_value hf V.1).2] at R
    push_cast at R
    exact ⟨L,R⟩
  have leaves:∃k:ℕ,f t∉descentCell n i (K+k):=by
    by_contra! all_
    have stays (k:ℕ):f t∈descentCell n i k:=(antitone_nat_of_succ_le (f:=descentCell n i) (descentCell_nested n i))
      (show k≤K+k by omega) (all_ k)
    exact same (unique_descent_value n i stays path)
  classical
  let h:=Nat.find leaves
  have bad:f t∉descentCell n i (K+h):=Nat.find_spec leaves
  have hz:0<h:=by
    by_contra! z
    have eq:h=0:=by omega
    exact bad (by simpa only [eq,Nat.add_zero] using inside)
  let k:=K+(h-1)
  have prev:f t∈descentCell n i k:=by
    have P:=Nat.find_min leaves (show h-1<h by omega)
    exact not_not.mp P
  have next:f t∉descentCell n i (k+1):=by
    rw [show k+1=K+h by dsimp only [k];omega]
    exact bad
  apply Sibling.calibrated_exit hf fx ut w k (by dsimp only [k,K];omega) (path (k+1)) prev next
    (by linarith only [ep] : 1≤199/100+ε)
  have V:=large.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (show K₀≤n+k+1 by dsimp only [k,K];omega))
  have A:=(div_lt_iff₀ ep).mp V
  change (199/100)*(2:ℝ)^(n+k+1)+51*init≤(199/100+ε)*2^(n+k+1)
  nlinarith only [A]
theorem reverse_calibrated_slope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧ ∀ε:ℝ,0<ε →
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(199/100+ε)*|t-x|:=by
  obtain ⟨x,win,fx,⟨N,A⟩,slopes⟩:=reverse_calibrated_with_area hf rev
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  refine ⟨x,win,fx,⟨N,?_⟩,slopes⟩
  intro hit
  have G:=A (16+N) (by omega)
  rw [located_index hf half fx (mem_cell.mp hit)] at G
  have H:=product_large N
  rw [(shape N).1] at H
  exact (not_lt_of_ge H) G
theorem five_iff_calibrated_covers {C:ℝ} (big:199/100<C):(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe C m v:=by
  constructor
  · intro five
    exact secant_cover_of_unique (fun rev=>by obtain ⟨n,i,h⟩:=integer_row_adjacent.mp rev;exact (five_iff_no_reversed_edge.mp five n i) h) C
  · intro covers
    apply five_iff_no_reversed_edge.mpr
    intro n i rev
    let hf:=MinkowskiConstruction.exists_question
    obtain ⟨x,seed,fx,⟨u,off⟩,all_⟩:=reverse_calibrated_slope hf (integer_row_adjacent.mpr ⟨n,i,rev⟩)
    obtain ⟨δ,dp,cap⟩:=all_ (C-199/100) (sub_pos.mpr big)
    obtain ⟨m,small⟩:=exists_nat_one_div_lt dp
    obtain ⟨S,cover_⟩:=covers u m
    have B:x∈outerBand u:=⟨⟨seed.1.le,seed.2.le⟩,fun h=>off (by rw [bracket_endpoints];exact ⟨h.1.le,h.2.le⟩)⟩
    obtain ⟨v,h⟩:=mem_iUnion.mp (cover_ B)
    obtain ⟨_,H⟩:=mem_iUnion.mp h
    unfold slopeProbe at H
    split at H
    next fit=>
      obtain ⟨A,F⟩:=mesh_value hf fit.le
      have P:=cap _ A (H.1.trans small)
      rw [F,show 199/100+(C-199/100)=C by ring] at P
      exact (not_lt_of_ge P) H.2
    next=>exact H
theorem five_iff_slope_two_covers:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe 2 m v:=
  five_iff_calibrated_covers (by norm_num)
#print axioms reverse_calibrated_with_area
#print axioms reverse_calibrated_slope
#print axioms five_iff_calibrated_covers
#print axioms five_iff_slope_two_covers
end MinkowskiSeparation.CenterGrowth

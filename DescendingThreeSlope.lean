import DescendingSiblingSecant
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
open MinkowskiLocalSlopes.Mesh.Blocks

private theorem child_choice (n i:ℕ):reversedChild n i=2*i ∨ reversedChild n i=2*i+1:=by
  unfold reversedChild;split <;> simp

theorem height_on_descent {n i:ℕ} (rev:reversedEdge n i) (k:ℕ):
    2*heightPair (n+k) (descent n i k)^2≤2*heightPair n i^2+5*2^(n+k):=by
  induction k with
  | zero=>simp only [Nat.add_zero,descent];omega
  | succ k ih=>
    let m:=n+k
    let j:=descent n i k
    let c:=reversedChild m j
    have parent:c/2=j:=by rcases child_choice m j with A|A <;> dsimp only [c] <;> rw [A] <;> omega
    have H:=refined_height_child m c
    rw [parent] at H
    have V:areaPair m j<2^m:=by
      have G:=reversed_edge_area (descent_reversed rev k)
      change (vertex m j).2*(vertex m (j+1)).2<2^m
      have p:=positive m j
      change (vertex m j).2*(vertex m (j+1)).2+(vertex m j).2+(vertex m (j+1)).2≤2^m at G
      omega
    change 2*heightPair (m+1) c^2≤2*heightPair n i^2+5*2^(m+1)
    change 2*heightPair m j^2≤2*heightPair n i^2+5*2^m at ih
    rw [pow_succ (2:ℕ) m];omega

theorem reverse_three_with_area {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃N:ℕ,∀m≥N,areaPair m (indexAt x m)<2^m) ∧ ∀ε:ℝ,0<ε →
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(3+ε)*|t-x|:=by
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
  obtain ⟨K,large⟩:=pow_unbounded_of_one_lt ((6/5)*init/ε) (by norm_num : (1:ℝ)<2)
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
  let v:=n+k
  let J:=descent n i k
  let c:=reversedChild v J
  have exit_:f t∉Bisection.cell (v+1) c:=by
    rw [show K+h=k+1 by dsimp only [k];omega] at bad
    exact bad
  have child:=child_choice v J
  have qle:den (v+1) (2*J+1)≤heightPair (v+1) c:=by
    rcases child with a|a
    · dsimp only [c] at *;rw [a];exact le_max_right _ _
    · dsimp only [c] at *;rw [a];exact le_max_left _ _
  have small:(6/5)*(den (v+1) (2*J+1):ℝ)^2≤(3+ε)*2^(v+1):=by
    have G:2*(heightPair (v+1) c:ℝ)^2≤2*init+5*2^(v+1):=by
      dsimp only [init]
      exact_mod_cast height_on_descent w (k+1)
    have D:(den (v+1) (2*J+1):ℝ)^2≤(heightPair (v+1) c:ℝ)^2:=by exact_mod_cast Nat.pow_le_pow_left qle 2
    have P:=large.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show K≤v+1 by dsimp only [v,k];omega))
    have A:=(div_lt_iff₀ ep).mp P
    nlinarith only [G,D,A]
  exact sibling_exit_bound hf fx ut (descent_reversed w k).1 child (descent_reversed w (k+1))
    (path (k+1)) prev exit_ (by linarith only [ep] : 1≤3+ε) small
theorem reverse_three_slope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧ ∀ε:ℝ,0<ε →
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(3+ε)*|t-x|:=by
  obtain ⟨x,win,fx,⟨N,A⟩,slopes⟩:=reverse_three_with_area hf rev
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  refine ⟨x,win,fx,⟨N,?_⟩,slopes⟩
  intro hit
  have G:=A (16+N) (by omega)
  rw [located_index hf half fx (mem_cell.mp hit)] at G
  have H:=product_large N
  rw [(shape N).1] at H
  exact (not_lt_of_ge H) G
#print axioms height_on_descent
#print axioms reverse_three_with_area
#print axioms reverse_three_slope
end MinkowskiSeparation.CenterGrowth

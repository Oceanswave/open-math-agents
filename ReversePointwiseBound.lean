import PointwiseFixedGrowth
import ReversalPrefixGrowth
import CanonicalCrossingGeometry
open private MinkowskiSeparation.CenterGrowth.height_child MinkowskiSeparation.CenterGrowth.located_parent from PointwiseFixedGrowth
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

theorem located_index {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (hx:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) {n i:ℕ} (loc:Located n i x):indexAt x n=i:=by
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) hx.1.le)).mpr
  refine ⟨loc.1,lt_of_le_of_ne loc.2 ?_⟩
  intro E
  apply Orbit.no_left_dyadic hf hx fx n (i+1)
  apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
  push_cast
  linarith only [E,mul_comm x ((2:ℝ)^n)]

theorem tail_height {x:ℝ} (N:ℕ)
    (area:∀n≥N,∀i:ℕ,i<2^n → Located n i x → areaPair n i≤2^n):
    ∀n≥N,∀i:ℕ,i<2^n → Located n i x → heightPair n i^2≤(2^N)^2+3*2^n:=by
  intro n late
  induction n,late using Nat.le_induction with
  | base=>
    intro i fit _
    have H:heightPair N i≤2^N:=global_cap fit
    exact (Nat.pow_le_pow_left H 2).trans (Nat.le_add_right _ _)
  | succ n hn ih=>
    intro i fit loc
    have F:i/2<2^n:=by rw [pow_succ] at fit;omega
    have A:=area n hn (i/2) F (MinkowskiSeparation.CenterGrowth.located_parent loc)
    have B:=ih (i/2) F (MinkowskiSeparation.CenterGrowth.located_parent loc)
    have S:=MinkowskiSeparation.CenterGrowth.height_child n i
    rw [pow_succ (2:ℕ) n]
    omega

theorem reverse_local_all_slopes {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧
      ∀ε:ℝ,0<ε → ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(36+ε)*|t-x|:=by
  obtain ⟨N,i,w⟩:=integer_row_adjacent.mp rev
  obtain ⟨x,seed,fx,cap⟩:=reverse_path_area hf w
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  have unit_:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have acc (n:ℕ) (late:N≤n) (j:ℕ) (l:Located n j x):areaPair n j<2^n:=by
    have A:=cap n late
    rw [located_index hf half fx l] at A
    exact A
  have off:x∉bracket N:=by
    intro hit
    have A:=acc (16+N) (by omega) _ (mem_cell.mp hit)
    have L:=Bisection.product_large N
    rw [(shape N).1] at L
    exact (not_lt_of_ge L) A
  refine ⟨x,seed,fx,⟨N,off⟩,?_⟩
  intro ε ep
  obtain ⟨k,large⟩:=pow_unbounded_of_one_lt (((2:ℝ)^N)^2/(ε/12)) (by norm_num : (1:ℝ)<2)
  let K:=N+k
  have height (n:ℕ) (late:K<n) (j:ℕ) (fit:j<2^n) (l:Located n j (f x)):(heightPair n j:ℝ)^2≤(3+ε/12)*2^n:=by
    rw [fx] at l
    have late':N≤n:=by dsimp [K] at late;omega
    have B:=tail_height N (fun m hm u _ lu=>(acc m hm u lu).le) n late' j fit l
    have R:(heightPair n j:ℝ)^2≤((2:ℝ)^N)^2+3*2^n:=by exact_mod_cast B
    have G:=large.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k≤n by dsimp [K] at late;omega))
    have H:=(div_lt_iff₀ (by positivity : 0<ε/12)).mp G
    nlinarith only [R,H]
  obtain ⟨δ,dp,H⟩:=(Metric.continuousWithinAt_iff.mp (hf.1 x unit_)) (3/(2:ℝ)^K) (by positivity)
  refine ⟨δ,dp,?_⟩
  intro t ht near_
  have d:=H ht (by simpa only [Real.dist_eq] using near_)
  have h:=near_pointwise_secant hf unit_ ht (by positivity : 0<3+ε/12) K height (by simpa only [Real.dist_eq] using d)
  rwa [fx,show 12*(3+ε/12)=36+ε by ring] at h
theorem reverse_local_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow) {ε:ℝ} (ep:0<ε):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧
      ∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤(36+ε)*|t-x|:=by
  obtain ⟨x,S,F,U,cap⟩:=reverse_local_all_slopes hf rev
  exact ⟨x,S,F,U,cap ε ep⟩
#print axioms reverse_local_all_slopes
#print axioms reverse_local_witness
end MinkowskiSeparation.CenterGrowth

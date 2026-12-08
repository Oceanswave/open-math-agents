import Base32FiveCriterion
import DescendingFixedPoint
import RareWordCrossings
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MinkowskiSeparation.MixedGrowth.Chords MinkowskiSeparation OMA.S_oeis_a048820 Set

theorem prefix_area_mono (x:ℝ) (d n:ℕ) (le:d≤n):
    area d (indexAt x d)≤area n (indexAt x n):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
  simpa only [index_truncate] using area_ancestor d k (indexAt x (d+k))

theorem reverse_path_area {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i):
    ∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ ∀ t≥n,area t (indexAt x t)<2^t:=by
  obtain ⟨x,⟨fx,path⟩,_⟩:=descending_fixed hf rev
  have seed: x∈Ioo (5/12:ℝ) (3/7):=(reversed_cell_images hf rev (path 0)).2.1
  refine ⟨x,seed,fx,?_⟩
  intro t ge
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ge
  let j:=descent n i k
  let row:=n+k
  have v:reversedEdge row j:=descent_reversed rev k
  obtain ⟨_,a,b,_⟩:=endpoint_toward hf fx v (path k)
  rw [(mesh_value hf v.1.le).2] at a
  rw [(mesh_value hf v.1).2] at b
  have pos:0<(2:ℝ)^row:=by positivity
  have loc:indexAt x row=j:=by
    apply (Nat.floor_eq_iff (mul_nonneg pos.le (by linarith [seed.1] : (0:ℝ)≤x))).mpr
    obtain ⟨ll,rr⟩:=And.intro ((div_lt_iff₀ pos).mp a) ((lt_div_iff₀ pos).mp b)
    push_cast at rr
    exact ⟨by simpa [mul_comm] using ll.le,by simpa [mul_comm] using rr⟩
  have budget:=reversed_edge_area v
  have p:=positive row j
  change area row (indexAt x row)<_
  rw [loc]
  change (vertex row j).2*(vertex row (j+1)).2<2^row
  dsimp only at budget;omega

theorem reversal_after_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {d h:ℕ} (dh:d≤h)
    (shared:∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → 2^h≤area d (indexAt x d))
    {n i:ℕ} (rev:reversedEdge n i):h<n:=by
  obtain ⟨x,s,fx,late⟩:=reverse_path_area hf rev
  by_contra! early
  exact (not_lt_of_ge ((shared x s fx).trans (prefix_area_mono x d h dh))) (late h early)

def logGain (w:ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | m+1,j=>Nat.log2 (gain w (j%2^w))+logGain w m (j/2^w)

theorem log_gain_bound (w m j:ℕ):2^(logGain w m j)≤area (w*m) j:=by
  induction m generalizing j with
  | zero=>simp only [logGain,pow_zero,Nat.mul_zero];exact Nat.mul_pos (positive _ _) (positive _ _)
  | succ m ih=>
    let i:=j%2^w
    let q:=j/2^w
    have rem:i < 2^w:=Nat.mod_lt _ (Nat.two_pow_pos w)
    have step:=gain_le w i (den (w*m) q) (den (w*m) (q+1))
    change (gain w i)*area (w*m) q≤((mat w i).act (ds (w*m) q)).1*((mat w i).act (ds (w*m) q)).2 at step
    rw [←at_block w (w*m) q i rem,show 2^w*q+i=j from Nat.div_add_mod ..] at step
    have g:0<gain w i:=by simp [gain]
    change 2^(Nat.log2 (gain w i)+logGain w m q)≤_
    rw [pow_add,Nat.mul_succ]
    exact (Nat.mul_le_mul (Nat.log2_self_le g.ne') (ih q)).trans step

#print axioms reverse_path_area
#print axioms reversal_after_prefix
#print axioms log_gain_bound
end MinkowskiLocalSlopes.Mesh.Blocks.Base32


import TwoPeriodDescent
import BoundedFiveBlock
import RigidityThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem bounded_wide_ratio {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃k:ℕ,T < n+k ∧ n+k ≤ 100000*(n+T+100) ∧ ¬narrowRatio (781/150) (n+k) (descent n i k):=by
  by_contra! stay
  let H:=40*(n+(T+1)+48)
  let P:=12*(n+H+20)
  obtain ⟨h,u,v,late,early,rfl,rfl,ending⟩:=bounded_five_block rev P
  obtain ⟨side,block⟩:∃side:Bool,descent n i (h+5)=fivePack side (descent n i h):=by
    rcases ending with L|R
    · exact ⟨false,by simpa [fivePack,Nat.mul_comm] using L⟩
    · exact ⟨true,by simpa [fivePack,Nat.mul_comm] using R⟩
  let E:=h+5
  have cap:∀k≥T+1,k ≤ E → ∀b:Bool,capped b (descentPair n i k):=by
    intro k low high b;apply capped_of_narrow b
    apply stay k (by omega)
    dsimp [E] at high
    dsimp [P,H] at early
    omega
  have cool:=eventually_no_hot rev (T+1) E cap
  let base:=H+(h-H)%10
  let s:=(h-H)/10
  have eq:base+10*s=h:=by dsimp [base,s];dsimp [P] at late;omega
  have bound:n+base+10 ≤ s+1:=by dsimp [base,s];dsimp [P] at late;omega
  have ge:H ≤ base:=Nat.le_add_right .. 
  have t:T+1 ≤ H:=by dsimp [H];omega
  have result:=plain_prefix base s E side (fun j hj=>cap j (by omega)) (fun j hj=>cool j (ge.trans hj))
    (show base+10*s+5 ≤ E by dsimp [E];omega) (by rwa [eq])
  have act:reversedEdge ((n+base)+10*s) (repeatedIndex (2^10) (pairedBlock side) (descent n i base) s):=by
    rw [Nat.add_assoc,show (2:ℕ)^10=1024 by decide,←result,eq]
    exact descent_reversed rev h
  have mix:0<pairedBlock side ∧ pairedBlock side+1<(2:ℕ)^10:=by cases side <;> decide
  have limit:=mixed_period_cap mix act
  omega

theorem bounded_endpoint_shape {n i:ℕ} (w:¬narrowRatio (781/150) n i):
    let b:ℝ:=(mesh n i).b
    let d:ℝ:=(mesh n i).d
    b*d ≤ (117150/632461)*(b^2+d^2):=by
  let b:ℝ:=(mesh n i).b
  let d:ℝ:=(mesh n i).d
  have bp:0<b:=by dsimp [b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp [d];exact_mod_cast positive n (i+1)
  change ¬(b<(781/150)*d ∧ d<(781/150)*b) at w
  have one {x y:ℝ} (xp:0<x) (wide:(781/150)*x≤y):x*y≤(117150/632461)*(x^2+y^2):=by
    have h:=ratio_bound (t:=(781/150:ℝ)) xp.le (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤781/150)
      (by linarith only [wide] : (781/150)*x≤1*y)
    linarith only [h]
  by_cases l:b<(781/150)*d
  · exact one bp (le_of_not_gt (fun r=>w ⟨l,r⟩))
  · simpa only [mul_comm d b,add_comm (d^2) (b^2)] using one dp (le_of_not_gt l)

theorem bounded_small_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (rev:reversedEdge n i) (T:ℕ):
    ∃k:ℕ,T < n+k ∧ n+k ≤ 100000*(n+T+100) ∧
      ∃j∈({descent n i k,descent n i k+1}:Finset ℕ),
        (vertex (n+k) j).2^2*|f (point (n+k) j)-point (n+k) j|<117150/632461:=by
  obtain ⟨k,late,early,w⟩:=bounded_wide_ratio rev T
  refine ⟨k,late,early,?_⟩
  let m:=n+k
  let j:=descent n i k
  have edge:reversedEdge m j:=descent_reversed rev k
  let L:=|f (point m j)-point m j|
  let R:=|f (point m (j+1))-point m (j+1)|
  have sum_:=reverse_error_sum hf edge
  have room:L+R<1/((vertex m j).2*(vertex m (j+1)).2:ℝ):=by
    dsimp only [L,R];linarith only [sum_,show 0<1/(2:ℝ)^m by positivity]
  have bp:0<((vertex m j).2:ℝ):=by exact_mod_cast positive m j
  have dp:0<((vertex m (j+1)).2:ℝ):=by exact_mod_cast positive m (j+1)
  rcases balanced_endpoint_bound bp dp room (bounded_endpoint_shape w) with a|b
  · exact ⟨j,by simp [j],a⟩
  · exact ⟨j+1,by simp [j],b⟩

#print axioms bounded_wide_ratio
#print axioms bounded_small_displacement
end MinkowskiSeparation.MixedGrowth.Chords


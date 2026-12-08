import HigherContactCharts
import AttractingLiouville
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Filter Bisection
open scoped Topology

theorem flat_to_all_orders {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x) (m:ℕ):
    (fun y:ℝ=>f y-f x) =o[𝓝 x] (fun y:ℝ=>(y-x)^m):=by
  classical
  have win:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf half fx)
  choose next law using fun a:FlatChart f x=>refine_flat_chart hf win fx a
  let c:ℕ→FineChart f x:=Nat.rec (next (Classical.choice (initial_chart hf half fx li))) (fun _ a=>next a.toFlatChart)
  have move (n:ℕ):(c n).q < (c (n+1)).q ∧ ∀ h:ℕ,8*h+10 ≤ (c n).q →
      ∀ y∈Icc (0:ℝ) 1,|y-x| ≤ (c n).width → |f y-x| ≤ (1/((c (n+1)).q:ℝ))*(c (n+1)).width^h:=by
    have a:=law (c n).toFlatChart
    refine ⟨a.1,fun h size=>a.2 h size ?_⟩
    have qpos:0 < ((c n).q:ℝ):=by exact_mod_cast (c n).pp.trans (c n).pq
    apply (c n).fine.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith only [pow_pos qpos 4]
  have grow (n:ℕ):n≤(c n).q:=by
    induction n with
    | zero=>omega
    | succ n ih=>have z:=(move n).1;omega
  have thin (n:ℕ):(c n).width≤1/((c n).q:ℝ):=by
    have qp:0<((c n).q:ℝ):=by exact_mod_cast (c n).pp.trans (c n).pq
    have q1:1≤((c n).q:ℝ):=by exact_mod_cast (c n).pp.trans (c n).pq
    apply one_div_le_one_div_of_le qp
    simpa only [pow_one] using (pow_le_pow_right₀ q1 (by decide : 1≤4))
  apply Asymptotics.isLittleO_iff.mpr
  intro ε ep
  obtain ⟨B,large⟩:=exists_nat_gt (1/ε)
  let N:=max B (8*m+10)
  let d:=min (c N).width (min x (1-x))
  have dp:0<d:=lt_min (c N).width_pos (lt_min half.1 (by linarith [half.2]))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d,dp,?_⟩
  intro y near
  simp only [Real.norm_eq_abs,abs_pow,fx]
  rw [Real.dist_eq] at near
  by_cases eq:y=x
  · subst y;simp only [fx,sub_self,abs_zero];positivity
  have pos:=abs_pos.mpr (sub_ne_zero.mpr eq)
  have hd:d≤x:=(min_le_right ..).trans (min_le_left ..)
  have hu:d≤1-x:=(min_le_right ..).trans (min_le_right ..)
  have unit:y∈Icc (0:ℝ) 1:=⟨by linarith [(abs_lt.mp near).1],by linarith [(abs_lt.mp near).2]⟩
  obtain ⟨M,size⟩:=exists_nat_gt (1/|y-x|)
  have found:∃ k:ℕ,(c (N+k)).width≤|y-x|:=by
    refine ⟨M,(thin _).trans ?_⟩
    have ge:M≤(c (N+M)).q:=(Nat.le_add_left M N).trans (grow _)
    have gt:=size.trans_le (by exact_mod_cast ge : (M:ℝ)≤(c (N+M)).q)
    have qp:0<((c (N+M)).q:ℝ):=by exact_mod_cast (c (N+M)).pp.trans (c (N+M)).pq
    apply (div_le_iff₀ qp).mpr
    linarith only [(div_lt_iff₀ pos).mp gt,mul_comm |y-x| ((c (N+M)).q:ℝ)]
  let k:=Nat.find found
  have kpos:0<k:=by
    by_contra! zero
    have z:k=0:=by omega
    have spec:=Nat.find_spec found
    change (c (N+k)).width≤|y-x| at spec
    rw [z,Nat.add_zero] at spec
    exact (not_le_of_gt (near.trans_le (min_le_left ..))) spec
  let j:=N+(k-1)
  have id_:j+1=N+k:=by dsimp only [j];omega
  have prev:|y-x|≤(c j).width:=le_of_lt (lt_of_not_ge (Nat.find_min found (show k-1<k by omega)))
  have cur:(c (j+1)).width≤|y-x|:=by rw [id_];exact Nat.find_spec found
  have qbig:N≤(c (j+1)).q:=(show N≤j+1 by dsimp only [j];omega).trans (grow _)
  have qpos:0<((c (j+1)).q:ℝ):=by exact_mod_cast (c (j+1)).pp.trans (c (j+1)).pq
  have coef:1/((c (j+1)).q:ℝ)≤ε:=by
    apply (div_le_iff₀ qpos).mpr
    have bn:B≤(c (j+1)).q:=(le_max_left ..).trans qbig
    have z:=large.trans_le (by exact_mod_cast bn : (B:ℝ)≤(c (j+1)).q)
    linarith only [(div_lt_iff₀ ep).mp z,mul_comm ε ((c (j+1)).q:ℝ)]
  have size:8*m+10 ≤ (c j).q:=(le_max_right B (8*m+10)).trans ((show N≤j by dsimp only [j];omega).trans (grow j))
  exact ((move j).2 m size y unit prev).trans (mul_le_mul coef (pow_le_pow_left₀ (c (j+1)).width_pos.le cur m)
    (pow_nonneg (c (j+1)).width_pos.le m) ep.le)

#print axioms flat_to_all_orders
end MinkowskiSeparation.MixedGrowth

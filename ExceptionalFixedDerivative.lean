import ExceptionalDerivativeCharts
import AttractingLiouville
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Filter Bisection
open scoped Topology

theorem derivative_zero_of_liouville {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (li:Liouville x):HasDerivAt f 0 x:=by
  classical
  have win:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf half fx)
  choose next law using fun a:FlatChart f x=>advance_chart hf win fx a
  let c:ℕ→FlatChart f x:=Nat.rec (Classical.choice (initial_chart hf half fx li)) (fun _ a=>next a)
  have law_ (n:ℕ):(c n).q < (c (n+1)).q ∧ ∀ y∈Icc (0:ℝ) 1,|y-x|≤(c n).radius → |f y-x|≤(4/((c (n+1)).q:ℝ))*(c (n+1)).radius:=law (c n)
  have grow (n:ℕ):n≤(c n).q:=by
    induction n with
    | zero=>omega
    | succ n ih=>have z:=(law_ n).1;omega
  have thin (n:ℕ):(c n).radius≤1/((c n).q:ℝ):=by
    have qp:0<((c n).q:ℝ):=by exact_mod_cast (c n).pp.trans (c n).pq
    have q1:1≤((c n).q:ℝ):=by exact_mod_cast (c n).pp.trans (c n).pq
    apply one_div_le_one_div_of_le qp
    have p:=pow_le_pow_right₀ q1 (by decide : 1≤3)
    rw [pow_one] at p
    nlinarith only [p,pow_pos qp 3]
  apply hasDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε ep
  obtain ⟨N,large⟩:=exists_nat_gt (4/ε)
  let d:=min (c N).radius (min x (1-x))
  have dp:0<d:=lt_min (c N).radius_pos (lt_min half.1 (by linarith [half.2]))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨d,dp,?_⟩
  intro y near
  simp only [smul_zero,sub_zero,Real.norm_eq_abs,fx]
  rw [Real.dist_eq] at near
  by_cases eq:y=x
  · subst y;simp [fx]
  have pos:=abs_pos.mpr (sub_ne_zero.mpr eq)
  have hd:d≤x:=(min_le_right ..).trans (min_le_left ..)
  have hu:d≤1-x:=(min_le_right ..).trans (min_le_right ..)
  have unit:y∈Icc (0:ℝ) 1:=⟨by linarith [(abs_lt.mp near).1],by linarith [(abs_lt.mp near).2]⟩
  obtain ⟨M,size⟩:=exists_nat_gt (1/|y-x|)
  have found:∃ k:ℕ,(c (N+k)).radius≤|y-x|:=by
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
    change (c (N+k)).radius≤|y-x| at spec
    rw [z,Nat.add_zero] at spec
    exact (not_le_of_gt (near.trans_le (min_le_left ..))) spec
  let j:=N+(k-1)
  have id_:j+1=N+k:=by dsimp only [j];omega
  have prev:|y-x|≤(c j).radius:=le_of_lt (lt_of_not_ge (Nat.find_min found (show k-1<k by omega)))
  have cur:(c (j+1)).radius≤|y-x|:=by rw [id_];exact Nat.find_spec found
  have qbig:N≤(c (j+1)).q:=(show N≤j+1 by dsimp only [j];omega).trans (grow _)
  have qpos:0<((c (j+1)).q:ℝ):=by exact_mod_cast (c (j+1)).pp.trans (c (j+1)).pq
  have coef:4/((c (j+1)).q:ℝ)≤ε:=by
    apply (div_le_iff₀ qpos).mpr
    have z:=large.trans_le (by exact_mod_cast qbig : (N:ℝ)≤(c (j+1)).q)
    linarith only [(div_lt_iff₀ ep).mp z,mul_comm ε ((c (j+1)).q:ℝ)]
  exact ((law_ j).2 y unit prev).trans (mul_le_mul coef cur (c (j+1)).radius_pos.le ep.le)

#print axioms derivative_zero_of_liouville
end MinkowskiSeparation.MixedGrowth


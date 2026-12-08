import ForbiddenChristoffelTrace
import TraceTestFromLogGap
import BalancedWindowFloor
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump Christoffel Swap Set OMA.S_oeis_a048820
open scoped Classical
noncomputable section

theorem fast_window_legal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀(T t j:ℕ) {α:ℝ} (v:FareyBracket α) (_:Refinement v.a v.m v.b v.n),Irrational α →
      1≤6*α → 6*α≤5 →
      let s:=fun i=>bit x (T+i)
      let L:=v.m+v.n
      let k:=v.a+v.b
      let h:=6*(j+1)
      shortCounts α (zeroPrefix s) L → h+1 < v.contextSpan → h+1≤t → N≤T+t-1 →
      (if v.upperFailure then 2/(4:ℝ)^j < rate k L else 2/(4:ℝ)^j < -rate k L) →
      mechanicalPrefix α (subcounts (zeroPrefix s) t) L:=by
  classical
  obtain ⟨N,ban⟩:=actual_forbidden_swap hf c
  refine ⟨N,?_⟩
  intro T t j α v ref irr low high s L k h legal fit late start gap
  by_contra bad
  let V:=FareyBracket.segment s (t+1) (L-2)
  let C:=matrixWord (V.take h)
  let A:=C.b*C.c
  let E:=wordRoot k L
  obtain ⟨len,_,right_⟩:=v.matching_exteriors irr legal bad fit late
  change (V.take h).length=h at len
  have mat:=reads_matrix right_
  change digitsMatrix s (t+L+1) (V.take h).length=C at mat
  rw [len] at mat
  let law:=ref.invariants
  have big:6<L:=by dsimp [L];have:=law.mp;have:=law.np;omega
  have floor_:=balanced_context_floor big low high legal (t+L+1) h j le_rfl
  rw [mat] at floor_
  have pos:0<2^j:=(by positivity)
  have b:=floor_.2.1
  have c_:=floor_.2.2.1
  have bound:4^j≤A:=by
    change 4^j≤C.b*C.c
    rw [show 4^j=(2^j)*(2^j) by rw [←mul_pow];rfl]
    exact Nat.mul_le_mul b c_
  have ap:0<A:=(by positivity : 0<4^j).trans_le bound
  have compare:2/(A:ℝ)≤2/(4:ℝ)^j:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast bound)
  have test:=ban T t h v irr legal bad fit late start (pos.trans_le b) (pos.trans_le c_)
  let Z:=christoffelTrace k L
  have canon:=forbidden_word_trace v irr legal bad (by have:=law.anum;have:=law.bnum;omega)
    (by have:=law.aban;have:=law.bban;omega) (s t)
  change trN ((matrixWord V).merge (swapWord (s t)))=Z.toNat at canon
  change traceTest A (trN ((matrixWord V).merge (swapWord (s t)))) L (!(s t))=false at test
  rw [canon] at test
  have z4:4≤Z:=law.x4.trans ((max_le_iff.mp law.zmax).1)
  have z4':(4:ℝ)≤Z:=by exact_mod_cast z4
  obtain ⟨e,tr⟩:=perron_trace z4'
  change 3≤E at e
  change (Z:ℝ)=E+1/E at tr
  have eq:(Z.toNat:ℝ)=(Z:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg (show 0≤Z by omega))
  have eig:E^2+1=(Z.toNat:ℝ)*E:=by
    rw [eq,tr];field_simp [show E≠0 by linarith]
  have first:=(v.forbidden_boundary_digits irr legal bad (by omega : 1<v.contextSpan) (by omega)).1
  have yes:traceTest A Z.toNat L (!(s t))=true:=by
    apply traceTest_from_log_gap ap (by omega) (show 1<E by linarith) eig
    change (if !(s t) then 2/(A:ℝ)<rate k L else 2/(A:ℝ)< -rate k L)
    rw [first]
    by_cases side:v.upperFailure <;> simp [side] at gap ⊢ <;> exact compare.trans_lt gap
  rw [yes] at test
  contradiction

#print axioms fast_window_legal
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


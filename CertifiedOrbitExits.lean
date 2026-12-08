import DyadicOrbitLadders
namespace MinkowskiSeparation.MixedGrowth.Chords.Ladders
open Set OMA.S_oeis_a048820 MinkowskiSeparation.Bisection

def atLevel (right:Bool) (n p x:ℕ) (steps:List ℕ):Bool:=
  decide (x*endpointDen n=endpointNum right n*2^p) && accepted right p x steps

theorem at_level_sound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {right:Bool} {n p x:ℕ} {steps:List ℕ}
    (ok:atLevel right n p x steps=true):
    if right then 3/7<(f^[steps.length]) (endpoint right n) else (f^[steps.length]) (endpoint right n)<5/12:=by
  obtain ⟨same,chain⟩:=Bool.and_eq_true_iff.mp ok
  have eq:x*endpointDen n=endpointNum right n*2^p:=of_decide_eq_true same
  have dp:0 < (endpointDen n:ℝ):=by unfold endpointDen;positivity
  have agree:grid p x=endpoint right n:=(div_eq_div_iff (by positivity) dp.ne').mpr (by exact_mod_cast eq)
  have s:=endpoint_seed right n
  have unit:endpoint right n∈Icc (0:ℝ) 1:=⟨by linarith [s.1],by linarith [s.2]⟩
  exact ladder_sound hf chain unit (by rw [agree];cases right <;> exact le_rfl)

theorem earlier_exits {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {d n k v:ℕ} (dn:d≤n)
    (lo:(f^[k]) (endpoint false n)<5/12) (hi:3/7<(f^[v]) (endpoint true n)):
    (f^[k]) (endpoint false d)<5/12 ∧ 3/7<(f^[v]) (endpoint true d):=by
  have sub:bracket n⊆bracket d:=(antitone_nat_of_succ_le (f:=bracket) nested) dn
  rw [bracket_endpoints,bracket_endpoints] at sub
  have L:=(sub (show endpoint false n∈Icc (endpoint false n) (endpoint true n) from ⟨le_rfl,endpoints_order n⟩)).1
  have U:=(sub (show endpoint true n∈Icc (endpoint false n) (endpoint true n) from ⟨endpoints_order n,le_rfl⟩)).2
  have unit (b:Bool) (m:ℕ):endpoint b m∈Icc (0:ℝ) 1:=by
    have s:=endpoint_seed b m
    exact ⟨by linarith [s.1],by linarith [s.2]⟩
  exact ⟨(ordered_iterate hf (unit false d) (unit false n) L k).trans_lt lo,
    hi.trans_le (ordered_iterate hf (unit true n) (unit true d) U v)⟩
#print axioms at_level_sound
#print axioms earlier_exits
end MinkowskiSeparation.MixedGrowth.Chords.Ladders


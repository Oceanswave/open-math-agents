import DescendantProbeFloor
open private MinkowskiSeparation.MixedGrowth.Chords.BirthFan.chart_value from CalibratedBarrierEnvelope
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

private theorem projected_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {t M θ h v u c A F:ℝ}
    (D:θ≤h) (hu:h≤1) (pos:0<v) (unit:v≤1) (up:u∈Icc (0:ℝ) 1)
    (cal:v≤u*(1-v*h+v)) (eval_:f u=F) (fp:0≤F) (mp:0≤M)
    (cap:t≤c) (mass_:M≤A) (gap:c+A*F<v) :
    t+M*f (v/(1-v*θ+v))<v:=by
  have H:v*θ≤v*h:=mul_le_mul_of_nonneg_left D pos.le
  have B:v*h≤v:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu pos.le
  have positive:0<1-v*θ+v:=by linarith only [H,B]
  have U:v/(1-v*θ+v)≤u:=(div_le_iff₀ positive).mpr (cal.trans (mul_le_mul_of_nonneg_left (by linarith only [H]) up.1))
  have E: f (v/(1-v*θ+v))≤F:=eval_ ▸ Orbit.increasing hf ⟨div_nonneg pos.le positive.le,U.trans up.2⟩ up U
  exact (add_le_add cap ((mul_le_mul_of_nonneg_left E mp).trans (mul_le_mul_of_nonneg_right mass_ fp))).trans_lt gap

noncomputable def directedAngle (f:ℝ→ℝ) (n k p q:ℕ):ℝ:=
  (if (p:ℝ)/q<f ((p:ℝ)/q) then (den n (2*k+2):ℝ) else den n (2*k))/(q:ℝ)

theorem nine_of_oriented_mass {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n k p q:ℕ}
    (sz:k<2^n) (center:point (n+1) (2*k+1)=(p:ℝ)/q) (denom:den (n+1) (2*k+1)=q)
    (large:12<q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (hit:(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|≤132/1073)
    (test:(directedAngle f (n+1) k p q≤(1/4) ∧ (q:ℝ)^2/2^(n+1)≤2572814263050/1000000000000) ∨
          (directedAngle f (n+1) k p q≤(1/2) ∧ (q:ℝ)^2/2^(n+1)≤2169849747838/1000000000000) ∨
          (directedAngle f (n+1) k p q≤(3/4) ∧ (q:ℝ)^2/2^(n+1)≤1797531860674/1000000000000) ∨
          (directedAngle f (n+1) k p q≤1 ∧ (q:ℝ)^2/2^(n+1)≤1505850667656/1000000000000)) :
    ∃S:Finset ℝ,S.card=9 ∧ ∀t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t := by
  obtain ⟨room,ld,rd⟩:=birth_neighbors sz denom
  rcases test with T|T|T|T
  · have V:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.chart_value (p:=1891447) (q:=12917001) (n:=48) (j:=4537702221889) hf (by decide) (by decide +kernel)
    norm_num at V
    apply oriented_barrier (v:=(7565788/45993663)) hf room center denom ld rd large win (by norm_num) (by norm_num)
    have B:=projected_test hf T.1 (by norm_num) (v:=(7565788/45993663)) (by norm_num) (by norm_num) (u:=(1891447/12917001)) (by constructor <;> norm_num) (by norm_num) V (by norm_num) (by positivity) hit T.2 (by norm_num)
    simpa only [directedAngle,mul_div_assoc] using B
  · have V:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.chart_value (p:=1614661) (q:=11025596) (n:=47) (j:=2269958407201) hf (by decide) (by decide +kernel)
    norm_num at V
    apply oriented_barrier (v:=(3229322/20436531)) hf room center denom ld rd large win (by norm_num) (by norm_num)
    have B:=projected_test hf T.1 (by norm_num) (v:=(3229322/20436531)) (by norm_num) (by norm_num) (u:=(1614661/11025596)) (by constructor <;> norm_num) (by norm_num) V (by norm_num) (by positivity) hit T.2 (by norm_num)
    simpa only [directedAngle,mul_div_assoc] using B
  · have V:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.chart_value (p:=1614655) (q:=11025554) (n:=47) (j:=2269959488545) hf (by decide) (by decide +kernel)
    norm_num at V
    apply oriented_barrier (v:=(6458620/42487561)) hf room center denom ld rd large win (by norm_num) (by norm_num)
    have B:=projected_test hf T.1 (by norm_num) (v:=(6458620/42487561)) (by norm_num) (by norm_num) (u:=(1614655/11025554)) (by constructor <;> norm_num) (by norm_num) V (by norm_num) (by positivity) hit T.2 (by norm_num)
    simpa only [directedAngle,mul_div_assoc] using B
  · have V:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.chart_value (p:=1568319) (q:=9180239) (n:=46) (j:=2234491372561) hf (by decide) (by decide +kernel)
    norm_num at V
    apply oriented_barrier (v:=(1568319/9180239)) hf room center denom ld rd large win (by norm_num) (by norm_num)
    have B:=projected_test hf T.1 (by norm_num) (v:=(1568319/9180239)) (by norm_num) (by norm_num) (u:=(1568319/9180239)) (by constructor <;> norm_num) (by norm_num) V (by norm_num) (by positivity) hit T.2 (by norm_num)
    simpa only [directedAngle,mul_div_assoc] using B
#print axioms nine_of_oriented_mass
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

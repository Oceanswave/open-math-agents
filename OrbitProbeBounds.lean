import OrientedQuestionChart
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

abbrev angleLo:ℚ:=13971/16384
abbrev angleHi:ℚ:=6993/8192
def probeVector (w:List Bool):SymbolicAncestor:=symPath ⟨1,-1,-1⟩ ⟨0,1,1⟩ w

def passesLower (a d:ℚ) (w:List Bool):Bool:=
  let v:=probeVector w
  decide (0≤a ∧ 0≤v.lo angleLo angleHi ∧
    v.h ≤ v.lo angleLo angleHi*(49/400+121/100*a) ∧ d≤v.j)

theorem advance_lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} (win:inner b h)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {a d:ℚ} (w:List Bool) (check:passesLower a d w=true) (prior:(a:ℝ) ≤ imageCoord b h s x):
    (d:ℝ) ≤ imageCoord b h s (f x):=by
  let v:=probeVector w
  have test:0≤a ∧ 0≤v.lo angleLo angleHi ∧ v.h ≤ v.lo angleLo angleHi*(49/400+121/100*a) ∧ d≤v.j:=of_decide_eq_true check
  obtain ⟨y,uy,pos,det,val⟩:=probe_on_graph hf s win w
  change 0<(v.eval (θ b h s)).u at pos
  change (v.eval _).u*sourceCoord b h s y=(v.h:ℝ) at det
  change imageCoord b h s (f y)=(v.j:ℝ) at val
  have ar:(0:ℝ)≤a:=by exact_mod_cast test.1
  have da:(d:ℝ)≤v.j:=by exact_mod_cast test.2.2.2
  have vl:(0:ℝ)≤v.lo angleLo angleHi:=by exact_mod_cast test.2.1
  have row:(v.h:ℝ) ≤ (v.lo angleLo angleHi:ℝ)*(49/400+121/100*(a:ℝ)):=by
    have T:= (Rat.cast_le (K:=ℝ)).mpr test.2.2.1
    push_cast at T
    exact T
  have lower:=(eval_bounds v (a:=angleLo) (b:=angleHi) (θ:=θ b h s)
    (by simpa only [angleLo,Rat.cast_div,Rat.cast_ofNat] using box.angleLow)
    (by simpa only [angleHi,Rat.cast_div,Rat.cast_ofNat] using box.angleHigh)).1
  have scale:121/100*(a:ℝ) ≤ mass b h*imageCoord b h s x:=
    mul_le_mul box.massLow.le prior ar (by linarith only [box.massLow])
  have realRow:49/400+121/100*(a:ℝ) ≤ sourceCoord b h s x:=by rw [chart_identity];linarith only [box.dispLow,scale]
  have ord:sourceCoord b h s y ≤ sourceCoord b h s x:=by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [det]
    exact row.trans (mul_le_mul lower realRow (by positivity) pos.le)
  exact da.trans (val ▸ chart_increases hf b h s uy unit ord)

def passesUpper (a d:ℚ) (w:List Bool):Bool:=
  let v:=probeVector w
  decide (0≤a ∧ v.hi angleLo angleHi*(1/8+63/50*a) ≤ v.h ∧ v.j≤d)

theorem advance_upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} {s:Bool} (win:inner b h)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {a d:ℚ} (w:List Bool) (check:passesUpper a d w=true) (prior:imageCoord b h s x ≤ (a:ℝ)):
    imageCoord b h s (f x) ≤ (d:ℝ):=by
  let v:=probeVector w
  have test:0≤a ∧ v.hi angleLo angleHi*(1/8+63/50*a) ≤ v.h ∧ v.j≤d:=of_decide_eq_true check
  obtain ⟨y,uy,pos,det,val⟩:=probe_on_graph hf s win w
  change 0<(v.eval (θ b h s)).u at pos
  change (v.eval _).u*sourceCoord b h s y=(v.h:ℝ) at det
  change imageCoord b h s (f y)=(v.j:ℝ) at val
  have ar:(0:ℝ)≤a:=by exact_mod_cast test.1
  have da:(v.j:ℝ)≤d:=by exact_mod_cast test.2.2
  have row:(v.hi angleLo angleHi:ℝ)*(1/8+63/50*(a:ℝ)) ≤ v.h:=by
    have T:=(Rat.cast_le (K:=ℝ)).mpr test.2.1
    push_cast at T
    exact T
  have upper:=(eval_bounds v (a:=angleLo) (b:=angleHi) (θ:=θ b h s)
    (by simpa only [angleLo,Rat.cast_div,Rat.cast_ofNat] using box.angleLow)
    (by simpa only [angleHi,Rat.cast_div,Rat.cast_ofNat] using box.angleHigh)).2
  have masspos:0 ≤ mass b h:=by linarith only [box.massLow]
  have scale:mass b h*imageCoord b h s x ≤ 63/50*(a:ℝ):=
    (mul_le_mul_of_nonneg_left prior masspos).trans (mul_le_mul_of_nonneg_right box.massHigh.le ar)
  have realRow:sourceCoord b h s x ≤ 1/8+63/50*(a:ℝ):=by rw [chart_identity];linarith only [box.dispHigh,scale]
  have ord:sourceCoord b h s x ≤ sourceCoord b h s y:=by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [det]
    exact ((mul_le_mul_of_nonneg_left realRow pos.le).trans (mul_le_mul_of_nonneg_right upper (by positivity))).trans row
  exact (val ▸ chart_increases hf b h s unit uy ord).trans da

#print axioms advance_lower
#print axioms advance_upper
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

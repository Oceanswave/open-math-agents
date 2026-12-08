import FareyLogCorrection
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket MinkowskiSeparation.ReturnGap
noncomputable section

def wordRoot (a:ℤ) (m:ℕ):ℝ:=perron (christoffelTrace a m)
def energy (a:ℤ) (m:ℕ):ℝ:=(wordRoot a m)^2/(2:ℝ)^m

theorem stage_product_growth {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    let A:=wordRoot v.a v.m;let B:=wordRoot v.b v.n;let E:=wordRoot v.numerator v.length
    A*B<E ∧ 0<Real.log (E/(A*B)) ∧ Real.log (E/(A*B))<3/(A*B)^2:=by
  intro A B E
  have law:=ref.invariants
  let X:ℝ:=christoffelTrace v.a v.m
  let Y:ℝ:=christoffelTrace v.b v.n
  let Z:ℝ:=christoffelTrace v.numerator v.length
  have xx:4≤X:=by dsimp only [X];exact_mod_cast law.x4
  have yy:4≤Y:=by dsimp only [Y];exact_mod_cast law.y4
  have gx:X≤Z:=by dsimp only [X,Z,TraceBracket.numerator,TraceBracket.length];exact_mod_cast (max_le_iff.mp law.zmax).1
  have gy:Y≤Z:=by dsimp only [Y,Z,TraceBracket.numerator,TraceBracket.length];exact_mod_cast (max_le_iff.mp law.zmax).2
  have zz:=xx.trans gx
  obtain ⟨a,ax⟩:=perron_trace xx
  obtain ⟨b,by_⟩:=perron_trace yy
  obtain ⟨e,ez⟩:=perron_trace zz
  change X=A+1/A at ax;change Y=B+1/B at by_;change Z=E+1/E at ez
  have fr:X^2+Y^2+Z^2-X*Y*Z=5:=by
    have h:=law.fricke
    unfold FrickeFive at h
    dsimp only [X,Y,Z,TraceBracket.numerator,TraceBracket.length];exact_mod_cast h
  have pp:0<A:=by change 3≤A at a;linarith
  have qq:0<B:=by change 3≤B at b;linarith
  have mx:max A B≤Z:=max_le (by linarith only [ax,gx,one_div_pos.mpr pp]) (by linarith only [by_,gy,one_div_pos.mpr qq])
  rw [ax,by_,ez] at fr
  exact mixed_log_correction a b e (ez ▸ mx) fr

theorem next_energy_sign {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    if v.contracting then energy v.numerator v.length<1 else 1<energy v.numerator v.length:=by
  have h:=ref.invariants
  let Z:=christoffelTrace v.numerator v.length
  let τ:=Z.toNat
  let E:=wordRoot v.numerator v.length
  have z4:4≤Z:=h.x4.trans ((max_le_iff.mp h.zmax).1)
  have cast_:(τ:ℤ)=Z:=Int.toNat_of_nonneg (by omega)
  have eq:(τ:ℝ)=(Z:ℝ):=by exact_mod_cast cast_
  have zreal:4≤(Z:ℝ):=by exact_mod_cast z4
  obtain ⟨e,ez⟩:=perron_trace zreal
  change (Z:ℝ)=E+1/E at ez
  change 3≤E at e
  have pos:0<E:=by linarith only [e]
  have inv:1/E≤1:=(div_le_one pos).mpr (by linarith)
  have epow:E*(1/E)=1:=by field_simp
  have lim:(τ:ℝ)^2≤E^2+3:=by
    rw [eq,ez];nlinarith only [epow,pow_le_pow_left₀ (one_div_pos.mpr pos).le inv 2]
  have strict:E^2<(τ:ℝ)^2:=by
    rw [eq,ez];nlinarith only [epow,sq_nonneg (1/E)]
  have large:6≤v.length:=by dsimp [TraceBracket.length];have:=h.mp;have:=h.np;omega
  have parity:τ%2=1-v.length%2:=by
    have q:=h.zp
    change Z%2=1-((v.m:ℤ)+v.n)%2 at q
    have len:((v.length:ℕ):ℤ)=(v.m:ℤ)+v.n:=by simp [TraceBracket.length]
    rw [←len,←cast_] at q;omega
  rcases trace_gap τ v.length large parity with low|high
  · have cut:v.contracting=true:=decide_eq_true low
    rw [if_pos cut];apply (div_lt_one (by positivity : 0<(2:ℝ)^v.length)).mpr
    exact strict.trans (by exact_mod_cast low)
  · have cut:¬v.contracting=true:=by change ¬decide (τ^2<2^v.length)=true;simp;omega
    rw [if_neg cut];apply (one_lt_div (by positivity : 0<(2:ℝ)^v.length)).mpr
    have up:(2:ℝ)^v.length+8≤(τ:ℝ)^2:=by exact_mod_cast high
    linarith only [lim,up]

#print axioms stage_product_growth
#print axioms next_energy_sign
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy


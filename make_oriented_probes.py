from fractions import Fraction as F
from search_oriented_barriers import search
from pathlib import Path
p=Path(__file__).resolve().parent
c=F(132,1073)
table=[]
for h in [F(1,4),F(1,2),F(3,4),F(1)]:
    (score,a,b,n,j),nodes=search(c,h,F(1,10**12))
    table.append((h,a,b,n,j,(score*10**12)//1))
def rat(x):
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'
src='''import DescendantProbeFloor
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
    (test:'''
theta='directedAngle f (n+1) k p q'
M='(q:ℝ)^2/2^(n+1)'
def condition(row):
    h,a,b,n,j,m=row
    term=f'{M}≤{m}/1000000000000'
    return '('+theta+'≤'+rat(h)+' ∧ '+term+')'
src+=' ∨\n          '.join(map(condition,table))+''') :
    ∃S:Finset ℝ,S.card=9 ∧ ∀t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t := by
  obtain ⟨room,ld,rd⟩:=birth_neighbors sz denom
  rcases test with T|T|T|T
'''
for h,a,b,n,j,m in table:
    u=F(a,b);v=u/(1-(1-h)*u)
    src+=f'''  · have V:=MinkowskiSeparation.MixedGrowth.Chords.BirthFan.chart_value (p:={a}) (q:={b}) (n:={n}) (j:={j}) hf (by decide) (by decide +kernel)
    norm_num at V
    apply oriented_barrier (v:={rat(v)}) hf room center denom ld rd large win (by norm_num) (by norm_num)
    have B:=projected_test hf T.1 (by norm_num) (v:={rat(v)}) (by norm_num) (by norm_num) (u:={rat(u)}) (by constructor <;> norm_num) (by norm_num) V (by norm_num) (by positivity) hit T.2 (by norm_num)
    simpa only [directedAngle,mul_div_assoc] using B
'''
src+='#print axioms nine_of_oriented_mass\nend MinkowskiSeparation.MixedGrowth.Chords.BirthFan\n'
(p/'OrientedProbeAudit.lean').write_text(src)

"""Choose rational Farey probes at the two ends of the permitted angle interval."""
from fractions import Fraction as F
from pathlib import Path
base=Path(__file__).resolve().parent
def choose(y,up,d=14):
    angle=F(6993,8192) if up else F(13971,16384)
    x=(F(1,8)+F(63,50)*y) if up else (F(49,400)+F(121,100)*y)
    left=(1,-1,-1);right=(0,1,1);bits=[]
    choice=None
    for _ in range(d+1):
        v=(left[0]+right[0],left[1]+right[1],F(left[2]+right[2],2))
        lower=v[1]<=x*(v[0]+v[1]*angle)
        if lower!=up:choice=(v,bits[:])
        if lower:left=v
        else:right=v
        bits.append(lower)
    return choice
def path(w):return '['+','.join('true' if i else 'false' for i in w)+']'
def generate():
    out=['import OrbitProbeBounds','import TrappedSeedHull','namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan','open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set','']
    out+=['theorem ordinate_unit {b h:ℕ} (win:inner b h):ordinate b h∈Icc (0:ℝ) 1:=by',
          '  constructor','  · dsimp [ordinate];positivity','  · rw [ordinate,div_le_iff₀ (by positivity)]',
          '    simpa only [one_mul,Nat.cast_pow,Nat.cast_ofNat] using (show (anchor h:ℝ)≤((2^level b:ℕ):ℝ) by exact_mod_cast (inner_fit win).le)','']
    for up,start,count in [(False,'k',6),(True,'0',3)]:
        rows=[];prev=F(0)
        for i in range(count):
            v,w=choose(prev,up)
            rows.append((prev,v[2],path(w)))
            prev=v[2]
        n=(lambda i:f'(k+{i})' if not up and i else ('k' if not up else str(i)))
        target=(lambda i,y:f'imageCoord b h s ((f^[{n(i)}]) (ordinate b h)) ≤ ({y}:ℝ)' if up else f'({y}:ℝ) ≤ imageCoord b h s ((f^[{n(i)}]) (ordinate b h))')
        name='first_three_upper' if up else 'after_six_lower'
        extra='' if up else ' (edge:edgeAt b h s 6) (k:ℕ)'
        out += [f'theorem {name} {{f:ℝ→ℝ}} (hf:IsMinkowskiQuestionMark f) {{b h:ℕ}} {{s:Bool}} (win:inner b h)',
                '    (box:ParameterBox (θ b h s) (z b h s) (mass b h))'+extra+':',
                '    '+' ∧\n    '.join(target(i+1,y) for i,(x,y,w) in enumerate(rows)) +':=by']
        if up:
            out+=['  have t0:'+target(0,0)+':=by','    simp [imageCoord,ordinate,mul_div_cancel₀]']
        else:out+=['  have t0:'+target(0,0)+':=(dyadic_orbit_trapped hf s edge k).1']
        for ii,(a,b,w) in enumerate(rows):
            out+=['  have t'+str(ii+1)+':'+target(ii+1,b)+':=by',
            f'    have z:=advance_{"upper" if up else "lower"} hf win box (unit_iterate hf (ordinate_unit win) {n(ii)}) (a:={a}) (d:={b}) {w} (by decide +kernel) (by simpa using t{ii})',
            f"    rw [←Function.iterate_succ_apply' f {n(ii)} (ordinate b h)] at z\n    simpa only [Rat.cast_div,Rat.cast_ofNat] using z"]
        out+=['  exact ⟨'+','.join(f't{i+1}' for i in range(count))+'⟩',f'#print axioms {name}','']
    body='\n'.join(out)
    fragment=body[body.index('theorem after_six_lower'):body.index('#print axioms after_six_lower')]
    fragment=fragment.replace('theorem after_six_lower','theorem advance_six_from').replace('(edge:edgeAt b h s 6) (k:ℕ)', '(x:ℝ) (unit:x∈Icc (0:ℝ) 1) (start:0 ≤ imageCoord b h s x)')
    fragment=fragment.replace('(ordinate b h)','x').replace('(ordinate_unit win)','unit').replace('(k+','(').replace('(f^[k]) x','(f^[0]) x').replace('unit k','unit 0').replace('(dyadic_orbit_trapped hf s edge k).1','by simpa using start').replace(" f k x", " f 0 x")
    out += [fragment, '#print axioms advance_six_from']
    out+=['end MinkowskiSeparation.MixedGrowth.Chords.BirthFan']
    (base/'OrbitSixSteps.lean').write_text('\n'.join(out)+'\n')
if __name__=='__main__':generate()

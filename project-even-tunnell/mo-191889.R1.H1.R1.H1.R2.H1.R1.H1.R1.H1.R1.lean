import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib
/-! Pass from the normalized plus symbols to a nonzero twisted Abel limit using the primitive Jacobi character and a finite Fourier identity. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let c:=fun (m n:ℕ)=>(W.LFunction n:ℂ)/n*((m:ℂ)/(m+1))^n;
    let Eₙ:=fun b:ℕ=>(⟨0,0,0,-(2*(b:ℚ))^2,0⟩:WeierstrassCurve ℚ);
  let T:=fun (b m:ℕ)=>∑n∈Finset.range ((m+1)^2),(jacobiSym (n:ℤ) b:ℂ)*c m n;
  ∀b:ℕ,0<b → Squarefree b → b%8=1 → (∃L:ℂ,L≠0 ∧ Filter.Tendsto (T b) Filter.atTop (nhds L)) → ∀P:(Eₙ b).toAffine.Point,IsOfFinAddOrder P
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let c:=fun (m n:ℕ)=>(W.LFunction n:ℂ)/n*((m:ℂ)/(m+1))^n;
  let len:=fun m:ℕ=>(m+1)^2;
  ∀w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;Squarefree b → b%8=1 → let P:=fun (m:ℕ) (a:ZMod b)=>∑n∈Finset.range (len m),c m n*ZMod.stdAddChar ((n:ZMod b)*a);
    ∃s:ℂ,s≠0 ∧ ∀a:ZMod b,Filter.Tendsto (fun m=>(P m a+P m (-a))/2) Filter.atTop (nhds (s*((2+w b a.val 0 1 true:ℤ):ℂ)))
def H3 : Prop := ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;Squarefree b → b%8=1 → ∀ (c:ℕ→ℕ→ℂ) (len:ℕ→ℕ) (v:ℕ→ℤ) (s:ℂ),s≠0 → let P:=fun (m:ℕ) (a:ZMod b)=>∑n∈Finset.range (len m),c m n*ZMod.stdAddChar ((n:ZMod b)*a);
    (∀a:ZMod b,Filter.Tendsto (fun m=>(P m a+P m (-a))/2) Filter.atTop (nhds (s*(v a.val:ℂ)))) →
    (List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym (a:ℤ) b*v a) 0≠0 →
    ∃L:ℂ,L≠0 ∧ Filter.Tendsto (fun m=>∑n∈Finset.range (len m),(jacobiSym (n:ℤ) b:ℂ)*c m n) Filter.atTop (nhds L)
theorem main:H1 → H2 → H3 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1:=by
  intro rank periods fourier w law b pos sq res nonzero
  obtain ⟨s,sn,ls⟩:=periods w law b pos sq res
  apply rank b pos sq res
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  let c:=fun (m n:ℕ)=>(W.LFunction n:ℂ)/n*((m:ℂ)/(m+1))^n
  exact fourier b pos sq res c (fun m=>(m+1)^2) (fun a=>2+w b a 0 1 true) s sn ls nonzero
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

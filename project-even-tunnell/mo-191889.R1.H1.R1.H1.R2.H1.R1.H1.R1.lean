import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1
import Mathlib
/-! Separate rank zero for a CM twist from the full elementary classification of its torsion. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1
def H1 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let val_:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ) (b:ℕ)=>(List.range b).foldl
    (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*(2+w b a 0 1 true)) 0;
  let Eₙ:=fun b:ℕ=>(⟨0,0,0,-(2*(b:ℚ))^2,0⟩:WeierstrassCurve ℚ);
  ∀w,law w → ∀b:ℕ,0<b → Squarefree b → b%8=1 → val_ w b≠0 →
    ∀P:(Eₙ b).toAffine.Point,IsOfFinAddOrder P
def H2 : Prop := let Eₙ:=fun b:ℕ=>(⟨0,0,0,-(2*(b:ℚ))^2,0⟩:WeierstrassCurve ℚ);
  ∀b:ℕ,0<b → b%8=1 → (∀P:(Eₙ b).toAffine.Point,IsOfFinAddOrder P) →
    {x:ℚ|∃y:ℚ,y^2=x*(x^2-(2*(b:ℚ))^2)}={-(2*(b:ℚ)),0,2*(b:ℚ)}
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1.H1:=by
  intro analytic algebra w law b pos sf residue value
  rw [algebra b pos residue (analytic w law b pos sf residue value)]
  exact (Set.finite_singleton _).insert _ |>.insert _
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1

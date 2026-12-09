import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-! Normalize the reflected cusp identities by the positive untwisted radial period. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
open Filter Topology
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;∃L:ℝ,0<L ∧ Tendsto (fun m=>∑'n,u m n) atTop (𝓝 (L:ℂ))
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;∀ w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;Squarefree b → b%8=1 → let V:=fun (m:ℕ) (j:ZMod b)=>∑'n,u m n*ZMod.stdAddChar ((n:ZMod b)*j);∀j:ZMod b,Tendsto (fun m=>(V m j+V m (-j))-((2+w b j.val 0 1 true:ℤ):ℂ)*(∑'n,u m n)) atTop (𝓝 0)
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2:=by
  intro h1 h2 w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res
  obtain ⟨L,Lp,A⟩:=h1
  refine ⟨(L:ℂ)/2,div_ne_zero (by exact_mod_cast Lp.ne') (by norm_num),fun j=>?_⟩
  let K:ℂ:=((2+w b j.val 0 1 true:ℤ):ℂ)
  have T:=((h2 w law b pos sq res j).add (A.const_mul K)).div_const 2
  rw [zero_add,show K*(L:ℂ)/2=(L:ℂ)/2*K by ring] at T
  apply T.congr
  intro m
  dsimp only [K]
  ring
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

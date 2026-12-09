import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib
/-! Separate unconditional existence of every rational additive period from its table identity. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
open Filter Topology
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;let V:=fun (m:ℕ) (j:ZMod b)=>∑'n,u m n*ZMod.stdAddChar ((n:ZMod b)*j);∀j:ZMod b,∃L:ℂ,Tendsto (fun m=>V m j) atTop (𝓝 L)
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;∀ w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;Squarefree b → b%8=1 → let V:=fun (m:ℕ) (j:ZMod b)=>∑'n,u m n*ZMod.stdAddChar ((n:ZMod b)*j);∀j:ZMod b,limUnder atTop (fun m=>V m j)+limUnder atTop (fun m=>V m (-j))=((2+w b j.val 0 1 true:ℤ):ℂ)*limUnder atTop (fun m=>∑'n,u m n)
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2:=by
  intro ex ident w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res j
  have A:=fun j:ZMod b=>tendsto_nhds_limUnder (ex b pos j)
  have zero:=ex b pos (0:ZMod b)
  simp only [mul_zero,AddChar.map_zero_eq_one,mul_one] at zero
  have Z:=tendsto_nhds_limUnder zero
  let K:ℂ:=((2+w b j.val 0 1 true:ℤ):ℂ)
  have E:=ident w law b pos sq res j
  have H:=((A j).add (A (-j))).sub (Z.const_mul K)
  rw [E,sub_self] at H
  exact H
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

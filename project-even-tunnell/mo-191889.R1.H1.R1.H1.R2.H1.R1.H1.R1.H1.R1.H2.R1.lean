import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Replace the square cutoff at radius m/(m+1) by full radial series using a polynomial coefficient bound and an absolutely summable uniform tail. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;∃(C:ℝ) (k:ℕ),0≤C ∧ ∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;
  ∀w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;Squarefree b → b%8=1 → let V:=fun (m:ℕ) (j:ZMod b)=>∑'n,u m n*ZMod.stdAddChar ((n:ZMod b)*j);
    ∃s:ℂ,s≠0 ∧ ∀j:ZMod b,Filter.Tendsto (fun m=>(V m j+V m (-j))/2) Filter.atTop (nhds (s*((2+w b j.val 0 1 true:ℤ):ℂ)))
def H3 : Prop := ∀(a:ℕ→ℂ),(∃(C:ℝ) (k:ℕ),0≤C ∧ ∀n:ℕ,0<n → ‖a n‖≤C*(n:ℝ)^k) → ∀(b:ℕ) (pos:0<b),letI:NeZero b:=⟨pos.ne'⟩;
  let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;let V:=fun (m:ℕ) (j:ZMod b)=>∑'n,u m n*ZMod.stdAddChar ((n:ZMod b)*j);let P:=fun (m:ℕ) (j:ZMod b)=>∑n∈Finset.range ((m+1)^2),u m n*ZMod.stdAddChar ((n:ZMod b)*j);
  ∀(j:ZMod b) (z:ℂ),Filter.Tendsto (fun m=>(V m j+V m (-j))/2) Filter.atTop (nhds z) → Filter.Tendsto (fun m=>(P m j+P m (-j))/2) Filter.atTop (nhds z)
theorem main:H1 → H2 → H3 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2:=by
  intro size periods cutoff w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res
  obtain ⟨s,nz,all_⟩:=periods w law b pos sq res
  refine ⟨s,nz,fun j=>?_⟩
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n
  exact cutoff a size b pos j _ (all_ j)
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-! Identify reflected full Abel limits using the ordinary additive periods and isolate their normalization. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open Filter Finset Topology
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;
  ∀(b:ℕ) [NeZero b],let S:=fun (j:ZMod b) (N:ℕ)=>∑n∈Finset.range N,a n*ZMod.stdAddChar ((n:ZMod b)*j);∀j:ZMod b,∃L:ℂ,Tendsto (S j) atTop (𝓝 L)
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;
  ∀w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne'⟩;Squarefree b → b%8=1 → let S:=fun (j:ZMod b) (N:ℕ)=>∑n∈Finset.range N,a n*ZMod.stdAddChar ((n:ZMod b)*j);
    ∃s:ℂ,s≠0 ∧ ∀j:ZMod b,(limUnder atTop (S j)+limUnder atTop (S (-j)))/2=s*((2+w b j.val 0 1 true:ℤ):ℂ)
def H3 : Prop := ∀(u:ℕ→ℂ) (L:ℂ),Tendsto (fun N:ℕ=>∑n∈range N,u n) atTop (𝓝 L) →
  Tendsto (fun m:ℕ=>∑'n,u n*((m:ℂ)/(m+1))^n) atTop (𝓝 L)
theorem main:H1 → H2 → H3 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro ordinary values abel w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res
  obtain ⟨s,nz,table⟩:=values w law b pos sq res
  refine ⟨s,nz,fun j=>?_⟩
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n
  let u:=fun (j:ZMod b) (n:ℕ)=>a n*ZMod.stdAddChar ((n:ZMod b)*j)
  let S:=fun (j:ZMod b) (N:ℕ)=>∑n∈range N,u j n
  have T (k:ZMod b) := abel (u k) _ (tendsto_nhds_limUnder (ordinary b k))
  have H:=((T j).add (T (-j))).div_const 2
  rw [←table j]
  apply H.congr
  intro m
  dsimp only [u,a,W]
  congr 1 <;> congr 1 <;> apply tsum_congr <;> intro n <;> ring
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

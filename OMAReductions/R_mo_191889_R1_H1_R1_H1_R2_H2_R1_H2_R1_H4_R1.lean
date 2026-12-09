import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1
/-! Two bounded prime groups preserve the full finite census. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1
def H1 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let val_:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ) (b:ℕ)=>(List.range b).foldl
    (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*(2+w b a 0 1 true)) 0;
  ∀w,law w → ∀b∈([8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241]:List ℕ),val_ w b≠0
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let val_:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ) (b:ℕ)=>(List.range b).foldl
    (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*(2+w b a 0 1 true)) 0;
  ∀w,law w → ∀b∈([9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ),val_ w b≠0
set_option maxRecDepth 32000 in
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1.H4:=by
  intro h₁ h₂ w law b hb
  have eq:([8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ)=[8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241]++[9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:=by decide +kernel
  rw [eq,List.mem_append] at hb
  exact hb.elim (h₁ w law b) (h₂ w law b)
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1

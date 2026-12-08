import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2
/-! Test both the forward orbit and the forward images of its original interval. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4
open Set OMA.S_oeis_a048820
def H1 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let band:=fun n i:ℕ=>Icc (max (5/12:ℝ) (max ((i:ℝ)/2^n) (((V n i).1:ℝ)/(V n i).2))) (min (3/7:ℝ) (min (((i:ℝ)+1)/2^n) (((V n (i+1)).1:ℝ)/(V n (i+1)).2)));
  ∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀n i:ℕ,ok n i → ∃k:ℕ,¬((f^[k]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈band n i ∧ (((2*i+1:ℕ):ℝ)/2^(n+1))∈(f^[k]) '' (band n i))
def H2 : Prop := let depth:=fun q:ℕ=>Nat.find (show ∃d:ℕ,q≤Nat.fib (d+2) from ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩)
  let age:=fun q:ℕ=>let m:=2*(Nat.log 2 q+1)-depth q;m+2*(Nat.log 2 (m+4)+1)+4
  let sep:=fun x:ℝ=>∀p q:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
    1≤((age q:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|
  let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let band:=fun n i:ℕ=>Icc (max (5/12:ℝ) (max ((i:ℝ)/2^n) (((V n i).1:ℝ)/(V n i).2))) (min (3/7:ℝ) (min (((i:ℝ)+1)/2^n) (((V n (i+1)).1:ℝ)/(V n (i+1)).2)));
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀l∈Ioo (5/12:ℝ) (3/7),∀u∈Ioo (5/12:ℝ) (3/7),
    f l=l → f u=u → sep l → sep u → l<u → ∃n i:ℕ,ok n i ∧ ∀k:ℕ,(f^[k]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈band n i ∧ (((2*i+1:ℕ):ℝ)/2^(n+1))∈(f^[k]) '' (band n i)
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2.H1:=by
  intro escape witness f hf l wl u wu fl fu sl su
  rcases lt_trichotomy l u with lt|eq|gt
  · obtain ⟨n,i,ok,forever⟩:=witness f hf l wl u wu fl fu sl su lt
    obtain ⟨k,out⟩:=escape f hf n i ok
    exact (out (forever k)).elim
  · exact eq
  · obtain ⟨n,i,ok,forever⟩:=witness f hf u wu l wl fu fl su sl gt
    obtain ⟨k,out⟩:=escape f hf n i ok
    exact (out (forever k)).elim
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4

import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4
/-! Certify escape using finite chains of rational Farey vertices and dyadic ordinates. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let test:=fun (up:Bool) (p q a b:ℕ)=>if up then decide (p*b<a*q) else decide (a*q<p*b);
  let run:=fun (up:Bool) (a b:ℕ) (rs:List (ℕ×ℕ))=>rs.foldr (fun g tail (p q:ℕ)=>decide (g.2≤2^g.1) && test up p q (V g.1 g.2).1 (V g.1 g.2).2 && tail g.2 (2^g.1)) (fun p q=>test up p q a b);
  let fail:=fun (n i:ℕ) (rs:List (ℕ×ℕ))=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let h:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    run true l.num.toNat l.den rs p q || run false h.num.toNat h.den rs p q || run false p q rs l.num.toNat l.den || run true p q rs h.num.toNat h.den;
  ∀ n i:ℕ,ok n i → ∃rs:List (ℕ×ℕ),fail n i rs=true
def H2 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let test:=fun (up:Bool) (p q a b:ℕ)=>if up then decide (p*b<a*q) else decide (a*q<p*b);
  let run:=fun (up:Bool) (a b:ℕ) (rs:List (ℕ×ℕ))=>rs.foldr (fun g tail (p q:ℕ)=>decide (g.2≤2^g.1) && test up p q (V g.1 g.2).1 (V g.1 g.2).2 && tail g.2 (2^g.1)) (fun p q=>test up p q a b);
  let fail:=fun (n i:ℕ) (rs:List (ℕ×ℕ))=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let h:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    run true l.num.toNat l.den rs p q || run false h.num.toNat h.den rs p q || run false p q rs l.num.toNat l.den || run true p q rs h.num.toNat h.den;
  let band:=fun n i:ℕ=>Icc (max (5/12:ℝ) (max ((i:ℝ)/2^n) (((V n i).1:ℝ)/(V n i).2))) (min (3/7:ℝ) (min (((i:ℝ)+1)/2^n) (((V n (i+1)).1:ℝ)/(V n (i+1)).2)));
  ∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀n i:ℕ,i<2^n → (∃rs:List (ℕ×ℕ),fail n i rs=true) → ∃k:ℕ,¬((f^[k]) (((2*i+1:ℕ):ℝ)/2^(n+1))∈band n i ∧ (((2*i+1:ℕ):ℝ)/2^(n+1))∈(f^[k]) '' (band n i))
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4.H1:=by
  intro find sound f hf n i candidate
  exact sound f hf n i candidate.1 (find n i candidate)
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1

import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R3
/-! Detect escape of the separating midpoint using the Euclidean algorithm on two local Farey coordinates. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R3_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let law:=fun (G:ℕ→ℕ→ℕ×ℕ)=>∀p q:ℕ,G p q=(if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let t:=G p (q-p);(t.1,t.2+1) else let t:=G (2*p-q) p;(2^t.2+t.1,t.2+1));
  let go:=fun (G:ℕ→ℕ→ℕ×ℕ) (n i:ℕ)=>let M:=2^n;let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2;
    let chk:=fun p q:ℕ=>decide ((a*q≤b*p ∧ p*d≤c*q) ∧ 5*q≤12*p ∧ 7*p≤3*q ∧ i*q≤M*p ∧ M*p≤(i+1)*q);
    Nat.rec (motive:=fun _=>ℕ→ℕ→Bool) chk (fun _ run p q=>chk p q && (let u:=c*q-p*d;let v:=b*p-a*q;
      let h:=G v (u+v);run (i*2^h.2+h.1) (M*2^h.2)));
  ∀G,law G → ∀n i:ℕ,ok n i → ∃k:ℕ,go G n i k (2*i+1) (2^(n+1))=false
def H2 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let band:=fun n i:ℕ=>Icc (max (5/12:ℝ) (max ((i:ℝ)/2^n) (((V n i).1:ℝ)/(V n i).2))) (min (3/7:ℝ) (min (((i:ℝ)+1)/2^n) (((V n (i+1)).1:ℝ)/(V n (i+1)).2)));
  let law:=fun (G:ℕ→ℕ→ℕ×ℕ)=>∀p q:ℕ,G p q=(if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let t:=G p (q-p);(t.1,t.2+1) else let t:=G (2*p-q) p;(2^t.2+t.1,t.2+1));
  let go:=fun (G:ℕ→ℕ→ℕ×ℕ) (n i:ℕ)=>let M:=2^n;let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2;
    let chk:=fun p q:ℕ=>decide ((a*q≤b*p ∧ p*d≤c*q) ∧ 5*q≤12*p ∧ 7*p≤3*q ∧ i*q≤M*p ∧ M*p≤(i+1)*q);
    Nat.rec (motive:=fun _=>ℕ→ℕ→Bool) chk (fun _ run p q=>chk p q && (let u:=c*q-p*d;let v:=b*p-a*q;
      let h:=G v (u+v);run (i*2^h.2+h.1) (M*2^h.2)));
  ∃G,law G ∧ ∀f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀n i:ℕ,i<2^n → ∀k:ℕ,go G n i k (2*i+1) (2^(n+1))=false → ∃j:ℕ,(f^[j]) (((2*i+1:ℕ):ℝ)/2^(n+1))∉band n i
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R3.H1:=by
  rintro finite ⟨G,law,link⟩ f hf n i ok
  obtain ⟨k,hit⟩:=finite G law n i ok
  exact link f hf n i ok.1 k hit
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R3_H1_R1

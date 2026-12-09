import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1
/-! Replace variable-length orbit witnesses with one clipped row of adjacent Farey comparisons. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1
def H1 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let scan:=fun (up:Bool) (h p q a b:ℕ)=>let M:ℕ:=2^h;let X:ℚ:=(p:ℚ)/q;let Y:ℚ:=(a:ℚ)/b;let T:=X*M
    let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2;let l:=if up then Y else X;let u:=if up then X else Y
    let e:=if up then decide (0<X ∧ X < v (⌈T⌉₊-1)) else decide (⌊T⌋₊+1≤M ∧ v (⌊T⌋₊+1)<X)
    let test:=fun j:ℕ=>if up then decide (0<j ∧ (j:ℚ)/M < v (j-1)) else decide (j<M ∧ v (j+1)<(j:ℚ)/M)
    let s:=⌈l*M⌉₊;decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && (decide (u<l) || (e && (List.range' s (⌊u*M⌋₊+1-s)).all test));
  let hit:=fun (n i:ℕ) (h:ℕ)=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let hTop:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    scan true h p q l.num.toNat l.den || scan false h p q hTop.num.toNat hTop.den || scan false h l.num.toNat l.den p q || scan true h hTop.num.toNat hTop.den p q;
  ∀n i:ℕ,ok n i → ∃h:ℕ,hit n i h=true
def H2 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let test:=fun (up:Bool) (p q a b:ℕ)=>if up then decide (p*b<a*q) else decide (a*q<p*b);
  let run:=fun (up:Bool) (a b:ℕ) (rs:List (ℕ×ℕ))=>rs.foldr (fun g tail (p q:ℕ)=>decide (g.2≤2^g.1) && test up p q (V g.1 g.2).1 (V g.1 g.2).2 && tail g.2 (2^g.1)) (fun p q=>test up p q a b);
  let scan:=fun (up:Bool) (h p q a b:ℕ)=>let M:ℕ:=2^h;let X:ℚ:=(p:ℚ)/q;let Y:ℚ:=(a:ℚ)/b;let T:=X*M
    let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2;let l:=if up then Y else X;let u:=if up then X else Y
    let e:=if up then decide (0<X ∧ X < v (⌈T⌉₊-1)) else decide (⌊T⌋₊+1≤M ∧ v (⌊T⌋₊+1)<X)
    let test:=fun j:ℕ=>if up then decide (0<j ∧ (j:ℚ)/M < v (j-1)) else decide (j<M ∧ v (j+1)<(j:ℚ)/M)
    let s:=⌈l*M⌉₊;decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && (decide (u<l) || (e && (List.range' s (⌊u*M⌋₊+1-s)).all test));
  ∀ (up:Bool) (h p q a b:ℕ),scan up h p q a b=true → ∃cs:List (ℕ×ℕ),run up a b cs p q=true
set_option maxHeartbeats 2500000 in
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1.H1:=by
  intro rows sound n i cand
  obtain ⟨h,pass⟩:=rows n i cand
  let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2))
  let l:ℚ:=max (5/12) (max ((i:ℚ)/(2^n:ℕ)) (((V n i).1:ℚ)/(V n i).2))
  let u:ℚ:=min (3/7) (min (((i:ℚ)+1)/(2^n:ℕ)) (((V n (i+1)).1:ℚ)/(V n (i+1)).2))
  simp only [Bool.or_eq_true] at pass ⊢
  rcases pass with (((a|a)|a)|a)
  · obtain ⟨cs,yes⟩:=sound true h (2*i+1) (2*2^n) l.num.toNat l.den a
    exact ⟨cs,Or.inl (Or.inl (Or.inl yes))⟩
  · obtain ⟨cs,yes⟩:=sound false h (2*i+1) (2*2^n) u.num.toNat u.den a
    exact ⟨cs,Or.inl (Or.inl (Or.inr yes))⟩
  · obtain ⟨cs,yes⟩:=sound false h l.num.toNat l.den (2*i+1) (2*2^n) a
    exact ⟨cs,Or.inl (Or.inr yes)⟩
  · obtain ⟨cs,yes⟩:=sound true h u.num.toNat u.den (2*i+1) (2*2^n) a
    exact ⟨cs,Or.inr yes⟩
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1

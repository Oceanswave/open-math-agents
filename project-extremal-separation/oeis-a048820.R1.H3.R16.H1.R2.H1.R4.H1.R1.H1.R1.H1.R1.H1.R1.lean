import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1
/-! A failed split is equivalent to a matching intersection between closed Farey and dyadic cells on each half. Reduce search to the closed cells touching the test segment. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let clear:=fun (h p q a b:ℕ)=>let M:ℕ:=2^h;let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b;let z:=⌈l*M⌉₊-1
  let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2
  decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !(List.range' z (min M (⌊u*M⌋₊+1)-z)).any fun j=>
    decide (max l (max ((j:ℚ)/M) (v j)) ≤ min u (min (((j:ℚ)+1)/M) (v (j+1))));
  let hit:=fun (n i:ℕ) (h:ℕ)=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let hTop:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    clear h l.num.toNat l.den p q || clear h p q hTop.num.toNat hTop.den;
  ∀n i:ℕ,ok n i → 22865466<n+1 → (5*2^(n+1)≤12*(2*i+1) ∧ 7*(2*i+1)≤3*2^(n+1)) → ∃d:ℕ,hit n i (n+(d+1))=true
def H2 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let scan:=fun (up:Bool) (h p q a b:ℕ)=>let M:ℕ:=2^h;let X:ℚ:=(p:ℚ)/q;let Y:ℚ:=(a:ℚ)/b;let T:=X*M
    let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2;let l:=if up then Y else X;let u:=if up then X else Y
    let e:=if up then decide (0<X ∧ X < v (⌈T⌉₊-1)) else decide (⌊T⌋₊+1≤M ∧ v (⌊T⌋₊+1)<X)
    let test:=fun j:ℕ=>if up then decide (0<j ∧ (j:ℚ)/M < v (j-1)) else decide (j<M ∧ v (j+1)<(j:ℚ)/M)
    let s:=⌈l*M⌉₊;decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && (decide (u<l) || (e && (List.range' s (⌊u*M⌋₊+1-s)).all test));
  let clear:=fun (h p q a b:ℕ)=>let M:ℕ:=2^h;let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b;let z:=⌈l*M⌉₊-1
  let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2
  decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !(List.range' z (min M (⌊u*M⌋₊+1)-z)).any fun j=>
    decide (max l (max ((j:ℚ)/M) (v j)) ≤ min u (min (((j:ℚ)+1)/M) (v (j+1))));
  ∀h p q a b:ℕ,clear h p q a b=true → scan true h a b p q=true ∨ scan false h p q a b=true
set_option maxHeartbeats 2500000 in
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1.H1:=by
  intro empty sound n i cand late seed
  obtain ⟨d,H⟩:=empty n i cand late seed
  refine ⟨d,?_⟩
  let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2))
  let h:=n+(d+1)
  let M:=2^n
  let p:=2*i+1
  let q:=2*M
  let L:ℚ:=max (5/12) (max ((i:ℚ)/M) (((V n i).1:ℚ)/(V n i).2))
  let U:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) (((V n (i+1)).1:ℚ)/(V n (i+1)).2))
  simp only [Bool.or_eq_true] at H ⊢
  rcases H with left|right
  · rcases sound h L.num.toNat L.den p q left with a|b
    · exact Or.inl (Or.inl (Or.inl a))
    · exact Or.inl (Or.inr b)
  · rcases sound h p q U.num.toNat U.den right with a|b
    · exact Or.inr a
    · exact Or.inl (Or.inl (Or.inr b))
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1

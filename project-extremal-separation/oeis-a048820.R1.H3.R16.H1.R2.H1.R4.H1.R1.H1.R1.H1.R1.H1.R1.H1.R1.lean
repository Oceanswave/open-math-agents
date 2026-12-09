import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1
/-! Exact first empty cells on both sides of a displaced dyadic vertex give a closed fixed-free interval. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let clear:=fun (h p q a b:ℕ)=>let M:ℕ:=2^h;let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b;let z:=⌈l*M⌉₊-1
  let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2
  decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !(List.range' z (min M (⌊u*M⌋₊+1)-z)).any fun j=>
    decide (max l (max ((j:ℚ)/M) (v j)) ≤ min u (min (((j:ℚ)+1)/M) (v (j+1))));
  let cert:=fun (m i p q a b:ℕ)=>let j:=i+1;let v:=V m j;let D:ℤ:=(2:ℤ)^m*v.1-(j:ℤ)*v.2;let A:=D.natAbs
  let t:=fun w:ℕ=>if w≤2^m/A then (2^m/A-w)/v.2+1 else 0
  let k:=if A≤v.2 then Nat.log 2 (v.2/A)+1 else 0
  let s:=if 0<D then (t (V m i).2,k) else (k,t (V m (i+2)).2)
  let z:ℚ:=(j:ℚ)/2^m
  decide (j<2^m ∧ D≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2));
  let ok:=fun n i:ℕ=>(let a:=(V n i).1;let b:=(V n i).2;let c:=(V n (i+1)).1;let d:=(V n (i+1)).2; let M:=2^n; let j:=2*i+1;
    let p:=a+c;let q:=b+d;let D:=max 12 (Nat.log 2 q+1);let W:=(D+2*(Nat.log 2 (D+4)+1)+8)*q;
    i<M ∧ 5*q<12*p ∧ 7*p<3*q ∧ 2*M*a<j*b ∧ j*d<2*M*c ∧ W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q);
  let both:=fun (n i:ℕ) (test:ℕ→ℕ→ℕ→ℕ→Bool)=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let hTop:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    test l.num.toNat l.den p q || test p q hTop.num.toNat hTop.den;
  ∀n i:ℕ,ok n i → 22865466<n+1 → (5*2^(n+1)≤12*(2*i+1) ∧ 7*(2*i+1)≤3*2^(n+1)) → both n i (cert (n+1) (2*i))=false → ∃d:ℕ,both n i (clear (n+(d+1)))=true
def H2 : Prop := let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2));
  let clear:=fun (h p q a b:ℕ)=>let M:ℕ:=2^h;let l:ℚ:=(p:ℚ)/q;let u:ℚ:=(a:ℚ)/b;let z:=⌈l*M⌉₊-1
  let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2
  decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && !(List.range' z (min M (⌊u*M⌋₊+1)-z)).any fun j=>
    decide (max l (max ((j:ℚ)/M) (v j)) ≤ min u (min (((j:ℚ)+1)/M) (v (j+1))));
  let cert:=fun (m i p q a b:ℕ)=>let j:=i+1;let v:=V m j;let D:ℤ:=(2:ℤ)^m*v.1-(j:ℤ)*v.2;let A:=D.natAbs
  let t:=fun w:ℕ=>if w≤2^m/A then (2^m/A-w)/v.2+1 else 0
  let k:=if A≤v.2 then Nat.log 2 (v.2/A)+1 else 0
  let s:=if 0<D then (t (V m i).2,k) else (k,t (V m (i+2)).2)
  let z:ℚ:=(j:ℚ)/2^m
  decide (j<2^m ∧ D≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2));
  ∀m i p q a b base:ℕ,cert m i p q a b=true → ∃d:ℕ,clear (base+(d+1)) p q a b=true
set_option maxHeartbeats 3000000 in
theorem main:H1 → H2 → OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1.H1:=by
  intro rest sound n i ok late seed
  let V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2))
  let both:=fun (n i:ℕ) (test:ℕ→ℕ→ℕ→ℕ→Bool)=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let hTop:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    test l.num.toNat l.den p q || test p q hTop.num.toNat hTop.den
  let cert:=fun (m i p q a b:ℕ)=>let j:=i+1;let v:=V m j;let D:ℤ:=(2:ℤ)^m*v.1-(j:ℤ)*v.2;let A:=D.natAbs
  let t:=fun w:ℕ=>if w≤2^m/A then (2^m/A-w)/v.2+1 else 0
  let k:=if A≤v.2 then Nat.log 2 (v.2/A)+1 else 0
  let s:=if 0<D then (t (V m i).2,k) else (k,t (V m (i+2)).2)
  let z:ℚ:=(j:ℚ)/2^m
  decide (j<2^m ∧ D≠0 ∧ 0<q ∧ 0<b ∧ p≤q ∧ a≤b ∧
    z-1/2^(m+s.1)≤(p:ℚ)/q ∧ (a:ℚ)/b≤z+1/2^(m+s.2))
  by_cases yes:both n i (cert (n+1) (2*i))=true
  · change (_ || _)=true at yes
    rcases Bool.or_eq_true_iff.mp yes with left|right
    · obtain ⟨d,win⟩:=sound (n+1) (2*i) _ _ _ _ n left
      exact ⟨d,Bool.or_eq_true_iff.mpr (Or.inl win)⟩
    · obtain ⟨d,win⟩:=sound (n+1) (2*i) _ _ _ _ n right
      exact ⟨d,Bool.or_eq_true_iff.mpr (Or.inr win)⟩
  · exact rest n i ok late seed (Bool.eq_false_iff.mpr yes)
end OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

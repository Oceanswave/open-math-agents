import OMAReductions.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1
namespace RelativeSweepSeed
private def V:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ f i=>if i%2=0 then f (i/2) else ((f (i/2)).1+(f (i/2+1)).1,(f (i/2)).2+(f (i/2+1)).2))
private def scan:=fun (up:Bool) (h p q a b:ℕ)=>let M:ℕ:=2^h;let X:ℚ:=(p:ℚ)/q;let Y:ℚ:=(a:ℚ)/b;let T:=X*M
    let v:=fun j:ℕ=>((V h j).1:ℚ)/(V h j).2;let l:=if up then Y else X;let u:=if up then X else Y
    let e:=if up then decide (0<X ∧ X < v (⌈T⌉₊-1)) else decide (⌊T⌋₊+1≤M ∧ v (⌊T⌋₊+1)<X)
    let test:=fun j:ℕ=>if up then decide (0<j ∧ (j:ℚ)/M < v (j-1)) else decide (j<M ∧ v (j+1)<(j:ℚ)/M)
    let s:=⌈l*M⌉₊;decide (0<q ∧ 0<b ∧ p≤q ∧ a≤b) && (decide (u<l) || (e && (List.range' s (⌊u*M⌋₊+1-s)).all test))
private def hit:=fun (n i:ℕ) (h:ℕ)=>let u:=V n i;let v:=V n (i+1);let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
    let l:ℚ:=max (5/12) (max ((i:ℚ)/M) ((u.1:ℚ)/u.2));let hTop:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) ((v.1:ℚ)/v.2))
    scan true h p q l.num.toNat l.den || scan false h p q hTop.num.toNat hTop.den || scan false h l.num.toNat l.den p q || scan true h hTop.num.toNat hTop.den p q

private def validPair (p:ℕ×ℕ):Prop:=0<p.2 ∧ p.1≤p.2
private theorem Vvalid (n i:ℕ):validPair (V n i):=by
  induction n generalizing i with
  | zero=>by_cases z:i=0 <;> simp [V,validPair,z]
  | succ n ih=>
    change validPair (if i%2=0 then V n (i/2) else
      ((V n (i/2)).1+(V n (i/2+1)).1,(V n (i/2)).2+(V n (i/2+1)).2))
    split
    · exact ih (i/2)
    · exact ⟨add_pos (ih (i/2)).1 (ih (i/2+1)).1,Nat.add_le_add (ih _).2 (ih _).2⟩

private theorem asCode {x:ℚ} (xn:0≤x) (xu:x≤1):x.num.toNat≤x.den ∧ (x.num.toNat:ℚ)/x.den=x:=by
  have N:((x.num.toNat:ℕ):ℚ)=(x.num:ℚ):=by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr xn)
  have e:((x.num.toNat:ℕ):ℚ)/x.den=x:=by rw [N];exact Rat.num_div_den x
  refine ⟨?_,e⟩
  rw [←e] at xu
  exact_mod_cast (div_le_one (by exact_mod_cast x.den_pos : 0<(x.den:ℚ))).mp xu

private theorem done (up:Bool) (h p q a b:ℕ) (valid:0<q ∧ 0<b ∧ p≤q ∧ a≤b)
    (yes:if up then (p:ℚ)/q<(a:ℚ)/b else (a:ℚ)/b<(p:ℚ)/q):scan up h p q a b=true:=by
  cases up <;> simp only [Bool.false_eq_true,if_false,if_true] at yes ⊢ <;> simp [scan,valid,yes]

theorem outside (n i:ℕ) (fit:i<2^n)
    (out:¬(5*2^(n+1)≤12*(2*i+1) ∧ 7*(2*i+1)≤3*2^(n+1))):hit n i 0=true:=by
  let M:ℕ:=2^n;let p:=2*i+1;let q:=2*M
  have mp:0<M:=Nat.two_pow_pos n
  have qp:0<q:=by dsimp [q];omega
  have pf:p≤q:=by change 2*i+1≤2*2^n;omega
  let L:ℚ:=max (5/12) (max ((i:ℚ)/M) (((V n i).1:ℚ)/(V n i).2))
  let U:ℚ:=min (3/7) (min (((i:ℚ)+1)/M) (((V n (i+1)).1:ℚ)/(V n (i+1)).2))
  have Vle (j:ℕ):((V n j).1:ℚ)/(V n j).2≤1:=(div_le_one (by exact_mod_cast (Vvalid n j).1)).mpr (by exact_mod_cast (Vvalid n j).2)
  have Lpos:0≤L:=(by norm_num : (0:ℚ)≤5/12).trans (le_max_left ..)
  have Lu:L≤1:=max_le (by norm_num) (max_le ((div_le_one (by exact_mod_cast mp)).mpr (by exact_mod_cast fit.le)) (Vle i))
  have Upos:0≤U:=le_min (by norm_num) (le_min (by positivity) (by positivity))
  have Uu:U≤1:=(min_le_left ..).trans (by norm_num : (3/7:ℚ)≤1)
  obtain ⟨lf,lv⟩:=asCode Lpos Lu
  obtain ⟨uf,uv⟩:=asCode Upos Uu
  change (scan true 0 p q L.num.toNat L.den || scan false 0 p q U.num.toNat U.den || _ || _)=true
  simp only [Bool.or_eq_true]
  have qe:2^(n+1)=q:=by dsimp [q,M];rw [pow_succ,mul_comm]
  rw [qe] at out
  change ¬(5*q≤12*p ∧ 7*p≤3*q) at out
  push Not at out
  have Q:0<(q:ℚ):=by exact_mod_cast qp
  by_cases low:12*p<5*q
  · have lt:(p:ℚ)/q<5/12:=(div_lt_div_iff₀ Q (by norm_num)).mpr (by exact_mod_cast (show p*12<5*q by omega))
    exact Or.inl (Or.inl (Or.inl (done true 0 p q _ _ ⟨qp,L.den_pos,pf,lf⟩ (by simpa only [if_true,lv] using lt.trans_le (le_max_left (5/12:ℚ) _)))))
  · have gt:3*q<7*p:=by grind
    have lt:(3/7:ℚ)<p/q:=(div_lt_div_iff₀ (by norm_num) Q).mpr (by exact_mod_cast (show 3*q<p*7 by omega))
    exact Or.inl (Or.inl (Or.inr (done false 0 p q _ _ ⟨qp,U.den_pos,pf,uf⟩ (by simpa only [Bool.false_eq_true,if_false,uv] using (min_le_left (3/7:ℚ) _).trans_lt lt))))
end RelativeSweepSeed

theorem OMA.solution:OMA.R_oeis_a048820_R1_H3_R16_H1_R2_H1_R4_H1_R1_H1_R1_H1_R1.H4:=by
  intro n i ok out
  exact RelativeSweepSeed.outside n i ok.1 out

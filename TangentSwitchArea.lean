import TangentMeshWindow
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem odd_left_floor {x:ℝ} (xp:0≤x) (xu:x < 1) {n:ℕ}
    (h:negativeWindow x (n+1)) (odd:bit x n=true):
    2^(n+1) < 2*(pair (bit x) n).1*(pair (bit x) (n+1)).1:=by
  let k:=address x n
  let m:=n+1
  have eq:address x m=2*k+1:=by simp [m,k,address_succ xp n,odd]
  obtain ⟨_,sz,L,_,R⟩:=h
  rw [eq] at sz L R
  change 2*k+1+2≤2^m at sz
  have sub:2*k+1-1=2*k:=by omega
  rw [sub] at L
  have P:0 < (2:ℝ)^m:=by positivity
  have W:=width m (2*k) (by omega)
  let b:=den m (2*k)
  let d:=den m (2*k+1)
  change _=1/((b:ℝ)*d) at W
  have bd:0 < (b:ℝ)*d:=mul_pos (by exact_mod_cast positive m (2*k)) (by exact_mod_cast positive m (2*k+1))
  have step:(2:ℝ)^m*(point m (2*k+1)-point m (2*k)) < 2:=by
    change _ ≤ (2:ℝ)^m*_ at L
    change (2:ℝ)^m*_ < _ at R
    push_cast at L R
    linarith only [L,R]
  rw [W,←div_eq_mul_one_div] at step
  have gap:2^m < 2*b*d:=by
    have r: (2:ℝ)^m < 2*(b*d):=(div_lt_iff₀ bd).mp step
    exact_mod_cast (by linarith only [r] : (2:ℝ)^m < 2*b*d)
  rw [pair_address xp xu,pair_address xp xu,eq]
  change 2^m < 2*den n k*den m (2*k+1)
  have agree:b=den n k:=Fourfold.den_even n k
  simpa only [←agree] using gap

theorem zero_one_upper {x:ℝ} (xp:0≤x) (xu:x < 1) {n:ℕ}
    (h:negativeWindow x (n+2)) (zero:bit x n=false) (one:bit x (n+1)=true):
    2*((pair (bit x) (n+2)).2)^2 < 3*2^(n+2):=by
  let m:=n+2
  let k:=address x n
  let i:=4*k+1
  have idx:address x m=i:=by
    dsimp only [m,i,k]
    rw [address_succ xp (n+1),address_succ xp n,zero,one]
    simp;omega
  obtain ⟨_,sz,_,R,L⟩:=h
  rw [idx] at sz R L
  change i+2≤2^m at sz
  let b:=den m i
  let d:=den m (i+1)
  let e:=den m (i+2)
  let A:=den n k
  let B:=den n (k+1)
  have v1:b=2*A+B:=by
    dsimp only [b,m,i,A,B]
    rw [show 4*k+1=2*(2*k)+1 by omega,Fourfold.den_mid,Fourfold.den_even,Fourfold.den_mid];omega
  have v2:d=A+B:=by
    dsimp only [d,m,i,A,B]
    rw [show 4*k+1+1=2*(2*k+1) by omega,Fourfold.den_even,Fourfold.den_mid]
  have v3:e=A+2*B:=by
    dsimp only [e,m,i,A,B]
    rw [show 4*k+1+2=2*(2*k+1)+1 by omega,Fourfold.den_mid,Fourfold.den_mid,
      show 2*k+1+1=2*(k+1) by omega,Fourfold.den_even];omega
  have bp:0 < (b:ℝ):=by exact_mod_cast positive m i
  have dp:0 < (d:ℝ):=by exact_mod_cast positive m (i+1)
  have ep:0 < (e:ℝ):=by exact_mod_cast positive m (i+2)
  have W:=width m i (by omega)
  have V:=width m (i+1) (by omega)
  change _=1/((b:ℝ)*d) at W
  change point m (i+2)-point m (i+1)=1/((d:ℝ)*e) at V
  have both:(b:ℝ)+e=3*d:=by exact_mod_cast (by omega : b+e=3*d)
  have gap:point m (i+2)-point m i=3/((b:ℝ)*e):=by
    have ar:1/((b:ℝ)*d)+1/((d:ℝ)*e)=3/(b*e):=by field_simp;nlinarith only [both]
    linarith only [W,V,ar]
  have cross:1 < (2:ℝ)^m*(point m (i+2)-point m i):=by
    change _ ≤ (2:ℝ)^m*_ at R
    change (2:ℝ)^m*_ < _ at L
    push_cast at R
    linarith only [R,L]
  rw [gap,mul_div_assoc'] at cross
  have bound:b*e < 3*2^m:=by
    have ge:=(lt_div_iff₀ (mul_pos bp ep)).mp cross
    exact_mod_cast (by linarith only [ge] : (b:ℝ)*e < 3*2^m)
  rw [pair_address xp xu,idx]
  change 2*d^2 < 3*2^m
  exact (show 2*d^2≤b*e by rw [v1,v2,v3];nlinarith only [Nat.zero_le (A*B)]).trans_lt bound

#print axioms odd_left_floor
#print axioms zero_one_upper
end MinkowskiSeparation.MixedGrowth


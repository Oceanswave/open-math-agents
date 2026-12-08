import RationalAttraction
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

theorem reduced_birth {p q:ℕ} (pp:0<p) (pq:p<q) (cop:p.Coprime q):
    ∃ n j:ℕ,j<2^n ∧ point (n+1) (2*j+1)=(p:ℝ)/q ∧ den (n+1) (2*j+1)=q:=by
  obtain ⟨n,j,z,sz,zp,nu,de⟩:=rational_birth pp pq
  have dv:z∣Nat.gcd p q:=Nat.dvd_gcd (nu ▸ dvd_mul_left ..) (de ▸ dvd_mul_left ..)
  rw [cop.gcd_eq_one] at dv
  have zz:z=1:=Nat.dvd_one.mp dv
  rw [zz,mul_one] at nu de
  refine ⟨n,j,sz,?_,?_⟩
  · rw [point,odd_vertex,nu,de];rfl
  · rw [den_mid,de];rfl

theorem birth_neighbors {n j q:ℕ} (sz:j<2^n) (center:den (n+1) (2*j+1)=q):
    let N:=n+1;let i:=2*j
    i+2≤2^N ∧ den N i≤q ∧ den N (i+2)≤q:=by
  rw [den_mid] at center
  dsimp only
  rw [den_even,show 2*j+2=2*(j+1) by omega,den_even,pow_succ]
  omega

/-- A close point on the left of a rational center lies beyond the preceding mediant. -/
theorem left_window {n i q:ℕ} {x:ℝ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(q+1))):
    point n (i+1)-1/(q:ℝ)≤point n i ∧ point n i<point (n+1) (2*i+1) ∧
      point (n+1) (2*i+1)<x:=by
  have qn:0<q:=center ▸ positive n (i+1)
  have qr:0<(q:ℝ):=by exact_mod_cast qn
  let b:=den n i
  have bp:0<b:=positive n i
  have br:0<(b:ℝ):=by exact_mod_cast bp
  have w:=width n i (by omega)
  have wR:=width (n+1) (2*i+1) (by rw [pow_succ];omega)
  have wL:=width (n+1) (2*i) (by rw [pow_succ];omega)
  change point n (i+1)-point n i=1/((b:ℝ)*den n (i+1)) at w
  change point (n+1) (2*i+1+1)-point (n+1) (2*i+1)=1/((den (n+1) (2*i+1):ℝ)*den (n+1) (2*i+1+1)) at wR
  have even (k:ℕ):point (n+1) (2*k)=point n k:=by unfold point;rw [even_vertex]
  rw [show 2*i+1+1=2*(i+1) by omega,even,den_even,den_mid,center] at wR
  rw [even] at wL
  have leftPositive:0<point (n+1) (2*i+1)-point n i:=by
    rw [wL];exact one_div_pos.mpr (mul_pos (by exact_mod_cast positive (n+1) (2*i)) (by exact_mod_cast positive (n+1) (2*i+1)))
  have b1:(1:ℝ)≤b:=by exact_mod_cast bp
  have cap:1/((b:ℝ)*q)≤1/q:=one_div_le_one_div_of_le qr (by nlinarith only [mul_le_mul_of_nonneg_right b1 qr.le])
  rw [center] at w
  have d:den n i+q≤q*(q+1):=by nlinarith only [ld,Nat.mul_le_mul_left q (show 1≤q from qn)]
  have broad:1/((q:ℝ)^2*(q+1)) ≤ 1/(((den n i+q:ℕ):ℝ)*q):=by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (by nlinarith only [Nat.mul_le_mul_right q d] : (den n i+q)*q≤q^2*(q+1))
  refine ⟨by linarith only [cap,w],sub_pos.mp leftPositive,?_⟩
  linarith only [(abs_lt.mp close).1,wR,broad]

#print axioms reduced_birth
#print axioms left_window
end MinkowskiSeparation.MixedGrowth


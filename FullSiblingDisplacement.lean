import BirthEndpointSecants
open private MinkowskiSeparation.MixedGrowth.recover_point from EndpointDisplacementLaw
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem full_sibling_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ}
    (fit:i+2≤2^n) (ld:den n i ≤ den n (i+1)) (rd:den n (i+2) ≤ den n (i+1))
    (x:ℝ) (near:(den n (i+1):ℝ)^2*|x-point n (i+1)| *
      (if point n (i+1)≤x then (den n (i+2):ℝ) else (den n i:ℝ))≤den n (i+1)) :
    let q:ℝ:=den n (i+1)
    let t:=q^2*|x-point n (i+1)|
    let neighbor:ℝ:=if point n (i+1)≤x then den n (i+2) else den n i
    (2:ℝ)^n*|f x-f (point n (i+1))|=f (t/(1-t*neighbor/q+t)) := by
  let q:ℝ:=den n (i+1)
  let p:ℝ:=(vertex n (i+1)).1
  let t:=q^2*|x-point n (i+1)|
  have qp:0<q:=by dsimp only [q,den];exact_mod_cast positive n (i+1)
  have x0:point n (i+1)=p/q:=rfl
  have tp:0≤t:=mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have S:0<(2:ℝ)^n:=by positivity
  have mid:(2:ℝ)^n*f (point n (i+1))=(i+1:ℕ):=by
    rw [(mesh_value hf (by omega : i+1≤2^n)).2]
    field_simp
  by_cases dir:point n (i+1) ≤ x
  · let d:ℝ:=den n (i+2)
    let a:ℝ:=(vertex n (i+2)).1
    let u:=1-t*d/q
    have prod:t*d≤q:=by simpa only [if_pos dir] using near
    have U:0≤u:=sub_nonneg.mpr ((div_le_one qp).mpr prod)
    have dq:d≤q:=by dsimp only [d,q];exact_mod_cast rd
    have H:0<u+t:=by
      have L:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
      dsimp only [u];linarith only [L]
    have args:t/(u+t)∈Icc (0:ℝ) 1:=⟨div_nonneg tp H.le,(div_le_one H).mpr (by linarith only [U])⟩
    have norm:0≤f (t/(u+t)):=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) args args.1
    have D:q*a-p*d=1:=by
      have e:=oriented n (i+1) (by omega)
      change (den n (i+1):ℝ)*(↑(vertex n (i+2)).1)-↑(vertex n (i+1)).1*↑(den n (i+2))=1
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show _ from e.trans (Nat.add_comm _ _)))
    have back:Chart.frac (mesh n (i+1)) u t=x:=by
      change (p*(1-t*d/q)+a*t)/(q*(1-t*d/q)+d*t)=x
      rw [MinkowskiSeparation.MixedGrowth.recover_point _ _ _ _ _ qp,D,mul_one]
      dsimp only [t];rw [abs_of_nonneg (sub_nonneg.mpr dir),x0];field_simp;ring
    have C:=Chart.mesh_conjugacy n (i+1) (by omega) f hf u t U tp H
    change (2^n:ℕ)*f (Chart.frac (mesh n (i+1)) u t)=((i+1:ℕ):ℝ)+f (t/(u+t)) at C
    rw [back,Nat.cast_pow,Nat.cast_ofNat] at C
    have v:f (point n (i+1))≤f x:=(le_of_mul_le_mul_left (by linarith only [C,mid,norm]) S)
    dsimp only;rw [if_pos dir,abs_of_nonneg (sub_nonneg.mpr v)]
    change _ = f (t/(u+t))
    linarith only [C,mid]
  · let d:ℝ:=den n i
    let a:ℝ:=(vertex n i).1
    let u:=1-t*d/q
    have prod:t*d≤q:=by simpa only [if_neg dir] using near
    have U:0≤u:=sub_nonneg.mpr ((div_le_one qp).mpr prod)
    have dq:d≤q:=by dsimp only [d,q];exact_mod_cast ld
    have H:0<u+t:=by
      have L:t*d/q≤t:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left dq tp)
      dsimp only [u];linarith only [L]
    have args:t/(u+t)∈Icc (0:ℝ) 1:=⟨div_nonneg tp H.le,(div_le_one H).mpr (by linarith only [U])⟩
    have norm:0≤f (t/(u+t)):=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) args args.1
    have D:q*a-p*d= -1:=by
      have e:=oriented n i (by omega)
      have E:(den n i:ℝ)*p=a*q+1:=by dsimp only [p,a,q,den];exact_mod_cast e
      linarith only [E]
    have back:Chart.frac (mesh n i) t u=x:=by
      change (a*t+p*(1-t*d/q))/(d*t+q*(1-t*d/q))=x
      rw [add_comm (a*t),add_comm (d*t),MinkowskiSeparation.MixedGrowth.recover_point _ _ _ _ _ qp,D]
      dsimp only [t];rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge dir)),x0];field_simp;ring
    have C:=Chart.mesh_conjugacy n i (by omega) f hf t u tp U (by linarith only [H] : 0<t+u)
    change (2^n:ℕ)*f (Chart.frac (mesh n i) t u)=(i:ℝ)+f (u/(t+u)) at C
    rw [back,Nat.cast_pow,Nat.cast_ofNat] at C
    have sym:=hf.2.2.2.1 _ args
    have flip:1-t/(u+t)=u/(t+u):=by rw [add_comm t u];field_simp [(show 0<u+t from H).ne'];ring
    rw [flip] at sym
    rw [Nat.cast_add,Nat.cast_one] at mid
    have v:f x≤f (point n (i+1)):=(le_of_mul_le_mul_left (by linarith only [C,mid,norm,sym]) S)
    dsimp only;rw [if_neg dir,abs_of_nonpos (sub_nonpos.mpr v)]
    change _ = f (t/(u+t))
    linarith only [C,mid,sym]

#print axioms full_sibling_displacement
end MinkowskiSeparation.MixedGrowth

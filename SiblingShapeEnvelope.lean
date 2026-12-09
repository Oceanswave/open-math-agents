import SiblingShapeTable
namespace MinkowskiSeparation.CenterGrowth.Sibling
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem small_endpoint {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:ℝ} (lo:0  ≤  s) (hi:s ≤ 1/3):
    f s ≤ (9/10)*s:=by
  let u:=s/(1-s)
  have D:0<1-s:=by linarith
  have unit_:u∈Icc (0:ℝ) 1:=⟨div_nonneg lo D.le,(div_le_one D).mpr (by linarith)⟩
  have E:=hf.2.2.2.2 _ unit_
  have eq:u/(1+u)=s:=by dsimp only [u];field_simp [D.ne'];ring
  rw [eq] at E
  have L:=unit_endpoint_envelope hf unit_
  have B:f s*(1-s) ≤ (3/5)*s:=by
    apply (le_div_iff₀ D).mp
    rw [E]
    dsimp only [u] at L
    convert (div_le_div_of_nonneg_right L (by norm_num: (0:ℝ) ≤ 2)) using 1 <;> ring
  apply (mul_le_mul_iff_left₀ D).mp
  have M:=mul_nonneg lo (show 0 ≤ 1/3-s by linarith)
  nlinarith only [B,M]

theorem shape_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ) (K:k<64)
    {s θ:ℝ} (unit_:s∈Icc (0:ℝ) 1) (slope:0 ≤ θ) (upper:θ ≤ ((k:ℝ)+1)/64):
    f s*(1-(1-θ)*s) ≤ ((caps[k]!:ℝ)/16384)*s:=by
  have U:((k:ℝ)+1)/64 ≤ 1:=by
    have K':(k:ℝ) ≤ 63:=by exact_mod_cast (show k ≤ 63 by omega)
    linarith only [K']
  have norm:0 ≤ f s:=hf.2.1 ▸ Orbit.increasing hf (by constructor <;> norm_num) unit_ unit_.1
  have plus:0 ≤ 1-θ:=by linarith
  have damp:0 ≤ 1-(1-θ)*s:=by nlinarith only [mul_le_mul_of_nonneg_left unit_.2 plus,slope]
  have cap:9*16384 ≤ 10*(caps[k]!:ℝ):=by exact_mod_cast cap_min ⟨k,K⟩
  by_cases small:s ≤ 1/3
  · calc
      _  ≤  f s:=by nlinarith only [mul_nonneg norm (mul_nonneg plus unit_.1)]
      _  ≤  (9/10)*s:=small_endpoint hf unit_.1 small
      _  ≤  _:=mul_le_mul_of_nonneg_right (by linarith only [cap]) unit_.1
  obtain ⟨j,J,L,R,_,B⟩:=locate hf unit_ 9
  have D:0<((vertex 9 j).2:ℝ):=by exact_mod_cast positive 9 j
  have E:0<((vertex 9 (j+1)).2:ℝ):=by exact_mod_cast positive 9 (j+1)
  rcases row_cap k j K (by exact J) with H|H
  · have V:3*((vertex 9 (j+1)).1:ℝ) ≤ (vertex 9 (j+1)).2:=by exact_mod_cast H
    have P:point 9 (j+1) ≤ 1/3:=by apply (div_le_iff₀ E).mpr;linarith only [V]
    exact (small (R.trans P)).elim
  · let a:ℝ:=(vertex 9 j).1
    let b:ℝ:=(vertex 9 j).2
    let g:ℝ:=caps[k]!
    let u:ℝ:=((k:ℝ)+1)/64
    have G:16384*((j:ℝ)+1)*(64*b+((k:ℝ)+1)*a) ≤ 512*a*64*g+16384*((j:ℝ)+1)*64*a:=by
      dsimp only [a,b,g]
      exact_mod_cast H
    have bound:(((j:ℝ)+1)/512)*(1-(1-u)*(a/b)) ≤ (g/16384)*(a/b):=by
      dsimp only [u]
      field_simp [show b≠0 from D.ne']
      rw [div_le_div_iff_of_pos_right (show 0<b from D)]
      nlinarith only [G]
    have lower:a/b ≤ s:=L
    have w:0 ≤ 1-u:=by dsimp only [u];linarith only [U]
    have ord:(1-u)*(a/b) ≤ (1-θ)*s:=(mul_le_mul_of_nonneg_left lower w).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [u];linarith only [upper] : 1-u ≤ 1-θ) unit_.1)
    have B':f s ≤ ((j:ℝ)+1)/512:=by norm_num at B;linarith only [B]
    calc
      _  ≤  (((j:ℝ)+1)/512)*(1-(1-θ)*s):=mul_le_mul_of_nonneg_right B' damp
      _  ≤  (((j:ℝ)+1)/512)*(1-(1-u)*(a/b)):=mul_le_mul_of_nonneg_left (by linarith only [ord]) (by positivity)
      _  ≤  _:=bound.trans (mul_le_mul_of_nonneg_left lower (by dsimp [g];positivity))
#print axioms small_endpoint
#print axioms shape_envelope
end MinkowskiSeparation.CenterGrowth.Sibling

import CenteredItinerary
import BoundedPathReduction
import LocalRationalEvidence
open private MinkowskiSeparation.CenterGrowth.parent_located from CenteredItinerary
open private MinkowskiSeparation.Witnesses.pre MinkowskiSeparation.Witnesses.precell from LocalRationalEvidence
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Witnesses MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820

private theorem natural_live {n i:ℕ} {z:ℝ} (zl:27549 ≤ 65536*z) (zu:65536*z ≤ 27550)
    (l:point n i ≤ z) (r:z ≤ point n (i+1)) (loc:Located n i z) :
    27549*2^n ≤ 65536*(i+1) ∧ 65536*i ≤ 27550*2^n ∧
    (vertex n i).1*2^n ≤ (i+1)*(vertex n i).2 ∧ i*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*2^n := by
  have m : 0<(2:ℝ)^n:=by positivity
  have b : 0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have d : 0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have low:=(div_le_iff₀ b).mp l
  have up:=(le_div_iff₀ d).mp r
  obtain ⟨il,iu⟩:=loc
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right zl m.le,iu] : (27549:ℝ)*2^n ≤ 65536*((i:ℝ)+1))
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right zu m.le,il] : (65536:ℝ)*i ≤ 27550*2^n)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right low m.le,mul_le_mul_of_nonneg_right iu b.le] :
        ((vertex n i).1:ℝ)*2^n ≤ ((i:ℝ)+1)*(vertex n i).2)
  · exact_mod_cast (by nlinarith only [mul_le_mul_of_nonneg_right up m.le,mul_le_mul_of_nonneg_right il d.le] :
        (i:ℝ)*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*(2:ℝ)^n)

theorem bounded_path : OMA.R_oeis_a048820_R1_H3_R12.H2 := by
  refine ⟨vertex,⟨fun i=>rfl,even_vertex,odd_vertex⟩,?_⟩
  intro f hf s hs fs t ht ft lt
  obtain ⟨as_,fa,aL,_⟩:=MinkowskiSeparation.Witnesses.precell hf hs fs
  obtain ⟨at_,fb,_,bR⟩:=MinkowskiSeparation.Witnesses.precell hf ht ft
  have ord : MinkowskiSeparation.Witnesses.pre s<MinkowskiSeparation.Witnesses.pre t:=by
    apply (div_lt_div_iff₀ (by linarith [hs.2] : 0<12-5*s) (by linarith [ht.2] : 0<12-5*t)).mpr
    nlinarith only [lt]
  obtain ⟨z,hz,fz,K,cap⟩:=bounded_witness hf as_ at_ ord fa fb
  refine ⟨K,?_⟩
  intro n
  obtain ⟨i,hi,l,r,il,iu⟩:=locate hf (show z∈Icc (0:ℝ) 1 from ⟨as_.1.le.trans hz.1,by linarith [at_.2,hz.2]⟩) n
  rw [fz] at il iu
  have loc : Located n i z:=⟨il,iu⟩
  refine ⟨i,hi,natural_live (by linarith only [hz.1,aL]) (by linarith only [hz.2,bR]) l r loc,?_⟩
  intro k hk
  let t:=n-k
  have e : k+t=n:=by dsimp [t];omega
  have big : i<2^k*2^t:=by rwa [←pow_add,e]
  have pp : 0<2^t:=by positivity
  have ji : i/2^t<2^k:=(Nat.div_lt_iff_lt_mul pp).mpr big
  apply cap k (i/2^t) ji
  apply MinkowskiSeparation.CenterGrowth.parent_located (r:=i%2^t) (Nat.mod_lt _ pp)
  rwa [e,Nat.mul_comm (i/2^t) (2^t),Nat.div_add_mod]
#print axioms bounded_path
end MinkowskiSeparation.CenterGrowth


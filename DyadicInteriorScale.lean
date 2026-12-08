import RationalOnlySignedCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set

theorem dyadic_inner_interval {a b:ℝ} (a0:0≤a) (b1:b≤1) (ab:a<b):
    ∃ n i:ℕ,i < 2^n ∧ a < (i:ℝ)/2^n ∧ ((i:ℝ)+1)/2^n < b ∧ b-a≤4/(2:ℝ)^n:=by
  let δ:=b-a
  have dp:0<δ:=sub_pos.mpr ab
  have small:δ/2≤1:=by dsimp[δ];linarith only [a0,b1]
  obtain ⟨k,lt_,le_⟩:=exists_nat_pow_near_of_lt_one (by positivity : 0<δ/2) small (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  let H:ℝ:=(2:ℝ)^(k+1)
  have hp:0<H:=by dsimp[H];positivity
  have pk:0<(2:ℝ)^k:=by positivity
  have calc1:2 < δ*H:=by
    rw [div_pow,one_pow] at lt_
    have z:1<δ/2*H:=(div_lt_iff₀ hp).mp lt_
    linarith only [z]
  have calc2:δ*H≤4:=by
    rw [div_pow,one_pow] at le_
    have z:= (le_div_iff₀ pk).mp le_
    dsimp[H];rw [pow_succ];linarith only [z]
  let i:=⌊H*a⌋₊+1
  have left : H*a < (i:ℝ):=by dsimp[i];push_cast;exact Nat.lt_floor_add_one _
  have right:(i:ℝ)≤H*a+1:=by dsimp[i];push_cast;linarith only [Nat.floor_le (mul_nonneg hp.le a0)]
  have endpoint:((i:ℝ)+1)/H < b:=by
    apply (div_lt_iff₀ hp).mpr
    dsimp[δ] at calc1
    linarith only [calc1,right]
  have sz:(i:ℝ)<H:=by
    have bound:((i:ℝ)+1)/H < 1:=endpoint.trans_le b1
    linarith only [(div_lt_one hp).mp bound]
  exact ⟨k+1,i,by dsimp[H] at sz;exact_mod_cast sz,
    (lt_div_iff₀ hp).mpr (by linarith only [left]),endpoint,(le_div_iff₀ hp).mpr calc2⟩

#print axioms dyadic_inner_interval
end MinkowskiSeparation.MixedGrowth.Chords


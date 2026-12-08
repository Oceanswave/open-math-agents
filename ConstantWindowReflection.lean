import EqualRunDigits
import GaussBinaryStep
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open Finset Set

theorem mirror_index {y:ℝ} (pos:0<y) (small:y<1) (irr:Irrational y) (k:ℕ):
    indexAt y k+indexAt (1-y) k+1=2^k:=by
  let P:ℕ:=2^k
  let j:=indexAt y k
  have val:(P:ℝ)=(2:ℝ)^k:=by simp [P]
  have pp:0<P:=Nat.two_pow_pos k
  have yp:0≤(P:ℝ)*y:=mul_nonneg (by positivity) pos.le
  have low:(j:ℝ)≤(P:ℝ)*y:=by simpa [j,indexAt,val] using Nat.floor_le yp
  have hi:(P:ℝ)*y<(j:ℝ)+1:=by simpa [j,indexAt,val] using Nat.lt_floor_add_one ((P:ℝ)*y)
  have ne:(j:ℝ)≠(P:ℝ)*y:=by
    intro eq
    apply (irrational_iff_ne_rational y).mp irr (j:ℤ) (P:ℤ) (by exact_mod_cast pp.ne')
    push_cast
    apply (eq_div_iff (by positivity)).mpr
    linarith only [eq]
  have enough:j+1≤P:=by
    have st:(j:ℝ)<P:=low.trans_lt (by simpa using mul_lt_mul_of_pos_left small (by exact_mod_cast pp : (0:ℝ)<P))
    exact_mod_cast (show j<P by exact_mod_cast st)
  have other:indexAt (1-y) k=P-(j+1):=by
    unfold indexAt
    rw [←val]
    apply (Nat.floor_eq_iff (mul_nonneg (by positivity) (by linarith))).mpr
    rw [Nat.cast_sub enough,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [hi,lt_of_le_of_ne low ne]
  rw [other]
  change j+(P-(j+1))+1=P
  omega

theorem equal_reflect {y:ℝ} (pos:0<y) (small:y<1) (irr:Irrational y) (n:ℕ) {w:ℕ} (width:w=3 ∨ w=4):
    equalAt (1-y) n w=equalAt y n w:=by
  have idx:=mirror_index pos small irr (n+w)
  rw [pow_add] at idx
  unfold equalAt equalSuffix
  rcases width with rfl|rfl <;> norm_num at idx ⊢ <;>
    split <;> split <;> first | rfl | omega

theorem equal_shift {a:ℕ} {y t:ℝ} (shift:(2:ℝ)^a*y=t) (n w:ℕ):
    equalAt y (a+n) w=equalAt t n w:=by
  unfold equalAt indexAt
  congr 2
  rw [Nat.add_assoc,pow_add,←shift]
  ring

theorem prefix_constant {a:ℕ} {y:ℝ} (pos:0<y) (upper:(2:ℝ)^a*y<1)
    (lower:1/2<(2:ℝ)^a*y) {n w:ℕ} (early:n<a) (width:w=3 ∨ w=4):
    equalAt y n w=if n+w≤a then 1 else 0:=by
  by_cases all_:n+w≤a
  · have power:(2:ℝ)^(n+w)≤2^a:=pow_le_pow_right₀ (by norm_num) all_
    have zero:indexAt y (n+w)=0:=by
      apply Nat.floor_eq_zero.mpr;exact (mul_le_mul_of_nonneg_right power pos.le).trans_lt upper
    simp [equalAt,equalSuffix,zero,all_]
  · let d:=n+w-(a+1)
    have e:a+1+d=n+w:=by dsimp [d];omega
    have dlt:d+1<w:=by dsimp [d];omega
    have low:1≤(2:ℝ)^(n+w)*y:=by
      have exp:a+1≤n+w:=by omega
      have grow:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) exp) pos.le
      rw [pow_succ] at grow
      linarith only [lower,grow]
    have upper':(2:ℝ)^(n+w)*y<2^(d+1):=by
      rw [←e,show a+1+d=(d+1)+a by omega,pow_add,mul_assoc]
      simpa using mul_lt_mul_of_pos_left upper (by positivity : (0:ℝ)<2^(d+1))
    have lb:1 ≤ indexAt y (n+w):=Nat.le_floor (by simpa using low)
    have ub:indexAt y (n+w)<2^(d+1):=by
      apply (Nat.floor_lt (mul_nonneg (by positivity) pos.le)).mpr
      exact_mod_cast upper'
    have cut:2^(d+2)≤2^w:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [show d+2=(d+1)+1 by omega,pow_succ] at cut
    have nz:0<2^(d+1):=Nat.two_pow_pos _
    have less:indexAt y (n+w)<2^w:=by omega
    simp only [equalAt,equalSuffix,Nat.mod_eq_of_lt less,if_neg all_]
    rw [if_neg (by omega)]
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency


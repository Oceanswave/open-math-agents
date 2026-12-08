import UniformBinaryRuns
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem address_div {x:ℝ} (xp:0≤x) {m n:ℕ} (le:m≤n):address x n/2^(n-m)=address x m:=by
  let t:=n-m
  have fac:(2:ℝ)^n=2^t*2^m:=by rw [←pow_add];congr 1;dsimp [t];omega
  have L:=cell_address xp m
  have R:=cell_address xp n
  rw [fac,mul_assoc] at R
  have pos:0<(2:ℝ)^t:=by positivity
  have low:(2^t*address x m:ℕ)≤address x n:=by
    have z:(2:ℝ)^t*(address x m:ℝ)<(address x n:ℝ)+1:= (mul_le_mul_of_nonneg_left L.1 pos.le).trans_lt R.2
    exact Nat.le_of_lt_succ (by exact_mod_cast z)
  have high:address x n<2^t*(address x m+1):=by
    have z:=R.1.trans_lt (mul_lt_mul_of_pos_left L.2 pos)
    exact_mod_cast z
  exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using low) (by simpa [Nat.mul_comm] using high)

/-- The projected cell lies at least one cell away from both coarser endpoints. -/
def interiorWord (n i a:ℕ):Prop:=
  let m:=3*a+4
  let v:=i/2^(n-m)
  let u:=i/2^(n-a)
  2^(2*a+4)*u<v ∧ v+1<2^(2*a+4)*(u+1)

instance (n i a:ℕ):Decidable (interiorWord n i a):=by unfold interiorWord;infer_instance

theorem fixed_address_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (n a:ℕ) (le:3*a+4≤n):
    interiorWord n (address x n) a:=by
  let m:=3*a+4
  let u:=address x a
  let v:=address x m
  let S:ℝ:=(2:ℝ)^a
  let T:ℕ:=2^(2*a+4)
  have Sp:0<S:=by dsimp [S];positivity
  have Tp:0<(T:ℝ):=by dsimp [T];positivity
  have one:(1:ℝ)≤S:=one_le_pow₀ (by norm_num)
  have deg:(2:ℝ)^m=(T:ℝ)*S:=by dsimp [m,T,S];push_cast;rw [←pow_add];congr 1;omega
  have factor:(T:ℝ)=16*S^2:=by dsimp [T,S];push_cast;rw [pow_add,Nat.mul_comm 2 a,pow_mul];ring
  have lo:0≤x-(u:ℝ)/S:=sub_nonneg.mpr ((div_le_iff₀ Sp).mpr (by simpa [mul_comm] using (cell_address half.1.le a).1))
  have hi:x-((u+1:ℕ):ℝ)/S≤0:=sub_nonpos.mpr ((le_div_iff₀ Sp).mpr (by
    push_cast;simpa [mul_comm] using (cell_address half.1.le a).2.le))
  have gapL:=uniform_cubic_gap hf half fx finite u (2^a) (Nat.two_pow_pos _)
  have gapR:=uniform_cubic_gap hf half fx finite (u+1) (2^a) (Nat.two_pow_pos _)
  rw [Nat.cast_pow,Nat.cast_ofNat] at gapL gapR
  change 1/(8*S^3)≤|x-(u:ℝ)/S| at gapL
  change 1/(8*S^3)≤|x-((u+1:ℕ):ℝ)/S| at gapR
  rw [abs_of_nonneg lo,div_le_iff₀ (by positivity)] at gapL
  rw [abs_of_nonpos hi,div_le_iff₀ (by positivity)] at gapR
  have lv:=cell_address half.1.le m
  change (v:ℝ)≤(2:ℝ)^m*x ∧ (2:ℝ)^m*x<(v:ℝ)+1 at lv
  rw [deg,factor] at lv
  have e:(u:ℝ)/S*S=u:=div_mul_cancel₀ _ Sp.ne'
  have e':((u+1:ℕ):ℝ)/S*S=((u+1:ℕ):ℝ):=div_mul_cancel₀ _ Sp.ne'
  have low:(T:ℝ)*u<(v:ℝ):=by
    rw [factor]
    nlinarith only [gapL,lv.2,congrArg (fun z:ℝ=>z*S^2) e]
  have high:(v:ℝ)+1<(T:ℝ)*((u+1:ℕ):ℝ):=by
    rw [factor]
    nlinarith only [gapR,lv.1,congrArg (fun z:ℝ=>z*S^2) e']
  unfold interiorWord
  dsimp only
  rw [address_div half.1.le le,address_div half.1.le (show a≤n by omega)]
  exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩

#print axioms fixed_address_interior
end MinkowskiSeparation.MixedGrowth


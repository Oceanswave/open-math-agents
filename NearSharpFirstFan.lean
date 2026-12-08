import CertifiedRationalFanFloor
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def trialAngle:ℚ:=1693/2000
def trialCenter:ℚ:=1241459/10000000
def trialMass:ℚ:=12304461/10000000
def comparisonFloor:ℚ:=1017/8192
def ratFanError (a z M:ℚ) (k:ℕ):ℚ:=(a+k)^2*(z+M/2^k)-(a+k)

theorem ratFan_cast (a z M:ℚ) (k:ℕ):
    (ratFanError a z M k:ℝ)=fanError a z M k:=by norm_num [ratFanError,fanError]

theorem comparison_model:FirstFanData comparisonFloor trialAngle trialCenter trialMass 4:=by
  have early:∀k:Fin 20,
      comparisonFloor≤|ratFanError trialAngle trialCenter trialMass k.val| ∧
      comparisonFloor≤|ratFanError (1-trialAngle) (-trialCenter) trialMass k.val|:=by decide +kernel
  have op:∀k:Fin 4,comparisonFloor≤ratFanError trialAngle trialCenter trialMass k.val:=by decide +kernel
  have final_:ratFanError trialAngle trialCenter trialMass 4 ≤ -comparisonFloor:=by decide +kernel
  have ep:0<(trialAngle:ℝ):=by norm_num [trialAngle]
  have eu:(trialAngle:ℝ)<1:=by norm_num [trialAngle]
  have mp:0<(trialMass:ℝ):=by norm_num [trialMass]
  have zp:1/9≤(trialCenter:ℝ):=by norm_num [trialCenter]
  have cp:(comparisonFloor:ℝ)<1:=by norm_num [comparisonFloor]
  refine ⟨ep,eu,mp,by norm_num [comparisonFloor,trialCenter],?_,?_,?_,?_⟩
  · rw [←ratFan_cast];exact_mod_cast final_
  · intro k lt;rw [←ratFan_cast];exact_mod_cast op ⟨k,lt⟩
  · intro k
    by_cases small:k<20
    · rw [←ratFan_cast];exact_mod_cast (early ⟨k,small⟩).1
    · have high:(20:ℝ)≤k:=by exact_mod_cast (show 20≤k by omega)
      let u:ℝ:=trialAngle+k
      have up:20≤u:=by dsimp [u];linarith
      have z:1/9≤(trialCenter:ℝ)+trialMass/2^k:=zp.trans (le_add_of_nonneg_right (div_nonneg mp.le (by positivity)))
      have sq:=mul_le_mul_of_nonneg_left z (sq_nonneg u)
      have quad:=mul_nonneg (show 0≤u-20 by linarith) (show 0≤u by linarith)
      apply le_abs.mpr;left
      change (comparisonFloor:ℝ)≤u^2*((trialCenter:ℝ)+trialMass/2^k)-u
      nlinarith only [sq,quad,up,cp]
  · intro k
    by_cases small:k<20
    · have a:= (early ⟨k,small⟩).2
      have b:(comparisonFloor:ℝ)≤|(ratFanError (1-trialAngle) (-trialCenter) trialMass k:ℝ)|:=by exact_mod_cast a
      simpa only [ratFan_cast,Rat.cast_sub,Rat.cast_one,Rat.cast_neg] using b
    · have high:(20:ℝ)≤k:=by exact_mod_cast (show 20≤k by omega)
      have po:(2:ℝ)^20≤2^k:=pow_le_pow_right₀ (by norm_num) (by omega)
      have sm: (trialMass:ℝ)/2^k≤trialCenter:=(div_le_iff₀ (by positivity)).mpr (by
        have q:=mul_le_mul_of_nonneg_left po (show 0≤(trialCenter:ℝ) by norm_num [trialCenter])
        have h:(trialMass:ℝ)≤trialCenter*2^20:=by norm_num [trialMass,trialCenter]
        exact h.trans q)
      have non:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-(trialAngle:ℝ)+k)) (by linarith only [sm] : -(trialCenter:ℝ)+trialMass/2^k≤0)
      apply le_abs.mpr;right
      unfold fanError
      linarith only [non,high,eu,cp]

#print axioms comparison_model
#print axioms below_selected_floor
#print axioms five_of_selected_floor
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan


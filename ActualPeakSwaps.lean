import ContactSecantOrder
import PalindromicSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiSeparation.Swaps MinkowskiSeparation.Jump

noncomputable def u01 (z:ℝ):ℝ:=(1+z)/(2+z)
noncomputable def u10 (z:ℝ):ℝ:=(1+2*z)/(1+z)
noncomputable def leftMass (s:Box) (z:ℝ):ℝ:=mass s.b s.d (2+z) (1+z)
noncomputable def rightMass (s:Box) (z:ℝ):ℝ:=mass s.b s.d (1+z) (1+2*z)
noncomputable def pairMass (s:Box) (z:ℝ):ℝ:=leftMass s z*rightMass s z

theorem ordinate_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (zp:0≤ z) :
    ordinate f (u10 z)-ordinate f (u01 z)=1/4 := by
  have small:=Chart.reach_conjugacy (right_reach (left_reach root_reach)) f hf 1 z (by norm_num) zp (by linarith)
  have large:=Chart.reach_conjugacy (left_reach (right_reach root_reach)) f hf 1 z (by norm_num) zp (by linarith)
  have L:(u01 z)/(1+u01 z)=Chart.frac root.left.right 1 z:=by
    dsimp [u01,Chart.frac,root,Box.left,Box.right]
    norm_num
    field_simp;ring
  have R:(u10 z)/(1+u10 z)=Chart.frac root.right.left 1 z:=by
    dsimp [u10,Chart.frac,root,Box.left,Box.right]
    norm_num
    field_simp;ring
  unfold ordinate;rw [L,R]
  norm_num [root,Box.left,Box.right] at small large ⊢
  linarith only [small,large]

theorem scale_gap (s:Box) {z:ℝ} (zp:0≤ z) (bp:0 < s.b) :
    ((s.m:ℝ)/(weight s (u10 z)*weight s (u01 z)))*(u10 z-u01 z)=s.m*energy 1 z/pairMass s z := by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0≤(s.d:ℝ):=by positivity
  have x:0 < 1+z:=by linarith
  have y:0 < 2+z:=by linarith
  have w:0 < 1+2*z:=by linarith
  have l:0 < weight s (u01 z):=by unfold weight u01;positivity
  have r:0 < weight s (u10 z):=by unfold weight u10;positivity
  have leq:weight s (u01 z)*(2+z)=leftMass s z:=by
    unfold weight u01 leftMass mass;field_simp
  have req:weight s (u10 z)*(1+z)=rightMass s z:=by
    unfold weight u10 rightMass mass;field_simp
  have num:(u10 z-u01 z)*((2+z)*(1+z))=energy 1 z:=by
    unfold u10 u01 energy;field_simp;ring
  unfold pairMass
  rw [←leq,←req,←num]
  field_simp

theorem peak_swap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (bp:0 < s.b) {z:ℝ} (zp:0≤ z) :
    (SecantSupport (ordinate f) s (u01 z) → pairMass s z ≤ 4*s.m*energy 1 z) ∧
    (SecantSupport (ordinate f) s (u10 z) → 4*s.m*energy 1 z ≤ pairMass s z) := by
  have masspos:0 < pairMass s z:=by
    have b:0 < (s.b:ℝ):=by exact_mod_cast bp
    unfold pairMass leftMass rightMass mass;positivity
  have delta:=ordinate_gap hf zp
  have coeff:=scale_gap s zp bp
  constructor
  · intro peak
    have v:=peak (u10 z) (by unfold u10;positivity)
    rw [delta,coeff] at v
    linarith only [(le_div_iff₀ masspos).mp v]
  · intro peak
    have v:=peak (u01 z) (by unfold u01;positivity)
    rw [mul_comm (weight s (u01 z)),show u01 z-u10 z= -(u10 z-u01 z) by ring,mul_neg,coeff] at v
    have z:s.m*energy 1 z/pairMass s z ≤ 1/4:=by linarith only [v,delta]
    linarith only [(div_le_iff₀ masspos).mp z]

#print axioms ordinate_gap
#print axioms scale_gap
#print axioms peak_swap
end MinkowskiSeparation.MixedGrowth.Chords.Swap


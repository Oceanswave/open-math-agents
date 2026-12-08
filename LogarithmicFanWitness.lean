import FirstFanThreshold
import FirstReversalTriple
import Mathlib.Data.Nat.Log
open private MinkowskiLocalSlopes.Mesh.Orbit.small_denom from DyadicFiber

namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

/-- A fraction with a sufficiently small signed discrepancy forces a reversed edge at age t. -/
theorem reversal_at_age {b h t:ℕ} (w:inner b h)
    (slack:mass b h*((t:ℝ)+1)*(t+2) ≤ 2^t)
    (close:((t:ℝ)+2)*(qden b h:ℝ)^2*|disp (level b) (anchor h)| < 1):
    ∃s:Bool,edgeAt b h s t:=by
  have nz:disp (level b) (anchor h)≠0:=seed_disp_ne w.1.le w.2.le
  obtain ⟨s,sg,pos⟩:∃s:Bool,signedDisp b h s=|disp (level b) (anchor h)| ∧ 0<signedDisp b h s:=by
    rcases lt_or_gt_of_ne nz with neg|pos
    · exact ⟨false,(abs_of_neg neg).symm,neg_pos.mpr neg⟩
    · exact ⟨true,(abs_of_pos pos).symm,pos⟩
  have p:0<(t:ℝ)+2:=by positivity
  have powpos:0<(2:ℝ)^t:=by positivity
  have Z:z b h s<1/((t:ℝ)+2):=by
    apply (lt_div_iff₀ p).mpr
    unfold z;rw [sg];linarith only [close]
  have M:((t:ℝ)+1)*(mass b h/2^t) ≤ 1/((t:ℝ)+2):=by
    apply (le_div_iff₀ p).mpr
    rw [show ((t:ℝ)+1)*(mass b h/2^t)*(t+2)=mass b h*(t+1)*(t+2)/2^t by ring]
    exact (div_le_one powpos).mpr slack
  have A:=mul_lt_mul_of_pos_left Z (show 0<(t:ℝ)+1 by positivity)
  have C:((t:ℝ)+1)*(z b h s+mass b h/2^t)<1:=by
    have eq:((t:ℝ)+1)*(1/(t+2))+1/(t+2)=1:=by field_simp;ring
    linarith only [A,M,eq]
  have zp:0<z b h s:=by
    have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
    exact mul_pos (sq_pos_of_pos qp) pos
  have posSum:0<z b h s+mass b h/2^t:=add_pos zp (div_pos (mass_pos b h) powpos)
  have U:0<θ b h s+(t:ℝ):=add_pos_of_pos_of_nonneg (theta_bounds b h s).1 (Nat.cast_nonneg _)
  have E:fanError (θ b h s) (z b h s) (mass b h) t<0:=by
    have less:θ b h s+(t:ℝ)<t+1:=by linarith only [(theta_bounds b h s).2]
    have H:=(mul_lt_mul_of_pos_right less posSum).trans C
    have V:=mul_lt_mul_of_pos_left H U
    unfold fanError;nlinarith only [V]
  rw [fan_error_eq w] at E
  have negative:=neg_of_mul_neg_right E (sq_nonneg _)
  rw [neighbor_sign w] at negative
  exact ⟨s,(edgeAt_iff w s t).mpr ⟨pos,sub_neg.mp negative⟩⟩

def witnessAge (q:ℕ):ℕ:=
  let L:=Nat.log 2 q+1
  let H:=Nat.log 2 (L+4)+1
  L+2*H+4

theorem witness_age_bound (q:ℕ):q*(witnessAge q+1)*(witnessAge q+2) ≤ 2^witnessAge q:=by
  let L:=Nat.log 2 q+1
  let H:=Nat.log 2 (L+4)+1
  have Q:q≤2^L:=(Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
  have D:L+4<2^H:=Nat.lt_pow_succ_log_self (by decide : 1<2) (L+4)
  have h:H≤L+5:=Nat.succ_le_succ (Nat.log_le_self 2 (L+4))
  have t:witnessAge q+2≤4*2^H:=by change L+2*H+4+2≤_;omega
  have u:witnessAge q+1≤4*2^H:=by omega
  have a:=Nat.mul_le_mul (Nat.mul_le_mul Q u) t
  calc
    _ ≤ (2^L*(4*2^H))*(4*2^H):=a
    _ = 2^witnessAge q:=by change _=2^(L+2*H+4);rw [two_mul H,pow_add,pow_add,pow_add];ring

theorem logarithmic_birth_witness {b h:ℕ} (w:inner b h)
    (close:((witnessAge (qden b h):ℝ)+2)*(qden b h:ℝ)^2*|disp (level b) (anchor h)|<1):
    reversedRow:=by
  let t:=witnessAge (qden b h)
  have fit:=inner_fit w
  have qlt:qden b h<2^level b:=by
    have e:level b=(b+4)+2:=by unfold level;omega
    unfold qden;rw [e] at fit ⊢
    exact MinkowskiLocalSlopes.Mesh.Orbit.small_denom _ _ fit.le
  have mass_le:mass b h≤qden b h:=by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^level b)).mpr
    have bound:(qden b h:ℝ)≤2^level b:=by exact_mod_cast qlt.le
    simpa only [pow_two] using mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
  have bounds:(qden b h:ℝ)*((t:ℝ)+1)*(t+2) ≤ 2^t:=by exact_mod_cast witness_age_bound (qden b h)
  have slack:mass b h*((t:ℝ)+1)*(t+2)≤2^t:=(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right mass_le (by positivity)) (by positivity)).trans bounds
  obtain ⟨s,hit⟩:=reversal_at_age w slack close
  exact integer_row_adjacent.mpr ⟨_,_,hit⟩

#print axioms reversal_at_age
#print axioms witness_age_bound
#print axioms logarithmic_birth_witness
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan


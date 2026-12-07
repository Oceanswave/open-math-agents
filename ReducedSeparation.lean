import SeparationMesh
namespace MinkowskiSeparation

private theorem denominator_le {p q a b : ℕ} (cop : p.Coprime q) (qp : 0<q) (bp : 0<b)
    (eq : (p:ℝ)/q=(a:ℝ)/b) : q≤b := by
  have eq' : p*b=a*q:=by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast qp.ne' : (q:ℝ)≠0)
      (by exact_mod_cast bp.ne' : (b:ℝ)≠0)).mp eq
  have divides : q∣p*b:=eq' ▸ dvd_mul_left q a
  exact Nat.le_of_dvd bp (cop.symm.dvd_of_dvd_mul_left divides)

theorem regular {p q : ℕ} (cop : p.Coprime q) (large : 19<q) : ¬Except ((p:ℝ)/q) := by
  rintro (h|h|h|h|h)
  · have r:=denominator_le (a:=1) (b:=2) cop (by omega) (by decide) (by simpa using h);omega
  · have r:=denominator_le (a:=3) (b:=7) cop (by omega) (by decide) (by simpa using h);omega
  · have r:=denominator_le (a:=8) (b:=19) cop (by omega) (by decide) (by simpa using h);omega
  · have r:=denominator_le (a:=4) (b:=7) cop (by omega) (by decide) (by simpa using h);omega
  · have r:=denominator_le (a:=11) (b:=19) cop (by omega) (by decide) (by simpa using h);omega
end MinkowskiSeparation


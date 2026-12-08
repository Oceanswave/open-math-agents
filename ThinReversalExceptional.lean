import ReversalDescent
import ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh

theorem coprime_endpoints {a b c d:ℕ} (det:b*c=a*d+1) : a.Coprime b ∧ c.Coprime d := by
  have one {k:ℕ} (left:k ∣ b*c) (right:k ∣ a*d) : k=1 := by
    have h:k ∣ (b*c-a*d):=Nat.dvd_sub left right
    rw [det] at h
    simpa using h
  constructor
  · exact one (Nat.dvd_trans (Nat.gcd_dvd_right a b) (dvd_mul_right b c))
      (Nat.dvd_trans (Nat.gcd_dvd_left a b) (dvd_mul_right a d))
  · exact one (Nat.dvd_trans (Nat.gcd_dvd_left c d) (dvd_mul_left c b))
      (Nat.dvd_trans (Nat.gcd_dvd_right c d) (dvd_mul_left d a))

theorem endpoint_error_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (none:¬∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x)
    {a b:ℕ} (bp:0 < b) (cop:a.Coprime b) (inside:(a:ℝ)/b ∈ Ioo (5/12:ℝ) (3/7)):
    1/(8*(b:ℝ)^3) ≤ |f ((a:ℝ)/b)-(a:ℝ)/b| := by
  by_contra! small
  have bpos:0 < (b:ℝ):=by exact_mod_cast bp
  have ar:0 < (a:ℝ)/b:=lt_trans (by norm_num) inside.1
  have ap:0 < a:=by exact_mod_cast (div_pos_iff_of_pos_right bpos).mp ar
  have less:(a:ℝ)/b < 1:=inside.2.trans (by norm_num)
  have ab:a < b:=by exact_mod_cast (div_lt_one bpos).mp less
  exact none ((exceptional_iff_rational hf).mpr ⟨_,inside,a,b,ap,ab,cop,rfl,small⟩)

theorem reversal_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (none:¬∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x)
    {n i:ℕ} (rev:reversedEdge n i):
    let b:ℝ:=(vertex n i).2
    let d:ℝ:=(vertex n (i+1)).2
    1/(8*b^3) + 1/(2:ℝ)^n + 1/(8*d^3) ≤ 1/(b*d) := by
  obtain ⟨fit,lo,hi,up,dn⟩:=rev
  obtain ⟨l,r,pos,neg⟩:=(vertex_comparison hf n i (i+1) fit.le (by omega)).mp ⟨lo,hi,up,dn⟩
  have order:=point_order (Nat.le_succ i) (by omega : i+1≤2^n)
  obtain ⟨copA,copB⟩:=coprime_endpoints (oriented n i fit)
  have A:=endpoint_error_floor hf none (positive n i) copA ⟨l,order.trans_lt r⟩
  have B:=endpoint_error_floor hf none (positive n (i+1)) copB ⟨l.trans_le order,r⟩
  change 1/(8*(_ :ℝ)^3) ≤ |f (point n i)-point n i| at A
  change 1/(8*(_ :ℝ)^3) ≤ |f (point n (i+1))-point n (i+1)| at B
  rw [abs_of_pos (sub_pos.mpr pos)] at A
  rw [abs_of_neg (sub_neg.mpr neg)] at B
  have dyad:f (point n (i+1))-f (point n i)=1/(2:ℝ)^n:=by
    rw [(mesh_value hf (by omega : i+1≤2^n)).2,(mesh_value hf fit.le).2]
    push_cast
    ring
  linarith only [A,B,dyad,width n i fit]

#print axioms coprime_endpoints
#print axioms endpoint_error_floor
#print axioms reversal_budget
end MinkowskiSeparation.MixedGrowth.Chords


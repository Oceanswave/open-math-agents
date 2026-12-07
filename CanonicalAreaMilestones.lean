import LowerFixedBisection
import RegisterDenominatorBalance
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820
def denProduct (n:ℕ):ℤ:=(registers n).1*(registers n).2.1
theorem denProduct_mono : Monotone denProduct:=by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨b,d⟩:=den_positive n
  change (registers n).1*(registers n).2.1 ≤ (next (registers n)).1*(next (registers n)).2.1
  unfold next;split <;> dsimp only [left,right] <;> nlinarith only [sq_nonneg (registers n).1,sq_nonneg (registers n).2.1]

theorem locked_product {s:Box} {a:ℕ} (lock:Locked s) (sm:s.m=2^(16+a)):
    denProduct a=(s.b:ℤ)*s.d:=by
  obtain ⟨box,unique⟩:=locked_depth lock sm
  let hf:=MinkowskiConstruction.exists_question
  obtain ⟨x,fx,px⟩:=canonical_exists hf
  obtain ⟨j,hi,hit,live⟩:=fixed_live hf (seed 0 (px 0)) fx (16+a)
  have idx:j=(path a).j:=cell_ne _ _ _ (Orbit.no_left_dyadic hf (unit (seed 0 (px 0))) fx) hit (px a)
  have same:(path a).j=s.j:=idx.symm.trans (unique _ hi live)
  have eq:path a=s:=((shape a).1.trans (by rw [same,←box]))
  rw [denProduct,←encode_path,eq];rfl

def areaThrough (n:ℕ):Prop:=∀ k:ℕ,16+k ≤ n → 6*(2:ℤ)^(16+k) < denProduct k

theorem area_step {a endDepth:ℕ} {s:Box} (past:areaThrough (16+a)) (lock:Locked s)
    (sm:s.m=2^(16+a)) (cap:6*(2:ℤ)^endDepth < (s.b:ℤ)*s.d):areaThrough endDepth:=by
  intro k le
  by_cases small:k ≤ a
  · exact past k (by omega)
  · calc
      6*(2:ℤ)^(16+k) ≤ 6*2^endDepth:=by gcongr <;> norm_num
      _ < (s.b:ℤ)*s.d:=cap
      _ = denProduct a:=(locked_product lock sm).symm
      _ ≤ denProduct k:=denProduct_mono (by omega)

private def initialCheck : ℕ→ℤ→Registers→Bool
  | 0,_,_=>true
  | k+1,p,s=>decide (6*p < s.1*s.2.1) && initialCheck k (2*p) (next s)
private theorem initial_sound (k a:ℕ) (h:initialCheck k ((2:ℤ)^(16+a)) (registers a)=true) (i:ℕ) (ai:a ≤ i) (ik:i < a+k):
    6*(2:ℤ)^(16+i) < denProduct i:=by
  induction k generalizing a with
  | zero=>omega
  | succ k ih=>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp h
    by_cases eq:i=a
    · subst i;exact of_decide_eq_true first
    · apply ih (a+1) _ (by omega) (by omega)
      change initialCheck k (2^(16+(a+1))) (next (registers a))=true
      rw [←Nat.add_assoc,pow_succ,mul_comm];exact rest
theorem area203:areaThrough 203:=by
  intro k le
  exact initial_sound 188 0 (by decide +kernel) k (by omega) (by omega)
#print axioms area203
end MinkowskiSeparation.Bisection


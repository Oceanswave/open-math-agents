import ReversalHeightBudget
import ReversalCensus
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection Bisection.Fourfold CenterGrowth

def denominatorBudget (n i:ℕ) : Prop :=
  let b:=den n i
  let d:=den n (i+1)
  2^n*(b^2+d^2)+(2*n+4)*(b*d)^2 ≤ (2*n+4)*b*d*2^n

instance (n i:ℕ) : Decidable (denominatorBudget n i) := by unfold denominatorBudget;infer_instance

theorem ordinary_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (none:¬∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x)
    {n i:ℕ} (rev:reversedEdge n i) : denominatorBudget n i := by
  let b:ℝ:=den n i;let d:ℝ:=den n (i+1)
  let h:ℝ:=2*n+4
  let M:ℝ:=2^n
  have bp:0<b:=by dsimp [b,den];exact_mod_cast positive n i
  have dp:0<d:=by dsimp [d,den];exact_mod_cast positive n (i+1)
  have hp:0<h:=by dsimp [h];positivity
  have mp:0<M:=by dsimp [M];positivity
  have bound:1/(h*b^2)+1/M+1/(h*d^2)≤1/(b*d) := height_reversal_budget hf none rev
  field_simp [bp.ne',dp.ne',hp.ne',mp.ne'] at bound
  have good:M*(b^2+d^2)+h*(b*d)^2 ≤ h*b*d*M:=by linarith only [bound]
  dsimp [M,b,d,h] at good
  unfold denominatorBudget
  exact_mod_cast good

theorem reversed_of_birth {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (hit:∃ n j,birthResidualTest n j) :
    reversedRow := by
  obtain ⟨x,half,fx,li⟩:=(exceptional_iff_birth_residual hf).mpr hit
  obtain ⟨l,r⟩:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf half fx)
  obtain ⟨down,up⟩:=liouville_forces_inward hf half fx (fun e=>excludes_liouville half.1 e li)
  obtain ⟨a,la,ax,fa⟩:=down _ l
  obtain ⟨b,xb,br,fb⟩:=up _ r
  exact (row_iff_graph hf).mpr ⟨a,b,la,ax.trans xb,br,fa,fb⟩

theorem reversed_iff_birth_or_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) :
    reversedRow ↔ (∃ n j,birthResidualTest n j) ∨ (∃ n i,reversedEdge n i ∧ denominatorBudget n i) := by
  constructor
  · intro row
    by_cases hit:∃ n j,birthResidualTest n j
    · exact Or.inl hit
    · obtain ⟨n,i,rev⟩:=integer_row_adjacent.mp row
      exact Or.inr ⟨n,i,rev,ordinary_budget hf (fun e=>hit ((exceptional_iff_birth_residual hf).mp e)) rev⟩
  · rintro (birth|⟨n,i,rev,_⟩)
    · exact reversed_of_birth hf birth
    · exact integer_row_adjacent.mpr ⟨n,i,rev⟩

#print axioms ordinary_budget
#print axioms reversed_of_birth
#print axioms reversed_iff_birth_or_budget
end MinkowskiSeparation.MixedGrowth.Chords


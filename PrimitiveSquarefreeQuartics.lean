import QuarticSquarefreeProducts
import Mathlib.Data.Nat.Squarefree
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology
noncomputable section

def quarticSquarefree (x y:ℕ):Prop:=Squarefree (x^4+y^4)
def throughSquares (B:ℕ):ℕ→ℕ→Prop:=avoidSquares B.primesLE.toList

theorem through_squares_iff (B x y:ℕ):throughSquares B x y ↔
    ∀p:ℕ,p.Prime → p ≤ B → ¬p^2∣x^4+y^4:=by
  have mem (s:List ℕ):avoidSquares s x y ↔ ∀p∈s,squareAvoid p x y:=by
    induction s with
    | nil=>simp [avoidSquares]
    | cons p s ih=>simp [avoidSquares,ih]
  rw [throughSquares,mem]
  simp only [mem_toList,Nat.mem_primesLE,squareAvoid]
  constructor
  · exact fun h p hp fit=>h p ⟨fit,hp⟩
  · exact fun h p ⟨fit,hp⟩=>h p hp fit

theorem through_square_limit (B:ℕ):Tendsto (conditionalFraction (throughSquares B)) atTop (𝓝 (squarePartial B)):=by
  let s:=B.primesLE.toList
  have pr:∀p∈s,p.Prime:=fun p m=>(Nat.mem_primesLE.mp (mem_toList.mp m)).2
  have exact_:=finite_squarefree_product s B.primesLE.nodup_toList pr
  have lim:=coprime_residue_equidistribution (prime_product_positive _ pr) (avoid_squares_stable s)
  rw [exact_] at lim
  simpa only [s,Finset.prod_map_toList,squarePartial,throughSquares] using lim

theorem conditional_fraction_mono {P Q:ℕ→ℕ→Prop} (sub:∀x y,P x y→Q x y) (H:ℕ):
    conditionalFraction P H ≤ conditionalFraction Q H:=by
  let map:Census H (shiftedHit P)→Census H (shiftedHit Q):=fun z=>⟨z.val,z.property.1,sub _ _ z.property.2⟩
  have inj:Function.Injective map:=fun _ _ e=>Subtype.ext (congrArg (fun z:Census H (shiftedHit Q)=>z.val) e)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective map inj) (Nat.cast_nonneg _)

theorem square_approximation (B H:ℕ):conditionalFraction quarticSquarefree H ≤ conditionalFraction (throughSquares B) H ∧
    conditionalFraction (throughSquares B) H-conditionalFraction quarticSquarefree H ≤ conditionalFraction (largePrimeSquare B) H:=by
  have sub (x y:ℕ) (h:quarticSquarefree x y):throughSquares B x y:=by
    apply (through_squares_iff ..).mpr
    intro p hp _ dv
    exact Nat.squarefree_iff_prime_squarefree.mp h p hp (by simpa only [sq] using dv)
  refine ⟨conditional_fraction_mono sub H,?_⟩
  rw [←conditional_difference sub]
  apply conditional_fraction_mono
  intro x y hit
  have h:¬(∀p:ℕ,p.Prime → ¬p*p∣x^4+y^4):=fun e=>hit.2 (Nat.squarefree_iff_prime_squarefree.mpr e)
  push Not at h
  obtain ⟨p,hp,div⟩:=h
  have dv:p^2∣x^4+y^4:=by simpa only [sq] using div
  exact ⟨p,by by_contra! cap;exact (through_squares_iff B x y).mp hit.1 p hp cap dv,hp,dv⟩

theorem primitive_squarefree_quartic_density:Tendsto (conditionalFraction quarticSquarefree) atTop (𝓝 quarticSquarefreeDensity):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  have eps:0<ε/4:=by positivity
  obtain ⟨B₀,bigB⟩:=Metric.tendsto_atTop.mp square_partial_limit (ε/4) eps
  obtain ⟨b,far⟩:=exists_nat_gt (64/ε)
  let B:=max 1 (max B₀ b)
  have bp:0<B:=by dsimp [B];omega
  have br:0<(B:ℝ):=by exact_mod_cast bp
  have frac:16/(B:ℝ)<ε/4:=by
    have hl:(b:ℝ) ≤ B:=by exact_mod_cast (show b ≤ B by dsimp [B];omega)
    have hb:64< (B:ℝ)*ε:=(div_lt_iff₀ ep).mp (far.trans_le hl)
    apply (div_lt_iff₀ br).mpr
    nlinarith only [hb]
  have appr:=bigB B (by dsimp [B];omega)
  obtain ⟨H₀,finite_⟩:=Metric.tendsto_atTop.mp (through_square_limit B) (ε/4) eps
  obtain ⟨H₁,tail⟩:=eventually_atTop.mp (eventual_square_tail B bp eps)
  refine ⟨max H₀ H₁,?_⟩
  intro H large
  have bounds:=square_approximation B H
  have ta:=tail H (by omega)
  have fi:=finite_ H (by omega)
  rw [Real.dist_eq,abs_lt] at appr fi ⊢
  constructor <;> linarith only [appr.1,appr.2,fi.1,fi.2,bounds.1,bounds.2,ta,frac,ep]

#print axioms through_square_limit
#print axioms square_approximation
#print axioms primitive_squarefree_quartic_density
#print axioms square_density_lower
end
end PowerfulEuclid.EqualityCase


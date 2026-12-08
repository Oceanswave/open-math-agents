import QuarticSquarefreeOutside
namespace PowerfulEuclid.EqualityCase
open Filter Finset
open scoped Topology
noncomputable section

private theorem avoid_iff (s:List ℕ) (x y:ℕ):avoidSquares s x y ↔ ∀p∈s,squareAvoid p x y:=by
  induction s with
  | nil=>simp [avoidSquares]
  | cons p s ih=>simp [avoidSquares,ih]

theorem off_truncation_error {m:ℕ} (mp:0 < m) (P:ℕ→ℕ→Prop) (B H:ℕ):
    conditionalFraction (offSquareCondition m P) H ≤ conditionalFraction (offTruncated m B P) H ∧
    conditionalFraction (offTruncated m B P) H-conditionalFraction (offSquareCondition m P) H ≤
      conditionalFraction (largePrimeSquare B) H:=by
  have sub (x y:ℕ) (hit:offSquareCondition m P x y):offTruncated m B P x y:=by
    refine ⟨hit.1,(avoid_iff ..).mpr ?_⟩
    intro p mem
    obtain ⟨small,out⟩:=mem_sdiff.mp (mem_toList.mp mem)
    have hp:=(Nat.mem_primesLE.mp small).2
    exact hit.2 p hp (fun d=>out (Nat.mem_primeFactors.mpr ⟨hp,d,mp.ne'⟩))
  refine ⟨conditional_fraction_mono sub H,?_⟩
  rw [←conditional_difference sub]
  apply conditional_fraction_mono
  rintro x y ⟨inB,bad⟩
  have no:¬∀p:ℕ,p.Prime → ¬p∣m → squareAvoid p x y:=fun e=>bad ⟨inB.1,e⟩
  push Not at no
  obtain ⟨p,hp,out,bad⟩:=no
  have large:B<p:=by
    by_contra! small
    exact bad ((avoid_iff ..).mp inB.2 p (mem_toList.mpr (mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨small,hp⟩,fun mem=>out (Nat.dvd_of_mem_primeFactors mem)⟩)))
  exact ⟨p,large,hp,not_not.mp bad⟩

theorem prescribed_squarepart_density {m:ℕ} (mp:0 < m) {P:ℕ→ℕ→Prop} (per:Stable m P):
    Tendsto (conditionalFraction (offSquareCondition m P)) atTop
      (𝓝 (primitiveResidueRate m P*(quarticSquarefreeDensity/localAvoidance m))):=by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  have eps:0<ε/4:=by positivity
  have part:=(off_partial_limit m).const_mul (primitiveResidueRate m P)
  obtain ⟨B₀,bigB⟩:=Metric.tendsto_atTop.mp part (ε/4) eps
  obtain ⟨b,far⟩:=exists_nat_gt (64/ε)
  let B:=max 1 (max B₀ b)
  have bp:0 < B:=by dsimp [B];omega
  have br:0 < (B:ℝ):=by exact_mod_cast bp
  have frac:16/(B:ℝ)<ε/4:=by
    have hl:(b:ℝ) ≤ B:=by exact_mod_cast (show b ≤ B by dsimp [B];omega)
    have hb:64< (B:ℝ)*ε:=(div_lt_iff₀ ep).mp (far.trans_le hl)
    apply (div_lt_iff₀ br).mpr
    nlinarith only [hb]
  have appr:=bigB B (by dsimp [B];omega)
  obtain ⟨H₀,finite_⟩:=Metric.tendsto_atTop.mp (off_truncated_limit mp per B) (ε/4) eps
  obtain ⟨H₁,tail⟩:=eventually_atTop.mp (eventual_square_tail B bp eps)
  refine ⟨max H₀ H₁,?_⟩
  intro H large
  have bounds:=off_truncation_error mp P B H
  have ta:=tail H (by omega)
  have fi:=finite_ H (by omega)
  rw [Real.dist_eq,abs_lt] at appr fi ⊢
  constructor <;> linarith only [appr.1,appr.2,fi.1,fi.2,bounds.1,bounds.2,ta,frac,ep]

#print axioms off_truncation_error
#print axioms prescribed_squarepart_density
end
end PowerfulEuclid.EqualityCase


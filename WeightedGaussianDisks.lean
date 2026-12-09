import GaussianHeckeIdentity
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

noncomputable def disk (N:ℕ):Finset GaussianInt:=(range (N+1)).biUnion shell

theorem mem_disk {z:GaussianInt} {N:ℕ}:z∈disk N ↔ z.norm ≤ (N:ℤ) ∧ normalized z:=by
  rw [disk,mem_biUnion]
  constructor
  · rintro ⟨i,r,S⟩
    obtain ⟨H,U⟩:=mem_shell.mp S
    have K:=mem_range.mp r
    exact ⟨by omega,U⟩
  · rintro ⟨H,U⟩
    have non:=GaussianInt.norm_nonneg z
    exact ⟨z.norm.toNat,mem_range.mpr (by omega),mem_shell.mpr ⟨by omega,U⟩⟩

theorem real_coefficient (n:ℕ):(baseCurve ℚ).LFunction n=∑z∈shell n,z.re:=by
  let proj:GaussianInt→+ℤ:={toFun:=Zsqrtd.re,map_zero':=rfl,map_add':=fun _ _=>rfl}
  have E:=congrArg proj (lattice_coefficient n)
  unfold coefficient at E
  rw [map_sum] at E
  exact E.symm

theorem weighted_disk (w:ℕ→ℤ) (N:ℕ):
    ∑n∈range (N+1),w n*(baseCurve ℚ).LFunction n=∑z∈disk N,w z.norm.toNat*z.re:=by
  classical
  have sep:Set.PairwiseDisjoint (↑(range (N+1)):Set ℕ) shell:=by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z I J
    have A:=(mem_shell.mp I).1
    have B:=(mem_shell.mp J).1
    exact ne (by omega)
  rw [disk,sum_biUnion sep]
  apply sum_congr rfl
  intro n _
  rw [real_coefficient,mul_sum]
  apply sum_congr rfl
  intro z Z
  rw [(mem_shell.mp Z).1,Int.toNat_natCast]

#print axioms real_coefficient
#print axioms weighted_disk
end PowerfulEuclid.CoefficientGrowth.GaussianShells

import PrimitivePhaseLock
import Mathlib.FieldTheory.Finite.Basic
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

theorem phase_double {r:ℕ} (odd:Odd r) (c:ℕ):2*nextPhase r c=c+(c%2)*r:=by
  have p:r%2=1:=by obtain ⟨j,E⟩:=odd;omega
  have q:(c+c%2*r)%2=0:=by rw [Nat.add_mod,Nat.mul_mod,p];omega
  unfold nextPhase
  omega

theorem phase_iterate {r:ℕ} (odd:Odd r) (n c:ℕ):
    2^n*((nextPhase r)^[n] c) ≡ c [MOD r]:=by
  induction n generalizing c with
  | zero=>simp;exact Nat.ModEq.refl _
  | succ n ih=>
    have next:2*nextPhase r c ≡ c [MOD r]:=by
      change (2*nextPhase r c)%r=c%r
      rw [phase_double odd];simp
    rw [Function.iterate_succ_apply,pow_succ']
    simpa only [Nat.mul_assoc] using ((ih (nextPhase r c)).mul_left 2).trans next

theorem phase_iterate_lt {r:ℕ} (odd:Odd r) (n c:ℕ) (small:c<r):((nextPhase r)^[n] c)<r:=by
  induction n with
  | zero=>exact small
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    have D:=phase_double odd (((nextPhase r)^[n]) c)
    rcases Nat.mod_two_eq_zero_or_one (((nextPhase r)^[n]) c) with h|h <;> rw [h] at D <;> omega

theorem phase_period {r:ℕ} (odd:Odd r) (c:ℕ) (small:c<r):((nextPhase r)^[r.totient]) c=c:=by
  have cp:Nat.Coprime 2 r:=Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨j,E⟩:=odd;omega)
  have ret:=Nat.ModEq.pow_totient cp
  have rep:=phase_iterate odd r.totient c
  have norm:=ret.mul_right (((nextPhase r)^[r.totient]) c)
  have H:((nextPhase r)^[r.totient]) c ≡ c [MOD r]:=by simpa using norm.symm.trans rep
  change ((nextPhase r)^[r.totient] c)%r=c%r at H
  rwa [Nat.mod_eq_of_lt (phase_iterate_lt odd _ _ small),Nat.mod_eq_of_lt small] at H

#print axioms phase_iterate
#print axioms phase_period
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

import ModSixteenPrimeDivisors
import FactoredHypotenuseSearch
namespace PowerfulEuclid.CongruentFilter

theorem norm_quartic_square_residue {u v p x:ℕ} {sg:ℤ} (co:u.Coprime v)
    (xp:0<x) (xo:x%2=1) (sign:sg=1 ∨ sg= -1)
    (eq:(u:ℤ)^4+4*v^4+12*sg*u^2*v^2=p*x^2):x^2%16=1:=by
  apply square_residue_of_factors xp.ne'
  intro q prime div
  have two:q≠2:=by rintro rfl;omega
  let:Fact q.Prime:=⟨prime⟩
  apply (ZMod.exists_sq_eq_two_iff two).mp
  have z:(x:ZMod q)=0:=(ZMod.natCast_eq_zero_iff ..).mpr div
  have E:(u:ZMod q)^4+4*v^4+12*(sg:ZMod q)*u^2*v^2=0:=by
    have h:=congrArg (fun z:ℤ=>(z:ZMod q)) eq
    push_cast at h;simpa [z] using h
  have V:(v:ZMod q)≠0:=by
    intro h
    have U:(u:ZMod q)=0:=by simpa [h] using E
    have g:=Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp U) ((ZMod.natCast_eq_zero_iff ..).mp h)
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    exact prime.ne_one g
  have T:(2:ZMod q)≠0:=by
    change ((2:ℕ):ZMod q)≠0
    intro h
    have d:q∣2:=(ZMod.natCast_eq_zero_iff 2 q).mp h
    exact two ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left prime.ne_one)
  have Four:(4:ZMod q)≠0:=by
    have h:=mul_ne_zero T T
    norm_num at h ⊢;exact h
  refine ⟨((u:ZMod q)^2+6*sg*v^2)/(4*v^2),?_⟩
  field_simp [Four,V]
  rcases sign with rfl|rfl <;> push_cast at E ⊢ <;> linear_combination -E

theorem quartic_residue16 {u v p x:ℕ} {sg:ℤ} (uo:u%2=1)
    (xs:x^2%16=1) (sign:sg=1 ∨ sg= -1 ∧ v%2=0)
    (eq:(u:ℤ)^4+4*v^4+12*sg*u^2*v^2=p*x^2):p%16=1:=by
  have X:((x:ZMod 16)^2)=1:=by
    have g:((x^2:ℕ):ZMod 16)=((1:ℕ):ZMod 16):=(ZMod.natCast_eq_natCast_iff ..).mpr xs
    simpa using g
  have E:=congrArg (fun z:ℤ=>(z:ZMod 16)) eq
  push_cast at E
  rw [X,mul_one] at E
  have tab:∀i j:Fin 16,i.val%2=1 → (∀ s:Fin 2,(s.val=0 ∨ j.val%2=0) →
      (i.val:ZMod 16)^4+4*(j.val:ZMod 16)^4+
        12*(if s.val=0 then (1:ZMod 16) else -1)*i.val^2*j.val^2=1):=by decide +kernel
  let i:Fin 16:=⟨u%16,Nat.mod_lt _ (by decide)⟩
  let j:Fin 16:=⟨v%16,Nat.mod_lt _ (by decide)⟩
  have I:(i.val:ZMod 16)=u:=by dsimp[i];simp
  have J:(j.val:ZMod 16)=v:=by dsimp[j];simp
  have U:i.val%2=1:=by dsimp[i];omega
  have P:(p:ZMod 16)=1:=by
    rw [←E]
    rcases sign with rfl|⟨rfl,even⟩
    · simpa [I,J] using tab i j U 0 (Or.inl rfl)
    · have even':j.val%2=0:=by dsimp[j];omega
      simpa [I,J] using tab i j U 1 (Or.inr even')
  exact (ZMod.natCast_eq_natCast_iff p 1 16).mp P

#print axioms norm_quartic_square_residue
#print axioms quartic_residue16
end PowerfulEuclid.CongruentFilter

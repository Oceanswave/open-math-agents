import HypotenuseProgression
namespace PowerfulEuclid.CongruentFilter

theorem numerator_coprime {n x y z:ℕ} (sf:Squarefree n) (co:y.Coprime x)
    (eq:z^2+n*x^2=y^2):n.Coprime y:=by
  apply Nat.coprime_of_dvd
  intro p pp pn py
  have py2:p^2 ∣ y^2:=pow_dvd_pow_of_dvd py 2
  have py':p∣y^2:=dvd_pow py (by decide)
  have pd:p∣n*x^2:=dvd_mul_of_dvd_left pn _
  have pz':p∣z^2:=(Nat.dvd_add_iff_left pd).mpr (eq ▸ py')
  have pz:p∣z:=pp.dvd_of_dvd_pow pz'
  have pz2:p^2∣z^2:=pow_dvd_pow_of_dvd pz 2
  have both:p^2∣n*x^2:=(Nat.dvd_add_iff_right pz2).mpr (eq ▸ py2)
  have px: p.Coprime x:=Nat.Coprime.of_dvd_left py co
  exact Nat.squarefree_iff_prime_squarefree.mp sf p pp (by simpa only [pow_two] using ((px.pow_left 2).pow_right 2).dvd_of_dvd_mul_right both)

theorem principal_cover_iff {b:ℕ} (bp:0<b) (sf:Squarefree (2*b)):
    represented b ↔ diagonal (2*b) 1 1 1:=by
  constructor
  · intro rep
    obtain ⟨x,y,z,w,xp,zp,co,lo,hi⟩:=(triangle_progression bp).mp ((integral_parameter bp).mpr rep)
    have num:=numerator_coprime sf co lo
    refine ⟨x,y,z,w,by positivity,by positivity,?_,?_,?_⟩
    · simp only [one_mul]
      exact (num.mul_left (co.symm.pow_left 2)).pow_right 2
    · simpa [add_comm] using lo
    · simpa [add_comm] using hi
  · intro d
    exact (diagonal_iff sf).mpr ⟨2*b,1,1,1,by simp,d⟩

theorem progression_parity {b x y z w:ℕ} (odd:b%2=1) (cop:y.Coprime x)
    (lo:z^2+2*b*x^2=y^2) (hi:y^2+2*b*x^2=w^2):
    x%2=0 ∧ y%2=1 ∧ z%2=1 ∧ w%2=1:=by
  have mod_low:=congrArg (fun n:ℕ=>n%4) lo
  have eqb:2*b%4=2:=by omega
  have sq4 (a:ℕ):a^2%4=a%2:=by
    rw [pow_two,Nat.mul_mod]
    have h:=Nat.mod_lt a (by decide : 0<4)
    have v:a%4%2=a%2:=by omega
    interval_cases a%4 <;> omega
  rw [Nat.add_mod,Nat.mul_mod (2*b),eqb,sq4,sq4,sq4] at mod_low
  have even:x%2=0:=by omega
  have y1:y%2=1:=by
    by_contra! h
    have d:2∣y.gcd x:=Nat.dvd_gcd (by omega) (by omega)
    change y.gcd x=1 at cop
    rw [cop] at d;omega
  have mod_hi:=congrArg (fun n:ℕ=>n%4) hi
  rw [Nat.add_mod,Nat.mul_mod (2*b),eqb,sq4,sq4,sq4] at mod_hi
  exact ⟨even,y1,by omega,by omega⟩

#print axioms numerator_coprime
#print axioms principal_cover_iff
#print axioms progression_parity
end PowerfulEuclid.CongruentFilter

import PrimitiveRecursion
open private MinkowskiSeparation.Strong.question_laws from ResidualIntegerGap
namespace MinkowskiSeparation.Strong
open MinkowskiLocalSlopes.Mesh.Orbit

def primitive_tail := ∃ B:ℕ, ∀ u v:ℕ,0<u → 0<v → u.Coprime v → B<u+v → tailGap u v

private theorem pull_coprime {u v:ℕ} (cop:(numerator u v).Coprime (denominator u v)) :
    u.Coprime v := by
  change u.gcd v=1
  apply Nat.dvd_one.mp
  rw [←show (numerator u v).gcd (denominator u v)=1 from cop]
  apply Nat.dvd_gcd
  · exact dvd_add ((Nat.gcd_dvd_left u v).trans (dvd_mul_left u terminal.a))
      ((Nat.gcd_dvd_right u v).trans (dvd_mul_left v terminal.c))
  · exact dvd_add ((Nat.gcd_dvd_left u v).trans (dvd_mul_left u terminal.b))
      ((Nat.gcd_dvd_right u v).trans (dvd_mul_left v terminal.d))

theorem primitive_equivalence : OMA.R_oeis_a048820_R1_H3_R11.H1 ↔ primitive_tail := by
  constructor
  · intro full
    obtain ⟨B,all⟩:=residual_equivalence.mp full
    exact ⟨B,fun u v hu hv _ high=>all u v hu hv high⟩
  · rintro ⟨B,clear⟩ Q hQ
    let D:=max terminal.b terminal.d
    refine ⟨2^(D*B),?_⟩
    intro p q high l r
    change separates p q (Q p q)
    rw [unique_recursion hQ]
    by_contra bad
    have qp : 0<q:=by omega
    let g:=p.gcd q
    let a:=p/g
    let b:=q/g
    have gp : 0<g:=Nat.gcd_pos_of_pos_right p qp
    have pa : a*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have qb : b*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have cop : a.Coprime b:=Nat.coprime_div_gcd_div_gcd gp
    rw [←pa,←qb] at l r bad
    have low : 27549*b<65536*a:=Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using l : (27549*b)*g<(65536*a)*g)
    have up : 65536*a<27550*b:=Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using r : (65536*a)*g<(27550*b)*g)
    have reduced : ¬separates a b (question a b):=fun h=>bad (scale_separates gp h)
    have size:=(scaled_failure gp low up bad).2
    rw [qb] at size
    have close : let z:=question a b
        b*(z.1*b)<2^z.2+b*(a*2^z.2) ∧ b*(a*2^z.2)<2^z.2+b*(z.1*b):=
      ⟨lt_of_not_ge (fun e=>reduced (Or.inl e)),lt_of_not_ge (fun e=>reduced (Or.inr e))⟩
    obtain ⟨_,⟨u,v,hu,hv,au,bv⟩,_⟩:=natural_witness_cell MinkowskiSeparation.Strong.question_laws low up close
    change a=numerator u v at au
    change b=denominator u v at bv
    rw [au,bv] at cop reduced
    have big : B<u+v:=by
      by_contra! small
      have ll:=Nat.mul_le_mul_right u (le_max_left terminal.b terminal.d)
      have rr:=Nat.mul_le_mul_right v (le_max_right terminal.b terminal.d)
      have cap:=Nat.mul_le_mul_left D small
      rw [Nat.mul_add] at cap
      change terminal.b*u≤D*u at ll
      change terminal.d*v≤D*v at rr
      change b=terminal.b*u+terminal.d*v at bv
      have bound : b≤D*B:=by omega
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) bound)) (high.trans size)
    exact reduced ((tail_exact MinkowskiSeparation.Strong.question_laws hu hv).mpr
      (clear u v hu hv (pull_coprime cop) big))
#print axioms primitive_equivalence
end MinkowskiSeparation.Strong


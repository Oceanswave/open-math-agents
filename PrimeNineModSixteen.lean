import PrincipalPrimeDescent
import DiagonalPrimeObstructions
namespace PowerfulEuclid.CongruentFilter

/-- Lur'e and Poretsky, Theorem 2.1, in integral half-angle coordinates. -/
theorem prime_nine_mod_sixteen {p:ℕ} (pr:p.Prime) (nine:p%16=9):¬represented p:=by
  have m:p%8=1:=by omega
  have bound:41≤p:=by
    by_contra! small
    rcases (show p=9 ∨ p=25 by omega) with rfl|rfl <;> norm_num at pr
  have sf:Squarefree (2*p):=(Nat.squarefree_mul ((Nat.coprime_two_left).mpr (Nat.odd_iff.mpr (by omega)))).mpr
    ⟨Nat.prime_two.squarefree,pr.squarefree⟩
  have exclude:∀v:ℕ,¬normalAt p v:=by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih=>
      rintro ⟨u,up,uv,co,odd,sq⟩
      obtain ⟨x,y,z,w,vo,minus,choice⟩:=primitive_prime_assignments pr m sf up uv co odd sq
      rcases choice with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
      · obtain ⟨V,lt,norm⟩:=principal_descent bound up uv a b c d
        exact ih V lt norm
      · have q:=prime_middle_square up uv co odd minus a b c d
        omega
      · have q:=prime_lower_square pr up uv co vo odd minus a b c d
        omega
      · have q:=prime_upper_square up uv co vo odd minus a b c d
        omega
  intro rep
  obtain ⟨u,v,up,uv,co,sq⟩:=rep
  obtain ⟨V,_,h⟩:=normalize_with_bound up uv co sq
  exact exclude V h

theorem no_triangle_twice_prime {p:ℕ} (pr:p.Prime) (nine:p%16=9):¬triangle p:=
  fun h=>prime_nine_mod_sixteen pr nine ((integral_parameter pr.pos).mp h)

#print axioms prime_nine_mod_sixteen
#print axioms no_triangle_twice_prime
end PowerfulEuclid.CongruentFilter


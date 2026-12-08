import MinimumMultiplierFactors
namespace PowerfulEuclid.EqualityCase.MinimumMultiplier
open PowerfulEuclid.Three.Directions

theorem classify_bounded_multiples {x y:ℕ} (xp:0<x) (yp:0<y) (cop:x.Coprime y)
    (div:minimum∣x^4+y^4) (cap:x^4+y^4 ≤ minimum*nextT):classified x y:=by
  have upper {v:ℕ} (small:v^4 ≤ minimum*nextT):v≤boxH:=by
    by_contra! larger
    have bad:minimum*nextT<(boxH+1)^4:=by decide +kernel
    exact bad.not_ge ((Nat.pow_le_pow_left larger 4).trans small)
  have xh:x≤boxH:=upper (by omega)
  have yh:y≤boxH:=upper (by omega)
  obtain ⟨r,lt,root,line⟩:=PowerfulLattice.fourth_root_slope (by decide : 0 < minimum) cop div
  have mem:=rootList_complete r root
  rw [Nat.mod_eq_of_lt lt] at mem
  obtain ⟨v,member,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp verified_roots r mem)
  obtain ⟨a,c⟩:=v
  have accepted:=List.all_eq_true.mp verified_directions (a,c) member
  change decide (0<a ∧ boxH*(a+c) < minimum ∧
    ((a/a.gcd c)^4+(c/a.gcd c)^4 ≤ minimum*nextT → classified (a/a.gcd c) (c/a.gcd c)))=true at accepted
  obtain ⟨ap,size,safe⟩:=of_decide_eq_true accepted
  obtain ⟨A,C⟩:=normalized ap xp cop (collinear ap yp size xh yh line ok)
  rw [A,C] at safe
  exact safe cap

theorem least_nontrivial_multiplier {x y t:ℕ} (xp:0<x) (yp:0<y) (cop:x.Coprime y)
    (nontrivial:1<t) (eq:x^4+y^4=minimum*t):nextT ≤ t ∧
    (t=nextT ↔ ((x=nextX ∧ y=nextY) ∨ (x=nextY ∧ y=nextX))):=by
  have minp:0 < minimum:=by decide
  have neq:x^4+y^4≠minimum:=by
    rw [eq]
    have hi:=Nat.mul_lt_mul_of_pos_left nontrivial minp
    simpa using ne_of_gt hi
  have value:((x=nextX ∧ y=nextY) ∨ (x=nextY ∧ y=nextX)) → t=nextT:=by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Nat.eq_of_mul_eq_mul_left minp (eq.symm.trans next_attained.2.2.2.2.1)
    · rw [Nat.add_comm] at eq
      exact Nat.eq_of_mul_eq_mul_left minp (eq.symm.trans next_attained.2.2.2.2.1)
  have small (bound:t≤nextT):((x=nextX ∧ y=nextY) ∨ (x=nextY ∧ y=nextX)):=by
    have cap:=eq.trans_le (Nat.mul_le_mul_left minimum bound)
    exact (classify_bounded_multiples xp yp cop ⟨t,eq⟩ cap).resolve_left neq
  exact ⟨by by_contra! low;exact low.ne (value (small low.le)),⟨fun e=>small e.le,value⟩⟩

#print axioms classify_bounded_multiples
#print axioms least_nontrivial_multiplier
end PowerfulEuclid.EqualityCase.MinimumMultiplier


import CubeReady
namespace PowerfulEuclid.Cube.Sieve

def product : ℕ → ℕ → ℕ
  | 0, s => let p:=8*s+1; if p ≤ 600000 ∧ p.Prime then p else 1
  | d+1,s => if 75000 < s then 1 else product d s * product d (s+2^d)

theorem divisor {p : ℕ} (hp : p.Prime) (d s : ℕ) : p ∣ product d s ↔
    p ≤ 600000 ∧ ∃ i, s ≤ i ∧ i < s+2^d ∧ p=8*i+1 := by
  induction d generalizing s with
  | zero =>
    simp only [product,pow_zero]
    split
    next pass =>
      rw [Nat.prime_dvd_prime_iff_eq hp pass.2]
      constructor
      · rintro rfl;exact ⟨pass.1,s,le_rfl,by omega,rfl⟩
      · rintro ⟨_,i,l,r,eq⟩;omega
    next fail =>
      constructor
      · intro dvd;exact (not_le_of_gt hp.one_lt (Nat.le_of_dvd (by decide) dvd)).elim
      · rintro ⟨lo,i,l,r,eq⟩
        have same : i=s := by omega
        subst i;subst p;exact (fail ⟨lo,hp⟩).elim
  | succ d ih =>
    rw [product]
    split
    next big =>
      constructor
      · intro dvd;exact (not_le_of_gt hp.one_lt (Nat.le_of_dvd (by decide) dvd)).elim
      · rintro ⟨lo,i,l,r,eq⟩;omega
    next =>
      rw [hp.dvd_mul,ih,ih,pow_succ]
      constructor
      · rintro (⟨lo,i,l,r,eq⟩|⟨lo,i,l,r,eq⟩) <;> exact ⟨lo,i,by omega,by omega,eq⟩
      · rintro ⟨lo,i,l,r,eq⟩
        by_cases inside : i < s+2^d
        · exact Or.inl ⟨lo,i,l,inside,eq⟩
        · exact Or.inr ⟨lo,i,by omega,by omega,eq⟩

theorem square_free (d s : ℕ) : Squarefree (product d s) := by
  induction d generalizing s with
  | zero =>
    rw [product];split
    next h => exact h.2.squarefree
    next => exact squarefree_one
  | succ d ih =>
    rw [product];split
    next => exact squarefree_one
    next =>
      apply (Nat.squarefree_mul _).mpr ⟨ih _,ih _⟩
      apply Nat.coprime_of_dvd
      intro q prime left right
      obtain ⟨_,i,il,ir,ei⟩ := (divisor prime d s).mp left
      obtain ⟨_,j,jl,jr,ej⟩ := (divisor prime d (s+2^d)).mp right
      omega

def guard (P q : ℕ) :=
  let g:=Nat.gcd q P
  if q%(g*g)≠0 then 0 else Nat.gcd (q/(g*g)) g

theorem guarded {P q e k : ℕ} (sq : Squarefree P) (pr : e.Prime) (inside : e∣P) (eq : q=e^3*k^2) :
    e ∣ guard P q ∧ guard P q≠0 := by
  let g := Nat.gcd q P
  have pp : 0 < P := Nat.pos_of_ne_zero sq.ne_zero
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ pp
  have gf : Squarefree g := sq.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have eg : e∣g := Nat.dvd_gcd (eq ▸ (dvd_pow_self _ (by decide : 3≠0)).trans (dvd_mul_right _ _)) inside
  have divides : q ∣ (e*k)^3 := ⟨k,by rw [eq];ring⟩
  have divG : g∣e*k := (gf.dvd_pow_iff_dvd (by decide : 3≠0)).mp ((Nat.gcd_dvd_left _ _).trans divides)
  obtain ⟨t,wt⟩ := divG
  have rep : q=(g*g)*(e*t^2) := by
    calc
      q=e*(e*k)^2 := by rw [eq];ring
      _=_ := by rw [wt];ring
  have mod : q%(g*g)=0 := Nat.mod_eq_zero_of_dvd ⟨_,rep⟩
  have val : q/(g*g)=e*t^2 := by rw [rep,Nat.mul_div_cancel_left _ (Nat.mul_pos gp gp)]
  change e ∣ (if q%(g*g)≠0 then 0 else Nat.gcd (q/(g*g)) g) ∧ _
  simp only [guard,show Nat.gcd q P=g from rfl,mod,ne_eq,not_true_eq_false,if_false,val]
  exact ⟨Nat.dvd_gcd (dvd_mul_right _ _) eg,(Nat.gcd_pos_of_pos_right _ gp).ne'⟩

end PowerfulEuclid.Cube.Sieve


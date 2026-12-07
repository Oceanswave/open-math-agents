import RationalOrbit
open private MinkowskiLocalSlopes.Mesh.Orbit.small_denom from DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

theorem fib_mesh (n j : ℕ) :
    (vertex n j).2≤Nat.fib (n+2) ∧ (vertex n (j+1)).2≤Nat.fib (n+2) ∧
    (vertex n j).2+(vertex n (j+1)).2≤Nat.fib (n+3) := by
  induction n generalizing j with
  | zero=>simp only [vertex];split <;> split <;> decide
  | succ n ih=>
    obtain ⟨a,b,ab⟩:=ih (j/2)
    have fibStep : Nat.fib (n+4)=Nat.fib (n+2)+Nat.fib (n+3) := Nat.fib_add_two (n:=n+2)
    have up : Nat.fib (n+2)≤Nat.fib (n+3) := Nat.fib_le_fib_succ (n:=n+2)
    change _≤Nat.fib (n+3) ∧ _≤Nat.fib (n+3) ∧ _≤Nat.fib (n+4)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega

theorem denominator_growth {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k t u : ℕ} (odd : k%2=1)
    (fit : k≤2^m) (given : f ((k:ℝ)/2^m)=(u:ℝ)/2^t) :
    2^m≤Nat.fib (t+2) := by
  have pos : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one pos).mpr (by exact_mod_cast fit)⟩
  have eq:=dyadic_fiber hf mem t u given
  have vpos : (0:ℝ)<(vertex t u).2 := by exact_mod_cast positive t u
  have cross:=(div_eq_div_iff pos.ne' vpos.ne').mp eq
  have nc : k*(vertex t u).2=(vertex t u).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left m
  have dv : 2^m∣k*(vertex t u).2 := nc ▸ dvd_mul_left _ _
  exact (Nat.le_of_dvd (positive t u) (cop.dvd_of_dvd_mul_left dv)).trans (fib_mesh t u).1

theorem proper_code {p q : ℕ} (hp : 0<p) (lt : p<q) :
    (question p q).1%2=1 ∧ 0<(question p q).2 ∧ (question p q).1<2^(question p q).2 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question.eq_def p q]
    simp only [if_neg hp.ne',if_neg (not_le.mpr lt)]
    split
    · rename_i low
      rcases lt_or_eq_of_le low with strict|edge
      · obtain ⟨odd,pos,fit⟩:=ih (q-p) (by omega) hp (by omega)
        dsimp only
        rw [pow_succ];omega
      · have same : q-p=p := by omega
        rw [same,question.eq_def p p]
        simp [hp.ne']
    · rename_i high
      obtain ⟨odd,pos,fit⟩:=ih p lt (show 0<2*p-q by omega) (by omega)
      let n:=(question (2*p-q) p).2
      have even : 2^n%2=0 := by
        have pos' : 0<n := pos
        obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero pos'.ne'
        rw [hj,pow_succ];omega
      dsimp only
      change (2^n+_)%2=1 ∧ 0<n+1 ∧ 2^n+_<2^(n+1)
      rw [pow_succ]
      dsimp [n] at even ⊢
      omega
end MinkowskiLocalSlopes.Mesh.Orbit


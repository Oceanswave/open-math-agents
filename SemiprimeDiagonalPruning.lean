import FiniteDiagonalWeights
import OddNegativeQuartic
namespace PowerfulEuclid.CongruentFilter
theorem weighted_lower_square {p u v x y z w:ℕ} (sf:Squarefree p) (splitWeight:∀ e f:ℕ,e*f=p → e%8=7 → f%8≠7) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=p*z^2) (d:v+u=w^2):p%16=1:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight c minus
  have wo:w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop:w.Coprime y:=coprime_square_roots (b ▸ d ▸ (quartic_coprimality uv co odd).2.2.2.1.symm)
  have gap:y^2+2*x^2=w^2:=by omega
  have lt:y<w:=by nlinarith only [show y^2<w^2 by omega]
  obtain ⟨r,s,rs,ro,W,X⟩:=twice_square_gap lt wo yo cop gap
  have q:r^4+4*s^4=p*z^2+12*r^2*s^2:=by nlinarith only [W,X,a,b,d,show v=p*z^2+u by omega]
  have iz:(r:ℤ)^4+4*s^4=p*z^2+12*r^2*s^2:=by exact_mod_cast q
  have E:(r:ℤ)^4+4*s^4+12*(-1:ℤ)*r^2*s^2=p*z^2:=by linarith only [iz]
  rcases Nat.mod_two_eq_zero_or_one s with se|so
  · exact quartic_residue16 ro (norm_quartic_square_residue rs (by omega) zo (Or.inr rfl) E) (Or.inr ⟨rfl,se⟩) E
  · exact (negative_weight_obstruction rs ro so sf splitWeight (x:=z) (by omega) (by linear_combination iz)).elim


def noSevenSplit (b:ℕ):Bool:=(factorPairs b).all fun (e,f)=>decide (e%8=7 → f%8≠7)

theorem concentrated_noncongruent {b q:ℕ} (big:41≤b) (nine:b%16=9) (qp:1<q)
    (sf:Squarefree (2*b)) (sb:Squarefree b) (divs:noSevenSplit b=true)
    (check:concentrated b q=true):¬represented b:=by
  have sep:∀e f:ℕ,e*f=b → e%8=7 → f%8≠7:=by
    intro e f ef
    exact of_decide_eq_true (List.all_eq_true.mp divs (e,f) (pair_mem (by omega) ef))
  have exclude:∀v:ℕ,¬normalAt b v:=by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih=>
      rintro ⟨u,up,uv,co,odd,sq⟩
      obtain ⟨A,B,C,D,x,y,z,w,ef,a,e,c,d⟩:=factors_given_witness sf up uv co odd sq
      let W:Weights:=⟨A,B,C,D⟩
      have member:W∈kernelWeights (2*b):=weights_mem (by omega) ef
      have first:=locally_possible (W:=W) (m:=8) (by decide) uv co odd a e c d
      have second:=locally_possible (W:=W) qp uv co odd a e c d
      have result:=List.all_eq_true.mp check W member
      simp only [first,second,Bool.not_true,Bool.false_or,List.contains_iff_mem] at result
      simp only [principalWeights,List.mem_cons,List.not_mem_nil,or_false] at result
      have minus:(v-u)%2=1:=by omega
      rcases result with eq|eq|eq|eq <;> change Weights.mk A B C D = _ at eq <;> cases eq
      · simp only [one_mul] at c d e
        obtain ⟨V,lt,norm⟩:=principal_descent big up uv a.symm e.symm c.symm d.symm
        exact ih V lt norm
      · simp only [one_mul] at c d
        have h:=prime_middle_square up uv co odd minus a.symm e.symm c.symm d.symm
        omega
      · simp only [one_mul] at d e
        have vo:v%2=1:=by omega
        have h:=weighted_lower_square sb sep up uv co vo odd minus a.symm e.symm c.symm d.symm
        omega
      · simp only [one_mul] at c e
        have vo:v%2=1:=by omega
        have h:=prime_upper_square up uv co vo odd minus a.symm e.symm c.symm d.symm
        omega
  rintro ⟨u,v,up,uv,co,sq⟩
  obtain ⟨V,_,h⟩:=normalize_with_bound up uv co sq
  exact exclude V h

#print axioms weighted_lower_square
#print axioms concentrated_noncongruent
end PowerfulEuclid.CongruentFilter

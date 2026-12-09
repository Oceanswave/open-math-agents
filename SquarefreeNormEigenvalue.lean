import CoprimeNormFourier
namespace PowerfulEuclid.TwistSymbols
open Finset ZMod

theorem squarefree_norm_eigenvalue (b:ℕ) [NeZero b] (odd:b%2=1) (sq:Squarefree b):
    NormEigenvalue b:=by
  let law:=fun n:ℕ=>n%2=1 → Squarefree n → ∀nz:NeZero n,@NormEigenvalue n nz
  have all_:∀n:ℕ,law n:=by
    apply Nat.recOnPrimeCoprime
    · intro odd
      contradiction
    · intro p k hp
      cases k with
      | zero=>rw [pow_zero];intro _ _ nz;exact norm_eigenvalue_one
      | succ k=>
        letI : Fact p.Prime:=⟨hp⟩
        intro odd' sf nz
        have eq: k+1=1:=((Nat.squarefree_pow_iff hp.ne_one (Nat.succ_ne_zero _)).mp sf).2
        have K:k=0:=by omega
        subst k
        simpa only [Nat.zero_add,pow_one] using (show NormEigenvalue p from by
          letI : Fact p.Prime:=⟨hp⟩
          apply prime_norm_eigenvalue
          intro eq
          subst p
          norm_num at odd')
    · intro a b ha hb cop A B mod_ sf nz
      letI : NeZero a:=⟨by omega⟩
      letI : NeZero b:=⟨by omega⟩
      have splits:Squarefree a ∧ Squarefree b:=(Nat.squarefree_mul cop).mp sf
      have ma:a%2=1:=by rw [Nat.mul_mod] at mod_;rcases Nat.mod_two_eq_zero_or_one a with e|e <;> simp_all
      have mb:b%2=1:=by rw [Nat.mul_mod] at mod_;rcases Nat.mod_two_eq_zero_or_one b with e|e <;> simp_all
      exact coprime_norm_eigenvalue cop (A ma splits.1 inferInstance) (B mb splits.2 inferInstance)
  exact all_ b odd sq inferInstance

theorem odd_norm_fourier {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (i j:ZMod b):
    ∑z:ZMod b×ZMod b,jacChar b (z.1^2+z.2^2)*stdAddChar (i*z.1+j*z.2)=
      (b:ℂ)*jacChar b (i^2+j^2):=
  squarefree_norm_eigenvalue b odd sq stdAddChar (isPrimitive_stdAddChar b) i j
#print axioms squarefree_norm_eigenvalue
#print axioms odd_norm_fourier
end PowerfulEuclid.TwistSymbols

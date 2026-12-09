import ReflectedTwistLimits
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset
open scoped ZMod

theorem jacobi_gauss_square {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b):
    twistGauss b^2=(b:ℂ):=by
  have odd:b%2=1:=by omega
  let w:ZMod b→ℂ:=jacChar b
  have eig:ZMod.dft w=twistGauss b • w:=by
    ext k
    have A:=(jacChar_primitive odd sq).fourierTransform_eq_inv_mul_gaussSum k
    rw [jacChar_inverse,jacChar_reflect one] at A
    exact A.trans (mul_comm ..)
  have A:=congrFun (ZMod.dft_dft w) 1
  rw [eig,_root_.map_smul,eig] at A
  change twistGauss b*(twistGauss b*jacChar b 1)=(b:ℂ)*jacChar b (-1) at A
  simpa only [jacChar_reflect one,map_one,mul_one,pow_two] using A

private theorem jacobi_mode_zmod {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (k:ZMod b):
    ∑a:ZMod b,jacChar b a*stdAddChar (k*a)=twistGauss b*jacChar b k:=by
  simpa only [←jacChar_nat,ZMod.natCast_zmod_val] using twist_mode odd sq k.val

private def splitNorm (b:ℕ) (h t:ZMod b) (H:h^2= -1) (T:2*t=1):ZMod b×ZMod b ≃ ZMod b×ZMod b where
  toFun z:=(z.1+h*z.2,z.1-h*z.2)
  invFun z:=(t*(z.1+z.2),-h*t*(z.1-z.2))
  left_inv:=by
    intro ⟨x,y⟩
    apply Prod.ext
    · change t*((x+h*y)+(x-h*y))=x
      linear_combination x*T
    · change -h*t*((x+h*y)-(x-h*y))=y
      linear_combination -2*t*y*H+y*T
  right_inv:=by
    intro ⟨x,y⟩
    apply Prod.ext
    · change t*(x+y)+h*(-h*t*(x-y))=x
      linear_combination -t*(x-y)*H+x*T
    · change t*(x+y)-h*(-h*t*(x-y))=y
      linear_combination t*(x-y)*H+y*T

theorem norm_jacobi_fourier {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) (i j:ZMod b):
    ∑z:ZMod b×ZMod b,jacChar b (z.1^2+z.2^2)*stdAddChar (i*z.1+j*z.2)=
        (b:ℂ)*jacChar b (i^2+j^2):=by
  let e:=splitNorm b h t H T
  let α:=t*(i-h*j)
  let β:=t*(i+h*j)
  let f:=fun (k x:ZMod b)=>jacChar b x*stdAddChar (k*x)
  have dec (z:ZMod b×ZMod b):f α (e z).1*f β (e z).2 =
      jacChar b (z.1^2+z.2^2)*stdAddChar (i*z.1+j*z.2):=by
    obtain ⟨x,y⟩:=z
    dsimp [e,splitNorm,f,α,β]
    rw [mul_mul_mul_comm,←map_mul,←AddChar.map_add_eq_mul]
    congr 2
    · linear_combination -y^2*H
    · linear_combination -2*t*j*y*H+(i*x+j*y)*T
  have prod:α*β=t^2*(i^2+j^2):=by dsimp [α,β];linear_combination -t^2*j^2*H
  have chi:jacChar b t^2=1:=by
    have A:=congrArg (jacChar b) T
    rw [map_mul,map_one] at A
    have N:jacChar b t≠0:=by intro Z;rw [Z,mul_zero] at A;exact zero_ne_one A
    change ((jacobiSym (t.val:ℤ) b:ℤ):ℂ)^2=1
    change ((jacobiSym (t.val:ℤ) b:ℤ):ℂ)≠0 at N
    rcases jacobiSym.trichotomy (t.val:ℤ) b with g|g|g
    · exact (N (by rw [g];norm_num)).elim
    · rw [g];norm_num
    · rw [g];norm_num
  calc
    _ = ∑z:ZMod b×ZMod b,f α (e z).1*f β (e z).2:=sum_congr rfl (fun z _=>(dec z).symm)
    _ = ∑z:ZMod b×ZMod b,f α z.1*f β z.2:=Equiv.sum_comp e (fun z:ZMod b×ZMod b=>f α z.1*f β z.2)
    _ = (∑x:ZMod b,f α x)*(∑y:ZMod b,f β y):=by rw [Fintype.sum_prod_type,sum_mul_sum]
    _ = _:=by
      have odd:b%2=1:=by omega
      rw [show (∑x:ZMod b,f α x)=_ from jacobi_mode_zmod odd sq α,show (∑x:ZMod b,f β x)=_ from jacobi_mode_zmod odd sq β,
        mul_mul_mul_comm,←pow_two,jacobi_gauss_square one sq,←map_mul,prod,map_mul,map_pow,chi,one_mul]
#print axioms jacobi_gauss_square
#print axioms norm_jacobi_fourier
end PowerfulEuclid.TwistSymbols

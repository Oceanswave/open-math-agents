import PrimitiveJacobiTwists
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset Filter Topology
noncomputable def twistGauss (b:ℕ) [NeZero b]:ℂ:=gaussSum (jacChar b) stdAddChar

theorem twist_mode {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (k:ℕ):
    ∑a:ZMod b,jacChar b a*stdAddChar ((k:ZMod b)*a)=twistGauss b*(jacobiSym (k:ℤ) b:ℂ):=by
  have e:=gaussSum_mulShift_of_isPrimitive stdAddChar (jacChar_primitive odd sq) (k:ZMod b)
  rw [jacChar_inverse,jacChar_nat,mul_comm] at e
  exact e

theorem twistGauss_ne_zero {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b):twistGauss b≠0:=by
  intro zero_
  have eq:ZMod.dft (fun a:ZMod b=>jacChar b a)=0:=by
    funext k
    have v:=(jacChar_primitive odd sq).fourierTransform_eq_inv_mul_gaussSum k
    rw [show gaussSum (jacChar b) stdAddChar=0 from zero_,mul_zero] at v
    exact v
  have h: (fun a:ZMod b=>jacChar b a)=0:=ZMod.dft.injective (eq.trans (map_zero _).symm)
  have one_:=congrFun h 1
  simpa using one_

theorem twist_zmod {b:ℕ} [NeZero b] (odd:b%2=1):
    (twist b:ℂ)=∑a:ZMod b,jacChar b a*(pathScore a.val b:ℂ):=by
  let fn (a:ℕ):ℤ:=jacobiSym (a:ℤ) b*pathScore a b
  have fold (k:ℕ):(List.range k).foldl (fun v a=>v+fn a) 0=∑a∈range k,fn a:=by
    induction k with
    | zero=>simp
    | succ n ih=>simp [List.range_succ,Finset.sum_range_succ,ih]
  have val:twist b=∑a∈range b,fn a:=(twist_eq b odd).trans (fold b)
  have conv (f:ℕ→ℂ):(∑a:ZMod b,f a.val)=∑a∈range b,f a:=by
    cases b with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ n=>exact Fin.sum_univ_eq_sum_range f (n+1)
  rw [val,Int.cast_sum,←conv]
  apply Finset.sum_congr rfl
  intro a _
  change (↑(jacobiSym _ b * pathScore a.val b):ℂ)=_
  rw [Int.cast_mul]
  rfl

theorem twist_series {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b)
    (c:ℕ→ℂ) (period:ZMod b→ℂ)
    (sums:∀a:ZMod b,HasSum (fun k:ℕ=>c k*stdAddChar ((k:ZMod b)*a)) (period a)):
    HasSum (fun k:ℕ=>twistGauss b*(jacobiSym (k:ℤ) b:ℂ)*c k)
      (∑a:ZMod b,jacChar b a*period a):=by
  have h:=hasSum_sum (s:=Finset.univ) (fun a _=>(sums a).mul_left (jacChar b a))
  apply h.congr_fun
  intro k
  rw [←twist_mode odd sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  change _=jacChar b a*(c k*stdAddChar ((k:ZMod b)*a))
  ring

theorem twist_boundary {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b)
    {α:Type*} {l:Filter α} [l.NeBot] (coeff:α→ℕ→ℂ) (period:α→ZMod b→ℂ) (central:α→ℂ)
    (scale limit:ℂ)
    (cs:∀r a,HasSum (fun k:ℕ=>coeff r k*stdAddChar ((k:ZMod b)*a)) (period r a))
    (ts:∀r,HasSum (fun k:ℕ=>(jacobiSym (k:ℤ) b:ℂ)*coeff r k) (central r))
    (limits:∀a:ZMod b,Tendsto (fun r=>period r a) l (𝓝 (scale*(pathScore a.val b:ℂ))))
    (target:Tendsto central l (𝓝 limit)):
    twistGauss b*limit=scale*(twist b:ℂ):=by
  have work (r:α):twistGauss b*central r=∑a:ZMod b,jacChar b a*period r a:=by
    apply ((ts r).mul_left (twistGauss b)).unique
    simpa only [mul_assoc] using twist_series odd sq (coeff r) (period r) (cs r)
  have h:=tendsto_finsetSum Finset.univ (fun a _=>(limits a).const_mul (jacChar b a))
  have eq:=tendsto_nhds_unique ((target.const_mul (twistGauss b)).congr (fun r=>work r)) h
  rw [twist_zmod odd,Finset.mul_sum]
  convert eq using 1
  apply Finset.sum_congr rfl
  intro a _
  ring
#print axioms twist_mode
#print axioms twistGauss_ne_zero
#print axioms twist_zmod
#print axioms twist_series
#print axioms twist_boundary
end PowerfulEuclid.TwistSymbols

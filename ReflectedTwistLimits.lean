import JacobiFourierPeriods
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset Filter Topology

theorem jacChar_int (a:ℤ) (b:ℕ) [NeZero b]:jacChar b a=(jacobiSym a b:ℂ):=by
  change (↑(jacobiSym (↑((a:ZMod b).val):ℤ) b):ℂ)=_
  congr 1
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  simp

theorem jacChar_reflect {b:ℕ} [NeZero b] (one:b%4=1) (a:ZMod b):jacChar b (-a)=jacChar b a:=by
  have e:jacChar b (-1)=1:=by
    rw [show (-1:ZMod b)=((-1:ℤ):ZMod b) by norm_num,jacChar_int,jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one one)),
      ZMod.χ₄_nat_one_mod_four one,Int.cast_one]
  rw [←neg_one_mul a,map_mul,e,one_mul]

noncomputable def packet {b:ℕ} [NeZero b] (c:ℕ→ℂ) (k:ℕ) (a:ZMod b):ℂ:=
  ∑n∈range k,c n*stdAddChar ((n:ZMod b)*a)
noncomputable def centralPacket (b:ℕ) (c:ℕ→ℂ) (k:ℕ):ℂ:=
  ∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*c n
noncomputable def plusPart {b:ℕ} [NeZero b] (P:ZMod b→ℂ) (a:ZMod b):ℂ:=(P a+P (-a))/2

theorem plus_weighted {b:ℕ} [NeZero b] (one:b%4=1) (P:ZMod b→ℂ):
    ∑a:ZMod b,jacChar b a*plusPart P a=∑a:ZMod b,jacChar b a*P a:=by
  have mirror: (∑a:ZMod b,jacChar b a*P (-a))=∑a:ZMod b,jacChar b a*P a:=by
    simpa only [Equiv.neg_apply,jacChar_reflect one] using Equiv.sum_comp (Equiv.neg (ZMod b)) (fun a=>jacChar b a*P a)
  simp only [plusPart,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,mirror]
  ring

theorem packet_value {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b) (c:ℕ→ℂ) (k:ℕ):
    ∑a:ZMod b,jacChar b a*plusPart (packet c k) a=twistGauss b*centralPacket b c k:=by
  rw [plus_weighted one]
  simp only [packet,centralPacket,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [←mul_assoc,←twist_mode (by omega) sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem list_weight {b:ℕ} [NeZero b] (v:ℕ→ℤ):
    (((List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym a b*v a) 0:ℤ):ℂ)=
    ∑a:ZMod b,jacChar b a*(v a.val:ℂ):=by
  let fn (a:ℕ):ℤ:=jacobiSym (a:ℤ) b*v a
  have fold (k:ℕ):(List.range k).foldl (fun z a=>z+fn a) 0=∑a∈range k,fn a:=by
    induction k with
    | zero=>simp
    | succ n ih=>simp [List.range_succ,Finset.sum_range_succ,ih]
  have conv (f:ℕ→ℂ):(∑a:ZMod b,f a.val)=∑a∈range b,f a:=by
    cases b with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ n=>exact Fin.sum_univ_eq_sum_range f (n+1)
  rw [fold,Int.cast_sum,←conv]
  apply Finset.sum_congr rfl
  intro a _
  change (↑(jacobiSym _ b*v a.val):ℂ)=_
  rw [Int.cast_mul];rfl

theorem packet_limit {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b)
    {α:Type*} (l:Filter α) (coeff:α→ℕ→ℂ) (length:α→ℕ) (v:ℕ→ℤ) (scale:ℂ)
    (h:∀a:ZMod b,Tendsto (fun r=>plusPart (packet (coeff r) (length r)) a) l (𝓝 (scale*(v a.val:ℂ)))):
    Tendsto (fun r=>centralPacket b (coeff r) (length r)) l
      (𝓝 (scale*((List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym a b*v a) 0:ℤ)/twistGauss b)):=by
  have nz:=twistGauss_ne_zero (b:=b) (by omega) sq
  have lim:=tendsto_finsetSum Finset.univ (fun a _=>(h a).const_mul (jacChar b a))
  have orig (r:α):(∑a:ZMod b,jacChar b a*plusPart (packet (coeff r) (length r)) a)/twistGauss b=centralPacket b (coeff r) (length r):=by
    rw [packet_value one sq];field_simp
  have dest:(∑a:ZMod b,jacChar b a*(scale*v a.val))=scale*((List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym a b*v a) 0:ℤ):=by
    rw [list_weight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _;ring
  rw [←dest]
  exact (lim.div_const (twistGauss b)).congr orig
#print axioms jacChar_reflect
#print axioms plus_weighted
#print axioms packet_value
#print axioms packet_limit
end PowerfulEuclid.TwistSymbols

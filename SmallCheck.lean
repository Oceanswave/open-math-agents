import SquareCheck

namespace PowerfulEuclid

def smallTest (b H cap : ℕ) (f : Frame) (m n : ℤ) : Bool :=
  let x := (m*f.a+n*f.b).toNat
  let y := (f.s*(m*f.u-n*f.v)).toNat
  let z := x^4+y^4
  let q := z/b^3
  decide (0<x ∧ x<y ∧ y≤H ∧ x.Coprime y ∧ z<cap ∧ (Nat.sqrt q)^2=q)

def smallPasses (b H cap t : ℕ) : Bool :=
  let f:=stop H ⟨b^3,t,1,0,1⟩
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  (denominators (b^3) H L R f.a f.u).any fun n =>
    (numerators H L R f.a f.b f.u f.v n).any fun m => smallTest b H cap f m n

theorem certify_small {b H cap : ℕ} {roots : List ℕ} (large : H<b^3)
    (complete : PowerfulCRT.Covers (b^3) roots)
    (checked : roots.any (smallPasses b H cap)=false)
    {x y k : ℕ} (xp : 0<x) (xy : x<y) (yp : y≤H) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (capv : x^4+y^4<cap) : False := by
  have bp : 0<b^3 := lt_of_le_of_lt (Nat.zero_le _) large
  obtain ⟨t,ht,root,line⟩ := PowerfulLattice.fourth_root_slope bp cop (show b^3∣x^4+y^4 from ⟨k^2,eq⟩)
  have listed := complete t root
  rw [Nat.mod_eq_of_lt ht] at listed
  let f:=stop H ⟨b^3,t,1,0,1⟩
  have hu := (finite_basis large ht).1.sign
  obtain ⟨n,hn,m,hm,px,py⟩ := small_coordinates large (xp.trans_le (xy.le.trans yp)) ht root line
      ⟨xp,xy.le.trans yp⟩ ⟨xp.trans xy,yp⟩
  change (x:ℤ)=m*f.a+n*f.b at px
  change f.s*y=m*f.u-n*f.v at py
  have yy : f.s*(m*f.u-n*f.v)=y := by
    rw [←py]
    change f.s=1 ∨ f.s= -1 at hu
    rcases hu with a|a <;> simp [a]
  have q : (x^4+y^4)/b^3=k^2 := by rw [eq,Nat.mul_div_cancel_left _ bp]
  have yes : smallTest b H cap f m n=true := by
    simp only [smallTest,←px,yy,Int.toNat_natCast]
    simp [xp,xy,yp,capv,q]
    exact cop
  have pos : roots.any (smallPasses b H cap)=true :=
    List.any_eq_true.mpr ⟨t,listed,List.any_eq_true.mpr ⟨n,hn,List.any_eq_true.mpr ⟨m,hm,yes⟩⟩⟩
  simp [checked] at pos

end PowerfulEuclid

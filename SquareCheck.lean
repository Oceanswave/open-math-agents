import SmallBox

namespace PowerfulEuclid

def passes (b H t cap : ℕ) : Bool :=
  let f:=stop H ⟨b^3,t,1,0,1⟩
  let value := f.a^4+f.u^4
  let q := value/b^3
  decide (f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u ∧ value<cap ∧ (Nat.sqrt q)^2=q)

theorem certify_large {b H cap : ℕ} {roots : List ℕ} (large : H<b^3) (big : 2*H^2<b^3)
    (complete : PowerfulCRT.Covers (b^3) roots) (checked : roots.any (fun t => passes b H t cap)=false)
    {x y k : ℕ} (xp : 0<x) (xy : x<y) (yp : y≤H) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (capv : x^4+y^4<cap) : False := by
  have root : b^3∣x^4+y^4 := ⟨k^2,eq⟩
  obtain ⟨t,ht,sign,ax,uy⟩ := all_large large big complete root cop
    ⟨xp,xy.le.trans yp⟩ ⟨lt_trans xp xy,yp⟩
  have bp : 0<b^3 := lt_of_le_of_lt (Nat.zero_le _) large
  have q : (x^4+y^4)/b^3=k^2 := by rw [eq,Nat.mul_div_cancel_left _ bp]
  have ok : passes b H t cap=true := by
    simp only [passes,←ax,←uy]
    simp [sign,xp,xy,yp,capv,q]
    exact cop
  have y : roots.any (fun t => passes b H t cap)=true := List.any_eq_true.mpr ⟨t,ht,ok⟩
  simp [checked] at y

/-- A small explicit CRT certificate can be verified using only residues. -/
theorem product_certificate {m n : ℕ} (cop : m.Coprime n) {as bs cs : List ℕ}
    (a : PowerfulCRT.Covers m as) (b : PowerfulCRT.Covers n bs)
    (tab : as.all (fun u => bs.all (fun v => cs.any (fun w =>
      decide (w < m*n ∧ w%m=u ∧ w%n=v))))=true) : PowerfulCRT.Covers (m*n) cs := by
  intro x hx
  have ha := a x ((dvd_mul_right m n).trans hx)
  have hb := b x ((dvd_mul_left n m).trans hx)
  obtain ⟨w,hw,check⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tab _ ha) _ hb)
  obtain ⟨lt,e1,e2⟩ := of_decide_eq_true check
  have eq : w ≡ x [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨e1,e2⟩
  change w%(m*n)=x%(m*n) at eq
  rwa [←eq,Nat.mod_eq_of_lt lt]

end PowerfulEuclid

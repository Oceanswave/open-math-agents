import SimpleCRT
namespace PowerfulEuclid.Three.Directions
def onLine (M t a c : ℕ) : Bool :=
  decide (a ≡ t*c [MOD M] ∨ a+t*c ≡ 0 [MOD M])

theorem collinear {M H t a c x y : ℕ} (pos : 0<a) (yp : 0<y)
    (cap : H*(a+c)<M) (xh : x≤H) (yh : y≤H) (line : x ≡ t*y [MOD M])
    (check : onLine M t a c=true) : x*c=y*a := by
  have lim : x*c+y*a<M := calc
    _ ≤ H*c+H*a := Nat.add_le_add (Nat.mul_le_mul_right _ xh) (Nat.mul_le_mul_right _ yh)
    _ = H*(a+c) := by ring
    _ < M := cap
  rcases of_decide_eq_true check with plus|minus
  · have a1 := line.mul_right c
    have a2 := plus.mul_left y
    have h : x*c ≡ y*a [MOD M] := a1.trans ((show t*y*c=y*(t*c) by ring) ▸ a2.symm)
    change _%M=_%M at h
    simpa only [Nat.mod_eq_of_lt (show x*c<M by omega),Nat.mod_eq_of_lt (show y*a<M by omega)] using h
  · have h : x*c+y*a ≡ 0 [MOD M] := calc
      _ ≡ (t*y)*c+y*a [MOD M] := (line.mul_right _).add_right _
      _ = y*(a+t*c) := by ring
      _ ≡ y*0 [MOD M] := minus.mul_left _
      _ = 0 := by simp
    have e : x*c+y*a=0 := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt lim,Nat.zero_mod] using h
    have := Nat.mul_pos yp pos
    omega

theorem normalized {a c x y : ℕ} (ap : 0<a) (xp : 0<x) (cop : x.Coprime y) (line : x*c=y*a) :
    a/(a.gcd c)=x ∧ c/(a.gcd c)=y := by
  obtain ⟨l,eq⟩ := cop.dvd_of_dvd_mul_left (show x∣y*a from line ▸ dvd_mul_right _ _)
  have cp : c=y*l := Nat.eq_of_mul_eq_mul_left xp (by rw [line,eq];ring)
  have lp : 0<l := by
    by_contra! no
    have zero : l=0 := by omega
    simp [eq,zero] at ap
  rw [eq,cp,Nat.gcd_mul_right,cop.gcd_eq_one]
  simp [lp]

def harmless (M H cap : ℕ) (bad : List ℕ) (a c : ℕ) :=
  let x:=a/a.gcd c
  let y:=c/a.gcd c
  let z:=x^4+y^4
  if x≠y ∧ x≤H ∧ y≤H ∧ M∣z ∧ z<cap then hasSimple bad z else true

theorem harmless_swap (M H cap : ℕ) (bad : List ℕ) (a c : ℕ) :
    harmless M H cap bad a c=harmless M H cap bad c a := by
  simp only [harmless,Nat.gcd_comm c a,Nat.add_comm ((c/(a.gcd c))^4) ((a/(a.gcd c))^4)]
  by_cases h : a/a.gcd c=c/a.gcd c <;> simp [h,ne_comm,and_left_comm]

def usable (M H cap : ℕ) (bad : List ℕ) (v : ℕ×ℕ) :=
  decide (0<v.1 ∧ 0<v.2 ∧ H*(v.1+v.2)<M) && harmless M H cap bad v.1 v.2
def parallel (M t : ℕ) (v : ℕ×ℕ) := onLine M t v.1 v.2 || onLine M t v.2 v.1

private theorem clash {M H cap x y t a c b k : ℕ} {bad : List ℕ} (pr : ∀ p∈bad,p.Prime)
    (ap : 0<a) (xp : 0<x) (xy : x<y) (yh : y≤H) (cop : x.Coprime y)
    (div : M∣x^4+y^4) (under : x^4+y^4<cap) (eq : x^4+y^4=b^3*k^2)
    (line : x ≡ t*y [MOD M]) (low : H*(a+c)<M)
    (check : onLine M t a c=true) (safe : harmless M H cap bad a c=true) : False := by
  obtain ⟨rx,ry⟩ := normalized ap xp cop (collinear ap (xp.trans xy) low (xy.le.trans yh) yh line check)
  have fact : x≠y ∧ x≤H ∧ y≤H ∧ M∣x^4+y^4 ∧ x^4+y^4<cap := ⟨xy.ne,xy.le.trans yh,yh,div,under⟩
  simp only [harmless,rx,ry,if_pos fact] at safe
  rw [eq,noSimple b k pr] at safe
  contradiction

theorem eliminates {D : ℕ} (pos : 0<D) {roots : List ℕ} (cover : PowerfulCRT.Covers (D^3) roots)
    (dirs : List (ℕ×ℕ)) (bad : List ℕ) (pr : ∀ p∈bad,p.Prime)
    (usable_ : dirs.all (usable (D^3) 1325648472 3088257489493360278725196965477359217 bad)=true)
    (covers : roots.all (fun t => dirs.any (parallel (D^3) t))=true) : ExcludesDivisor D := by
  intro b k x y dv xp xy yp cop eq cap
  have div : D^3 ∣ x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd dv 3).trans (dvd_mul_right _ _)
  obtain ⟨t,lt,root,line⟩ := PowerfulLattice.fourth_root_slope (pow_pos pos 3) cop div
  have mem := cover t root
  rw [Nat.mod_eq_of_lt lt] at mem
  obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers t mem)
  obtain ⟨first,safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp usable_ v hv)
  obtain ⟨ap,cp,low⟩ := of_decide_eq_true first
  rcases Bool.or_eq_true_iff.mp hit with straight|swapped
  · exact clash pr ap xp xy yp cop div cap eq line low straight safe
  · exact clash pr cp xp xy yp cop div cap eq line (by rwa [Nat.add_comm]) swapped ((harmless_swap _ _ _ _ _ _).symm ▸ safe)
end PowerfulEuclid.Three.Directions

import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
import Mathlib.NumberTheory.LucasPrimality

/-! Four projective directions modulo (ad)³, short-vector reconstruction, and an exact square test certify this semiprime interval. Credit: @Oceanswave. -/
namespace PowerfulLattice

/- Two primitive positive points in the same slope class agree when the
determinant modulus exceeds the square of the search height. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unique_short {M t h x y u v : ℕ} (large : h*h < M)
    (xy : x ≤ h ∧ y ≤ h) (uv : u ≤ h ∧ v ≤ h) (hy : 0<y) (hv : 0<v)
    (p : x.Coprime y) (q : u.Coprime v)
    (c : x ≡ t*y [MOD M]) (d : u ≡ t*v [MOD M]) : x=u ∧ y=v := by
  have congr : x*v ≡ u*y [MOD M] := by
    calc
      x*v ≡ (t*y)*v [MOD M] := c.mul_right v
      _ = (t*v)*y := by ring
      _ ≡ u*y [MOD M] := d.symm.mul_right y
  have cross : x*v=u*y := by
    change (x*v)%M=(u*y)%M at congr
    rwa [Nat.mod_eq_of_lt ((Nat.mul_le_mul xy.1 uv.2).trans_lt large),
      Nat.mod_eq_of_lt ((Nat.mul_le_mul uv.1 xy.2).trans_lt large)] at congr
  have a : y ∣ v := p.symm.dvd_mul_left.mp (cross ▸ dvd_mul_left y u)
  have b : v ∣ y := q.symm.dvd_mul_left.mp (cross.symm ▸ dvd_mul_left v x)
  have yy := Nat.dvd_antisymm a b
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right hy cross,rfl⟩


/- In a primitive solution, the denominator is invertible and determines a
fourth root of minus one modulo the cube of the squarefree part. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourth_root_slope {M x y : ℕ} (pos : 0<M) (cop : x.Coprime y)
    (div : M ∣ x^4+y^4) : ∃ t : ℕ, t<M ∧ M ∣ t^4+1 ∧ x ≡ t*y [MOD M] := by
  have invert : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p prime py pm
    have ys : p ∣ y^4 := dvd_pow py (by decide)
    have xs : p ∣ x^4 := (Nat.dvd_add_iff_left ys).mpr (pm.trans div)
    exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt (prime.dvd_of_dvd_pow xs) py) cop
  letI : NeZero M := ⟨pos.ne'⟩
  let w : ZMod M := (x:ZMod M)*(y:ZMod M)⁻¹
  have inv := ZMod.coe_mul_inv_eq_one y invert
  have line : w*(y:ZMod M)=x := by
    dsimp [w];rw [mul_assoc,mul_comm _ (y:ZMod M),inv,mul_one]
  have base : (x:ZMod M)^4+(y:ZMod M)^4=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have root : w^4+1=0 := calc
    _ = ((x:ZMod M)^4+(y:ZMod M)^4)*((y:ZMod M)⁻¹)^4 := by
      dsimp [w]
      rw [mul_pow,add_mul,← mul_pow (y:ZMod M) ((y:ZMod M)⁻¹),inv,one_pow]
    _ = _ := by rw [base,zero_mul]
  refine ⟨w.val,w.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val] using root
  · simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using line.symm


/- A pair of extended Euclidean remainders with determinant equal to
the modulus generates all vectors in the congruence class. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_covers {M t a b u v x y i j k : ℤ} (nz : M≠0)
    (first : a=t*u+M*i) (second : b= -t*v+M*j) (point : x=t*y+M*k)
    (det : a*v+b*u=M) :
    ∃ m n : ℤ, x=m*a+n*b ∧ y=m*u-n*v := by
  let m := k*v+j*y
  let n := u*k-i*y
  have mx : M*m=x*v+b*y := by dsimp [m];rw [point,second];ring
  have nx : M*n=u*x-a*y := by dsimp [n];rw [point,first];ring
  refine ⟨m,n,?_,?_⟩
  · apply (mul_right_inj' nz).mp
    calc M*x = x*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*a+(M*n)*b := by rw [mx,nx];ring
         _ = M*(m*a+n*b) := by ring
  · apply (mul_right_inj' nz).mp
    calc M*y = y*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*u-(M*n)*v := by rw [mx,nx];ring
         _ = M*(m*u-n*v) := by ring

/- If the previous remainder and the new denominator both exceed the
height, the basis cell certifies that its box contains no positive point. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_short_of_straddle {a b u v H m n x y : ℤ}
    (ha : 0≤a) (hb : H<b) (hu : H<u) (hv : 0≤v) (hH : 0≤H)
    (hx : 0<x ∧ x≤H) (hy : -H≤y ∧ y≤H)
    (ex : x=m*a+n*b) (ey : y=m*u-n*v) : False := by
  by_cases mm : 0 ≤ m
  · by_cases nn : 0<n
    · have bpos : b ≤ n*b := by nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) (show 0≤b by omega)]
      linarith [mul_nonneg mm ha,hx.2]
    · have mp : 0 < m := by
        by_contra! h
        have zero : m=0 := by omega
        rw [zero,zero_mul,zero_add] at ex
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) (show 0≤b by omega),hx.1]
      have up : u ≤ m*u := by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0≤u by omega)]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) hv,hy.2]
  · have nn : 0<n := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge mm)) ha,
        mul_nonpos_of_nonpos_of_nonneg h (show 0≤b by omega),hx.1]
    have up : m*u≤ -u := by nlinarith [mul_nonneg (show 0≤ -m-1 by omega) (show 0≤u by omega)]
    linarith [mul_nonneg nn.le hv,hy.1]

end PowerfulLattice

namespace PowerfulLattice

/- With modulus larger than twice the squared height, the first Euclidean
remainder within the bound is the only possible primitive vector. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem only_candidate {M H a b u v x z m n : ℤ} (big : 2*H^2<M)
    (rem : 0≤a ∧ a≤H) (prev : H<b) (den : 0<u) (other : 0≤v)
    (det : a*v+b*u=M) (hx : 0<x ∧ x≤H) (hz : -H≤z ∧ z≤H)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (cop : IsCoprime x z) : x=a ∧ z=u := by
  by_cases exceeds : H<u
  · exact (no_short_of_straddle rem.1 prev exceeds other (by omega) hx hz cx cz).elim
  have cross : M*n=u*x-a*z := by rw [←det,cx,cz];ring
  have high : u*x-a*z≤2*H^2 := by
    have ux := mul_le_mul (le_of_not_gt exceeds) hx.2 hx.1.le (show 0≤H by omega)
    have az := mul_le_mul_of_nonneg_left hz.1 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith
  have low : -(2*H^2)≤u*x-a*z := by
    have az := mul_le_mul_of_nonneg_left hz.2 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith [mul_nonneg den.le hx.1.le,sq_nonneg H]
  have pos : 0<M := by nlinarith [sq_nonneg H]
  have zero : n=0 := by
    by_contra! ne
    rcases (lt_or_gt_of_ne ne) with neg|posn
    · nlinarith [mul_nonneg (show 0≤ -n-1 by omega) pos.le]
    · nlinarith [mul_nonneg (show 0≤ n-1 by omega) pos.le]
  subst n
  simp only [zero_mul,add_zero,sub_zero] at cx cz
  have unit := cop.isUnit_of_dvd' (show m∣x from ⟨a,cx⟩) (show m∣z from ⟨u,cz⟩)
  obtain one|minus := Int.isUnit_iff.mp unit
  · simpa [one] using And.intro cx cz
  · rw [minus,neg_one_mul] at cx
    omega

/- The exact coefficient bounds for all lattice vectors at smaller moduli.
The signed denominator coordinate can use either orientation of the basis. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem box_limits {M a b u v x z m n H L R : ℤ} (pos : 0<M)
    (a0 : 0<a) (u0 : 0<u) (det : a*v+b*u=M)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (hx : 1≤x ∧ x≤H) (hz : L≤z ∧ z≤R) :
    u-a*R ≤ n*M ∧ n*M≤u*H-a*L ∧
    1-b*n ≤ m*a ∧ m*a ≤ H-b*n ∧ L+v*n ≤ m*u ∧ m*u ≤ R+v*n := by
  have cross : n*M=u*x-a*z := by rw [←det,cx,cz];ring
  rw [cross]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 u0.le, mul_le_mul_of_nonneg_left hz.2 a0.le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 u0.le, mul_le_mul_of_nonneg_left hz.1 a0.le]
  exact ⟨by nlinarith [hx.1],by nlinarith [hx.2],by nlinarith [hz.1],by nlinarith [hz.2]⟩

end PowerfulLattice

namespace PowerfulEuclid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Frame where
  b : ℕ
  a : ℕ
  u : ℕ
  v : ℕ
  s : ℤ
  deriving Repr, DecidableEq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def step (f : Frame) : Frame :=
  ⟨f.a,f.b%f.a,f.v+(f.b/f.a)*f.u,f.u,-f.s⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def stop (h : ℕ) (f : Frame) : Frame :=
  if again : h<f.a then stop h (step f) else f
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Valid (H M t : ℕ) (f : Frame) : Prop where
  descending : f.a<f.b
  above : H<f.b
  positive : 0<f.u
  sign : f.s=1 ∨ f.s= -1
  determinant : f.a*f.v+f.b*f.u=M
  lineA : ∃ i : ℤ, (f.a:ℤ)=(t:ℤ)*f.s*f.u+(M:ℤ)*i
  lineB : ∃ j : ℤ, (f.b:ℤ)= -(t:ℤ)*f.s*f.v+(M:ℤ)*j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start {H M t : ℕ} (large : H<M) (small : t<M) :
    Valid H M t ⟨M,t,1,0,1⟩ :=
  ⟨small,large,Nat.zero_lt_one,Or.inl rfl,by simp,⟨0,by simp⟩,⟨1,by simp⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step_valid {H M t : ℕ} {f : Frame} (inv : Valid H M t f)
    (again : H<f.a) : Valid H M t (step f) := by
  have gcdstep := Nat.div_add_mod f.b f.a
  have divided : 0<f.b/f.a := Nat.div_pos inv.descending.le (by omega)
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have integral : (f.a:ℤ)*(f.b/f.a:ℕ)+(f.b%f.a:ℕ)=f.b := by exact_mod_cast gcdstep
  refine ⟨Nat.mod_lt _ (by omega),again,?_,?_,?_,?_,?_⟩
  · dsimp [step]
    have := Nat.mul_pos divided inv.positive
    omega
  · dsimp [step];rcases inv.sign with a|a <;> simp [a]
  · dsimp [step]
    calc _ = f.a*f.v+(f.a*(f.b/f.a)+f.b%f.a)*f.u := by ring
         _ = M := by rw [gcdstep,inv.determinant]
  · refine ⟨j-(f.b/f.a:ℕ)*i,?_⟩
    dsimp [step]
    try simp only [Nat.cast_add,Nat.cast_mul]
    linear_combination (norm := (push_cast; ring)) integral + hj - ((f.b/f.a:ℕ):ℤ)*hi
  · refine ⟨i,?_⟩
    dsimp [step];linear_combination hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stop_valid {H M t : ℕ} (f : Frame) (inv : Valid H M t f) :
    Valid H M t (stop H f) ∧ (stop H f).a≤H := by
  rw [stop]
  split
  next again => exact stop_valid (step f) (step_valid inv again)
  next done => exact ⟨inv,by omega⟩
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

/- The extended Euclidean algorithm constructs the required bounded
remainder basis from the modulus and a canonical modular slope. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_basis {H M t : ℕ} (large : H<M) (small : t<M) :
    let f := stop H ⟨M,t,1,0,1⟩
    Valid H M t f ∧ f.a≤H := stop_valid _ (start large small)

end PowerfulEuclid

namespace PowerfulHensel

/- The four residues generated by a single fourth root of -1 exhaust the
roots in any field. This factorization also identifies the branch to lift. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_roots {F : Type*} [Field F] {u r : F}
    (ur : u^4= -1) (rr : r^4= -1) :
    u=r ∨ u= -r ∨ u=r^3 ∨ u= -(r^3) := by
  have factor : (u-r)*(u+r)*(u-r^3)*(u+r^3)=0 := by
    linear_combination ur + (r^4-1-r^2*u^2)*rr
  rcases mul_eq_zero.mp factor with f|f
  · rcases mul_eq_zero.mp f with g|g
    · rcases mul_eq_zero.mp g with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · right;left;linear_combination h
    · right;right;left;exact sub_eq_zero.mp g
  · right;right;right;linear_combination f

/- Reduction modulo p distinguishes fourth roots modulo p^e for odd p.
The cofactor in the fourth-power difference is a unit on each simple root. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lift_unique {p e x y : ℕ} (prime : p.Prime) (odd : p≠2)
    (unit : ¬p∣y) (agree : x ≡ y [MOD p])
    (four : x^4 ≡ y^4 [MOD p^e]) : x ≡ y [MOD p^e] := by
  letI : Fact p.Prime := ⟨prime⟩
  have same := (ZMod.natCast_eq_natCast_iff _ _ _).mpr agree
  have yn : (y:ZMod p)≠0 := fun h => unit ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have two : (2:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dv)
  have add_n : ¬p∣x+y := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [same,← two_mul] at z
    exact mul_ne_zero two yn z
  have square_n : ¬p∣x^2+y^2 := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [same,← two_mul] at z
    exact mul_ne_zero two (pow_ne_zero 2 yn) z
  have inv (a : ℕ) (h : ¬p∣a) : IsUnit (a:ZMod (p^e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((prime.coprime_iff_not_dvd.mpr h).symm.pow_right _)
  have u : IsUnit ((x:ZMod (p^e))+y) := by simpa only [Nat.cast_add] using inv _ add_n
  have v : IsUnit ((x:ZMod (p^e))^2+y^2) := by
    simpa only [Nat.cast_add,Nat.cast_pow] using inv _ square_n
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr four
  push_cast at eq
  have diff : ((x:ZMod (p^e))-y)*(x+y)*(x^2+(y:ZMod (p^e))^2)=0 := by
    linear_combination eq
  have zero := v.mul_left_eq_zero.mp diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp (u.mul_left_eq_zero.mp zero))


/- A single exhibited root supplies the entire certificate of roots modulo
an odd prime power. In particular testing its two signs and the two signs
of its cube accounts for every slope modulo p³. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_roots_prime_power {p e : ℕ} (prime : p.Prime) (odd : p≠2) (ep : 0<e)
    {u r : ZMod (p^e)} (ur : u^4= -1) (rr : r^4= -1) :
    u=r ∨ u= -r ∨ u=r^3 ∨ u= -(r^3) := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let f : ZMod (p^e) →+* ZMod p := ZMod.castHom (dvd_pow (dvd_refl p) ep.ne') _
  have down (z : ZMod (p^e)) : (z.val : ZMod p)=f z := by
    calc
      (z.val : ZMod p)=f (z.val : ZMod (p^e)) := (map_natCast f z.val).symm
      _ = f z := by rw [ZMod.natCast_zmod_val]
  have reduce {v : ZMod (p^e)} (h : v^4= -1) : (f v)^4= -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg f h
  have lift {v : ZMod (p^e)} (powv : v^4= -1) (same : f u=f v) : u=v := by
    have inv : ¬p∣v.val := by
      intro div
      have vn := (ZMod.natCast_eq_zero_iff _ _).mpr div
      rw [down] at vn
      have h := reduce powv
      rw [vn] at h
      simpa using h
    have modp : u.val ≡ v.val [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ((down _).trans (same.trans (down _).symm))
    have four : u.val^4 ≡ v.val^4 [MOD p^e] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simp only [Nat.cast_pow,ZMod.natCast_zmod_val,ur,powv])
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lift_unique prime odd inv modp four)
    simpa only [ZMod.natCast_zmod_val] using eq
  have cube : (r^3)^4= -1 := by rw [← pow_mul,show 3*4=4*3 by decide,pow_mul,rr];ring
  have negative (a : ZMod (p^e)) (eq : a^4= -1) : (-a)^4= -1 := by rw [show (-a)^4=a^4 by ring,eq]
  rcases four_roots (reduce ur) (reduce rr) with a|b|c|d
  · exact Or.inl (lift rr a)
  · exact Or.inr (Or.inl (lift (negative r rr) (by simpa only [map_neg] using b)))
  · exact Or.inr (Or.inr (Or.inl (lift cube (by simpa only [map_pow] using c))))
  · exact Or.inr (Or.inr (Or.inr (lift (negative _ cube) (by simpa only [map_neg,map_pow] using d))))

end PowerfulHensel

namespace PowerfulCRT

/- A complete residue list may be composed without retesting every integer
up to the product modulus. Values are canonical nonnegative residues. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Covers (m : ℕ) (rs : List ℕ) : Prop :=
  ∀ x : ℕ, m ∣ x^4+1 → x%m ∈ rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base : Covers 1 [0] := by simp [Covers,Nat.mod_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def combine (m n : ℕ) (co : m.Coprime n) (as bs : List ℕ) :=
  as.flatMap fun a => bs.map fun b => (Nat.chineseRemainder co a b).val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product {m n : ℕ} {as bs : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (co : m.Coprime n) (A : Covers m as) (B : Covers n bs) :
    Covers (m*n) (combine m n co as bs) := by
  intro x root
  have a := A x ((dvd_mul_right m n).trans root)
  have b := B x ((dvd_mul_left n m).trans root)
  have eq := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq x m).symm (Nat.mod_modEq x n).symm
  have lt := Nat.chineseRemainder_lt_mul co (x%m) (x%n) hm.ne' hn.ne'
  change x%(m*n)=_%(m*n) at eq
  rw [Nat.mod_eq_of_lt lt] at eq
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,eq.symm⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def signs {m : ℕ} (r : ZMod m) : List ℕ :=
  [r.val,(-r).val,(r^3).val, (-(r^3)).val]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem primeCube {p : ℕ} (prime : p.Prime) (odd : p≠2) (r : ZMod (p^3))
    (valid : r^4= -1) : Covers (p^3) (signs r) := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ prime.ne_zero⟩
  intro x hx
  have zero := (ZMod.natCast_eq_zero_iff (x^4+1) (p^3)).mpr hx
  push_cast at zero
  have root : (x:ZMod (p^3))^4= -1 := by linear_combination zero
  rcases PowerfulHensel.four_roots_prime_power prime odd (by decide) root valid with h|h|h|h <;>
    have e := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at e <;> simp [signs,e]

end PowerfulCRT

namespace PowerfulEuclid

/- A canonical modulus slope and the terminal Euclidean basis cover every
positive primitive solution of bounded height. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_for_point {M H t x y : ℕ} {f : Frame} (inv : Valid H M t f)
    (point : x ≡ t*y [MOD M]) :
    ∃ m n : ℤ, (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have con := Int.natCast_modEq_iff.mpr point.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp con
  push_cast at hk
  have pt : (x:ℤ)=(t*f.s)*(f.s*y)+M*k := by
    rcases inv.sign with h|h <;> simpa [h] using hk
  have nz : (M:ℤ)≠0 := by
    have pos := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) inv.above) inv.positive
    have det := inv.determinant
    exact_mod_cast (show M≠0 by omega)
  exact PowerfulLattice.basis_covers nz hi (by simpa [neg_mul] using hj) pt
    (by exact_mod_cast inv.determinant)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem large_point {M H t x y : ℕ} (large : H<M) (big : 2*H^2<M) (small : t<M)
    (point : x ≡ t*y [MOD M]) (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop H ⟨M,t,1,0,1⟩
    f.s=1 ∧ x=f.a ∧ y=f.u := by
  let f:=stop H ⟨M,t,1,0,1⟩
  have h : Valid H M t f ∧ f.a≤H := finite_basis large small
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have hz : -(H:ℤ)≤f.s*y ∧ f.s*y≤H := by
    rcases h.1.sign with s|s <;> rw [s] <;> simp only [one_mul,neg_one_mul] <;> omega
  have intcop : IsCoprime (x:ℤ) (f.s*y) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rcases h.1.sign with s|s <;> simpa [s] using cop
  have ⟨a,z⟩ := PowerfulLattice.only_candidate (M:=(M:ℤ)) (H:=(H:ℤ))
    (by exact_mod_cast big) (show (0:ℤ)≤f.a ∧ (f.a:ℤ)≤H by exact_mod_cast And.intro (Nat.zero_le _) h.2)
    (by exact_mod_cast h.1.above) (by exact_mod_cast h.1.positive) (Int.natCast_nonneg f.v)
    (by exact_mod_cast h.1.determinant) (by exact_mod_cast hx) hz cx cz intcop
  have plus : f.s=1 := h.1.sign.resolve_right (fun bad => by
    rw [bad,neg_one_mul] at z
    have := h.1.positive
    omega)
  rw [plus,one_mul] at z
  exact ⟨plus,by exact_mod_cast a,by exact_mod_cast z⟩

/- It suffices to test the Euclidean candidate once per enumerated root. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_large {M H x y : ℕ} (large : H<M) (big : 2*H^2<M)
    {rs : List ℕ} (complete : PowerfulCRT.Covers M rs) (div : M∣x^4+y^4)
    (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    ∃ t∈rs, let f:=stop H ⟨M,t,1,0,1⟩; f.s=1 ∧ x=f.a ∧ y=f.u := by
  obtain ⟨t,lt,root,line⟩ := PowerfulLattice.fourth_root_slope
    (lt_of_le_of_lt (Nat.zero_le _) large) cop div
  have listed := complete t root
  rw [Nat.mod_eq_of_lt lt] at listed
  exact ⟨t,listed,large_point large big lt line cop hx hy⟩

end PowerfulEuclid

namespace PowerfulEuclid
open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem root_coprime_SmallBox {M t : ℕ} (root : M∣t^4+1) : t.Coprime M := by
  apply Nat.coprime_of_dvd
  intro p prime pt pm
  have first : p∣t^4 := dvd_pow pt (by decide)
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right first).mpr (pm.trans root))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reduced_stop_SmallBox (H : ℕ) (f : Frame) (orig : f.a.Coprime f.b) :
    (stop H f).a.Coprime (stop H f).b := by
  rw [stop]
  split
  next again =>
    apply reduced_stop_SmallBox
    change (f.b%f.a).gcd f.a=1
    rw [←Nat.gcd_rec]
    exact orig
  next done => exact orig
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ceil (x d : ℤ) : ℤ := -((-x)/d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ceil_le_SmallBox {a d x : ℤ} (pos : 0<d) : ceil a d≤x ↔ a≤x*d := by
  unfold ceil
  have h : -((-a)/d)≤x ↔ -x≤(-a)/d := by omega
  rw [h,Int.le_ediv_iff_mul_le pos,neg_mul,neg_le_neg_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def span (l r : ℤ) : List ℤ :=
  (List.range (r-l+1).toNat).map fun (i : ℕ) => l+(i:ℤ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem span_mem_SmallBox {l r x : ℤ} : x∈span l r ↔ l≤x ∧ x≤r := by
  simp only [span,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,e⟩
    have hn : 0≤(i:ℤ) := Int.natCast_nonneg _
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨(x-l).toNat,by omega,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def denominators (M H L R a u : ℤ) : List ℤ := span (ceil (u-a*R) M) ((u*H-a*L)/M)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def numerators (H L R a b u v n : ℤ) : List ℤ :=
  span (max (ceil (1-b*n) a) (ceil (L+v*n) u)) (min ((H-b*n)/a) ((R+v*n)/u))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_coordinates {M H t x y : ℕ} (large : H<M) (low : 0<H)
    (small : t<M) (root : M∣t^4+1) (point : x ≡ t*y [MOD M])
    (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop H ⟨M,t,1,0,1⟩
    let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
    let R : ℤ := if f.s=1 then H else -1
    ∃ n∈denominators M H L R f.a f.u,
      ∃ m∈numerators H L R f.a f.b f.u f.v n,
        (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  let f:=stop H ⟨M,t,1,0,1⟩
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  have h : Valid H M t f ∧ f.a≤H := finite_basis large small
  have cop : f.a.Coprime f.b := reduced_stop_SmallBox _ _ (root_coprime_SmallBox root)
  have a0 : 0<f.a := by
    by_contra! z
    have eq : f.a=0 := by omega
    rw [eq,Nat.coprime_zero_left] at cop
    have := h.1.above
    omega
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have posM : (0:ℤ)<M := by exact_mod_cast (lt_trans low large)
  have posA : (0:ℤ)<f.a := by exact_mod_cast a0
  have posU : (0:ℤ)<f.u := by exact_mod_cast h.1.positive
  have hx' : 1≤(x:ℤ) ∧ (x:ℤ)≤H := by omega
  have hz : L≤f.s*y ∧ f.s*y≤R := by
    rcases h.1.sign with s|s <;> simp [L,R,s] <;> omega
  obtain ⟨lb,ub,la,ua,lu,uu⟩ := PowerfulLattice.box_limits posM posA posU
    (by exact_mod_cast h.1.determinant) cx cz hx' hz
  refine ⟨n,span_mem_SmallBox.mpr ⟨(ceil_le_SmallBox posM).mpr lb,(Int.le_ediv_iff_mul_le posM).mpr ub⟩,m,
    span_mem_SmallBox.mpr ⟨max_le ((ceil_le_SmallBox posA).mpr la) ((ceil_le_SmallBox posU).mpr lu),
      le_min ((Int.le_ediv_iff_mul_le posA).mpr ua) ((Int.le_ediv_iff_mul_le posU).mpr uu)⟩,cx,cz⟩

end PowerfulEuclid

namespace PowerfulEuclid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def passes (b H t cap : ℕ) : Bool :=
  let f:=stop H ⟨b^3,t,1,0,1⟩
  let value := f.a^4+f.u^4
  let q := value/b^3
  decide (f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u ∧ value<cap ∧ (Nat.sqrt q)^2=q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

/- A small explicit CRT certificate can be verified using only residues. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

namespace PowerfulEuclid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def smallTest (b H cap : ℕ) (f : Frame) (m n : ℤ) : Bool :=
  let x := (m*f.a+n*f.b).toNat
  let y := (f.s*(m*f.u-n*f.v)).toNat
  let z := x^4+y^4
  let q := z/b^3
  decide (0<x ∧ x<y ∧ y≤H ∧ x.Coprime y ∧ z<cap ∧ (Nat.sqrt q)^2=q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def smallPasses (b H cap t : ℕ) : Bool :=
  let f:=stop H ⟨b^3,t,1,0,1⟩
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  (denominators (b^3) H L R f.a f.u).any fun n =>
    (numerators H L R f.a f.b f.u f.v n).any fun m => smallTest b H cap f m n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

namespace PowerfulEuclid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hasSimple (bad : List ℕ) (z : ℕ) : Bool :=
  bad.any fun p => decide (p∣z ∧ ¬p^2∣z)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noSimple (b k : ℕ) {bad : List ℕ} (primes : ∀ p∈bad,p.Prime) :
    hasSimple bad (b^3*k^2)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp yes
  obtain ⟨dv,no⟩ := of_decide_eq_true e
  have pr := primes p hp
  rcases pr.dvd_mul.mp dv with a|a
  · have bp := pr.dvd_of_dvd_pow a
    exact no (((pow_dvd_pow_of_dvd bp 2).trans (pow_dvd_pow b (by decide : 2≤3))).trans (dvd_mul_right _ _))
  · exact no ((pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow a) 2).trans (dvd_mul_left _ _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def maybePowerful (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  let f:=stop H ⟨D^3,t,1,0,1⟩
  let z:=f.a^4+f.u^4
  decide (f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ExcludesDivisor (D : ℕ) : Prop :=
  ∀ b k x y : ℕ, D∣b → 0<x → x<y → y≤1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude_divisor {D : ℕ} {roots bad : List ℕ} (large : 1325648472<D^3)
    (big : 2*1325648472^2<D^3) (primes : ∀ p∈bad,p.Prime)
    (complete : PowerfulCRT.Covers (D^3) roots)
    (check : roots.any (maybePowerful D 1325648472 3088257489493360278725196965477359217 bad)=false) :
    ExcludesDivisor D := by
  intro b k x y Dvd xp xy yp cop eq cap
  have div : D^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd Dvd 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sign,ax,uy⟩ := all_large large big complete div cop
    ⟨xp,xy.le.trans yp⟩ ⟨lt_trans xp xy,yp⟩
  have clear := noSimple b k primes
  rw [←eq] at clear
  have yes : maybePowerful D 1325648472 3088257489493360278725196965477359217 bad t=true := by
    simp only [maybePowerful,←ax,←uy,clear,Bool.not_false,Bool.and_true,decide_eq_true_eq]
    exact ⟨sign,xp,xy,yp,cop,cap⟩
  have pos := List.any_eq_true.mpr ⟨t,ht,yes⟩
  rw [check] at pos
  contradiction

end PowerfulEuclid

namespace PowerfulEuclid.Three
open PowerfulCRT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure RootData where
  p : ℕ
  lift : ℕ
  deriving DecidableEq, Repr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RootData.rs (z : RootData) := signs ((z.lift:ℕ) : ZMod (z.p^3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def RootData.ok (z : RootData) : Bool := decide (z.p.Prime ∧ z.p≠2 ∧ z.p^3∣z.lift^4+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem RootData.cover (z : RootData) (h : z.ok=true) : Covers (z.p^3) z.rs := by
  obtain ⟨prime,odd,div⟩ := of_decide_eq_true h
  have zero := (ZMod.natCast_eq_zero_iff (z.lift^4+1) (z.p^3)).mpr div
  push_cast at zero
  exact primeCube prime odd _ (by linear_combination zero)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Triple where
  a : RootData
  b : RootData
  c : RootData
  bad : List ℕ
  deriving Repr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Triple.d (z : Triple) := z.a.p*z.b.p*z.c.p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compose (m n : ℕ) (A B : List ℕ) : List ℕ := if h : m.Coprime n then combine m n h A B else []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compose_cover {m n : ℕ} {A B : List ℕ} (mp : 0 < m) (np : 0 < n)
    (co : m.Coprime n) (ma : Covers m A) (nb : Covers n B) : Covers (m*n) (compose m n A B) := by
  simpa only [compose,dif_pos co] using product mp np co ma nb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Triple.rs (z : Triple) :=
  compose (z.a.p^3*z.b.p^3) (z.c.p^3) (compose (z.a.p^3) (z.b.p^3) z.a.rs z.b.rs) z.c.rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Triple.ok (z : Triple) : Bool :=
  z.a.ok && z.b.ok && z.c.ok && decide ((z.a.p^3).Coprime (z.b.p^3) ∧
    (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
  !(z.rs.any (maybePowerful z.d 1325648472 3088257489493360278725196965477359217 z.bad))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Triple.sound (z : Triple) (valid : z.ok=true) (pr : ∀ p∈z.bad,p.Prime) : ExcludesDivisor z.d := by
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,ab,ac,big⟩,checked⟩ := by
    simpa only [Triple.ok,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using valid
  have pos {t : RootData} (h : t.ok=true) : 0<t.p^3 :=
    pow_pos ((of_decide_eq_true (p:=t.p.Prime ∧ t.p≠2 ∧ t.p^3∣t.lift^4+1) h).1.pos) _
  have vis := compose_cover (mul_pos (pos a) (pos b)) (pos c) ac
    (compose_cover (pos a) (pos b) ab (z.a.cover a) (z.b.cover b)) (z.c.cover c)
  have all : Covers (z.d^3) z.rs := by simpa only [Triple.d,mul_pow,Triple.rs] using vis
  exact exclude_divisor (roots:=z.rs) (bad:=z.bad) (by omega) big pr all checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem batch {xs : List Triple} (tested : xs.all Triple.ok=true)
    (pr : ∀ z∈xs,∀ p∈z.bad,p.Prime) : ∀ z∈xs, ExcludesDivisor z.d := by
  intro z hz
  exact z.sound (List.all_eq_true.mp tested z hz) (pr z hz)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fast_pow_PrimeCertificate {p : ℕ} (a : ZMod p) (n : ℕ) : npowBinRec n a=a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem occurs_PrimeCertificate {q : ℕ} (qp : q.Prime) (fs : List ℕ) (ps : ∀ p∈fs,p.Prime) (dv : q∣fs.prod) : q∈fs := by
  induction fs with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dv))
  | cons p fs ih =>
    rw [List.prod_cons] at dv
    rcases qp.dvd_mul.mp dv with one|tail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (ps p (by simp))).mp one))
    · exact List.mem_cons_of_mem _ (ih (fun r h => ps r (by simp [h])) tail)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Simple := {p : ℕ // p.Prime}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lucasCheck (p a : ℕ) (fs : List Simple) : Bool :=
  decide ((fs.map Subtype.val).prod=p-1 ∧ npowBinRec (p-1) (a:ZMod p)=1) &&
  fs.all (fun q => decide (npowBinRec ((p-1)/q.val) (a:ZMod p)≠1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fromLucas (p a : ℕ) (fs : List Simple) (ok : lucasCheck p a fs=true) : p.Prime := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨product,pow⟩ := of_decide_eq_true both
  apply lucas_primality p (a:ZMod p)
  · rwa [←fast_pow_PrimeCertificate]
  · intro q prime div
    have ps : ∀ r∈fs.map Subtype.val,r.Prime := by
      intro r hr
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
      exact s.property
    have mem := occurs_PrimeCertificate prime _ ps (product ▸ div)
    obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp mem
    rw [←fast_pow_PrimeCertificate]
    exact of_decide_eq_true (List.all_eq_true.mp all tag ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Entry where
  a : RootData
  b : RootData
  c : RootData
  factors : List Simple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Entry.triple (z : Entry) : Triple := ⟨z.a,z.b,z.c,z.factors.map Subtype.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Entry.good (z : Entry) := z.triple.ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Entry.decided (z : Entry) (ok : z.good=true) : ExcludesDivisor z.triple.d := by
  apply z.triple.sound ok
  intro p hp
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
  exact f.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem entries_checked {xs : List Entry} (test : xs.all Entry.good=true) :
    ∀ z∈xs, ExcludesDivisor z.triple.d := fun z hz => z.decided (List.all_eq_true.mp test z hz)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def descend (H : ℕ) : ℕ → Frame → Option Frame
  | 0, f => if f.a≤H then some f else none
  | n+1, f => if H<f.a then descend H n (step f) else some f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem descend_correct {H : ℕ} (n : ℕ) (f g : Frame) (hit : descend H n f=some g) :
    stop H f=g := by
  induction n generalizing f with
  | zero =>
    simp only [descend] at hit
    split at hit
    next acceptable =>
      have eq := Option.some.inj hit
      rw [stop, dif_neg (by omega),eq]
    next => contradiction
  | succ n ih =>
    simp only [descend] at hit
    split at hit
    next go => rw [stop,dif_pos go]; exact ih _ hit
    next done =>
      have eq := Option.some.inj hit
      rw [stop,dif_neg done,eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def frameCheck (H cap : ℕ) (bad : List ℕ) (f : Frame) : Bool :=
  if f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H then
    let z:=f.a^4+f.u^4
    decide (f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z
  else false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem frame_test {D H cap : ℕ} (bad : List ℕ) (t : ℕ) :
    maybePowerful D H cap bad t=frameCheck H cap bad (stop H ⟨D^3,t,1,0,1⟩) := by
  unfold frameCheck maybePowerful
  split <;> simp_all [and_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fastMaybe (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => true
  | some f => frameCheck H cap bad f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_clear {D H cap t : ℕ} (bad : List ℕ) (h : fastMaybe D H cap bad t=false) :
    maybePowerful D H cap bad t=false := by
  cases eq : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => simp [fastMaybe,eq] at h
  | some f => rw [frame_test,descend_correct _ _ _ eq];simpa only [fastMaybe,eq] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def quick (z : Triple) : Bool :=
  z.a.ok && z.b.ok && z.c.ok && decide ((z.a.p^3).Coprime (z.b.p^3) ∧
    (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
  !(z.rs.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quick_ok (z : Triple) (h : quick z=true) : z.ok=true := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr ⟨first,?_⟩
  have clean : ∀ t∈z.rs, fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad t=false := by
    simpa using rest
  simpa using fun t ht => fast_clear z.bad (clean t ht)
end PowerfulEuclid.Three

namespace PowerfulEuclid.PrimeFactorBound
open PowerfulEuclid.Three PowerfulCRT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def H := 1325648472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def N := 3088257489493360278725196965477359217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareQuotient (v h : ℕ) := h≠0 && decide (h^3∣v ∧ (Nat.sqrt (v/h^3))^2=v/h^3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scan (B p t : ℕ) : Bool :=
  match descend H 96 ⟨p^3,t,1,0,1⟩ with
  | none=>true
  | some f=>
    if f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u then
      let w:=f.a^4+f.u^4
      if w<N then (List.range (B/p+1)).any (squareQuotient (w/p^3)) else false
    else false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def check (B p v : ℕ) := if 1<v ∧ v<p ∧ v∣p then true else
  let row : RootData := ⟨p,v⟩
  decide (2*H^2<p^3 ∧ p^3∣v^4+1) && !(row.rs.any (scan B p))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Excludes (B p : ℕ) := ∀ b k x y : ℕ,b≤B → p∣b → 0<x → x<y → y≤H → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<N → False

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sound {B p v : ℕ} (prime : p.Prime) (p2 : 2<p) (tested : check B p v=true) : Excludes B p := by
  have good : ¬(1<v ∧ v<p ∧ v∣p) := by
    rintro ⟨a,b,dv⟩
    rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [check,if_neg good,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at tested
  obtain ⟨⟨big,lift⟩,clear⟩:=tested
  let z : RootData := ⟨p,v⟩
  have ok : z.ok=true := by
    change decide (p.Prime ∧ p≠2 ∧ p^3∣v^4+1)=true
    exact decide_eq_true ⟨prime,by omega,lift⟩
  intro b k x y cap div xp xy yh cop eq small
  have larger : H<p^3 := (show H≤2*H^2 by decide).trans_lt big
  have divides : p^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd div 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sg,ax,uy⟩:=all_large larger big (z.cover ok) divides cop ⟨xp,xy.le.trans yh⟩ ⟨xp.trans xy,yh⟩
  have no : scan B p t=false:=Bool.eq_false_iff.mpr ((List.any_eq_false.mp clear) t ht)
  cases hit : descend H 96 ⟨p^3,t,1,0,1⟩ with
  | none=>simp [scan,hit] at no
  | some f=>
    have frame:=descend_correct _ _ _ hit
    rw [frame] at sg ax uy
    have hpos:=Nat.pos_of_ne_zero (show b≠0 by rintro rfl;simp at eq;nlinarith [Nat.pow_pos xp (n:=4)])
    obtain ⟨h,bh⟩:=div
    have hp : 0<h := by rw [bh] at hpos;exact Nat.pos_of_mul_pos_left hpos
    have hh : h≤B/p := (Nat.le_div_iff_mul_le prime.pos).mpr (by simpa [Nat.mul_comm] using bh ▸ cap)
    have exact_ : (x^4+y^4)/p^3=h^3*k^2 := by rw [eq,bh,mul_pow,Nat.mul_assoc,Nat.mul_div_cancel_left _ (pow_pos prime.pos _)]
    have sample : squareQuotient ((x^4+y^4)/p^3) h=true := by
      simp [squareQuotient,exact_,hp.ne',Nat.mul_div_cancel_left _ (pow_pos hp 3)]
    have witness := List.any_eq_true.mpr ⟨h,List.mem_range.mpr (show h<B/p+1 by omega),sample⟩
    simp [scan,hit,←ax,←uy,sg,xp,xy,yh,cop,small,witness] at no

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def band (B base : ℕ) (vs : List ℕ) := vs.zipIdx.all fun (v,i)=>check B (8*(base+i)+1) v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem in_band {B base p : ℕ} {vs : List ℕ} (pass : band B base vs=true) (prime : p.Prime)
    (p2 : 2<p) (mod : p%8=1) (lower : base≤p/8) (upper : p/8<base+vs.length) : Excludes B p := by
  let i:=p/8-base
  have il : i<vs.length:=by dsimp [i];omega
  have member : (vs[i],i)∈vs.zipIdx := by
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem il)
  have eq : 8*(base+i)+1=p := by dsimp [i];omega
  have ok:=List.all_eq_true.mp pass _ member
  change check B (8*(base+i)+1) vs[i]=true at ok
  rw [eq] at ok
  exact sound prime p2 ok
end PowerfulEuclid.PrimeFactorBound

namespace PowerfulEuclid.PrimeFactorBound
open PowerfulEuclid.Three PowerfulCRT

/- A divisor of the squarefree part can be composite. All the projective slopes
modulo its cube and all bounded square quotients suffice. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude_modulus {B D : ℕ} {roots : List ℕ} (positive : 0<D)
    (big : 2*H^2<D^3) (cover : Covers (D^3) roots) (clear : roots.any (scan B D)=false) :
    Excludes B D := by
  intro b k x y cap div xp xy yh cop eq small
  have larger : H<D^3 := (show H≤2*H^2 by decide).trans_lt big
  have divides : D^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd div 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sg,ax,uy⟩:=all_large larger big (cover) divides cop ⟨xp,xy.le.trans yh⟩ ⟨xp.trans xy,yh⟩
  have no : scan B D t=false:=Bool.eq_false_iff.mpr ((List.any_eq_false.mp clear) t ht)
  cases hit : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none=>simp [scan,hit] at no
  | some f=>
    have frame:=descend_correct _ _ _ hit
    rw [frame] at sg ax uy
    have hpos:=Nat.pos_of_ne_zero (show b≠0 by rintro rfl;simp at eq;nlinarith [Nat.pow_pos xp (n:=4)])
    obtain ⟨h,bh⟩:=div
    have hp : 0<h := by rw [bh] at hpos;exact Nat.pos_of_mul_pos_left hpos
    have hh : h≤B/D := (Nat.le_div_iff_mul_le positive).mpr (by simpa [Nat.mul_comm] using bh ▸ cap)
    have exact_ : (x^4+y^4)/D^3=h^3*k^2 := by rw [eq,bh,mul_pow,Nat.mul_assoc,Nat.mul_div_cancel_left _ (pow_pos positive _)]
    have sample : squareQuotient ((x^4+y^4)/D^3) h=true := by
      simp [squareQuotient,exact_,hp.ne',Nat.mul_div_cancel_left _ (pow_pos hp 3)]
    have witness := List.any_eq_true.mpr ⟨h,List.mem_range.mpr (show h<B/D+1 by omega),sample⟩
    simp [scan,hit,←ax,←uy,sg,xp,xy,yh,cop,small,witness] at no

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairCheck (B : ℕ) (a c : RootData) :=
  let d:=a.p*c.p
  let roots:=compose (a.p^3) (c.p^3) a.rs c.rs
  decide (a.p≠2 ∧ c.p≠2 ∧ a.p^3∣a.lift^4+1 ∧ c.p^3∣c.lift^4+1 ∧ a.p.Coprime c.p ∧ 2*H^2<d^3) && !(roots.any (scan B d))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_sound {B : ℕ} {a c : RootData} (ap : a.p.Prime) (cp : c.p.Prime) (test : pairCheck B a c=true) : Excludes B (a.p*c.p) := by
  simp only [pairCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at test
  obtain ⟨⟨a2,c2,al,cl,cop,big⟩,clear⟩:=test
  have aa : a.ok=true:=decide_eq_true ⟨ap,a2,al⟩
  have cc : c.ok=true:=decide_eq_true ⟨cp,c2,cl⟩
  apply exclude_modulus (Nat.mul_pos ap.pos cp.pos) big _ clear
  rw [Nat.mul_pow]
  exact compose_cover (pow_pos ap.pos _) (pow_pos cp.pos _) ((cop.pow_left _).pow_right _)
    (a.cover aa) (c.cover cc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def withFactor (B : ℕ) (a : RootData) (q v : ℕ) := if 1<v ∧ v<q ∧ v∣q then true else pairCheck B a ⟨q,v⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairBand (B : ℕ) (a : RootData) (base : ℕ) (vs : List ℕ) :=
  vs.zipIdx.all fun (v,i)=>withFactor B a (8*(base+i)+1) v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem in_pair_band {B base q : ℕ} {a : RootData} {vs : List ℕ} (passed : pairBand B a base vs=true)
    (first : a.p.Prime) (prime : q.Prime) (mod : q%8=1) (lo : base≤q/8) (hi : q/8<base+vs.length) : Excludes B (a.p*q) := by
  let i:=q/8-base
  have il : i<vs.length:=by dsimp [i];omega
  have member : (vs[i],i)∈vs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem il)
  have eq : 8*(base+i)+1=q := by dsimp [i];omega
  have ok:=List.all_eq_true.mp passed _ member
  change withFactor B a (8*(base+i)+1) vs[i]=true at ok
  rw [eq] at ok
  have no : ¬(1<vs[i] ∧ vs[i]<q ∧ vs[i]∣q) := by
    rintro ⟨x,y,dvd⟩
    rcases (Nat.dvd_prime prime).mp dvd with h|h <;> omega
  simp only [withFactor,if_neg no] at ok
  exact pair_sound first prime ok
end PowerfulEuclid.PrimeFactorBound

namespace PowerfulEuclid.Three
open PowerfulCRT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def coeff (m n c : ℕ) := m*n+1-c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def goodCoeff (m n c : ℕ) : Bool :=
  let a := coeff m n c
  decide (m.Coprime n ∧ a ≡ 1 [MOD m] ∧ c ≡ 0 [MOD m] ∧ a ≡ 0 [MOD n] ∧ c ≡ 1 [MOD n])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fusion (m n c : ℕ) (xs ys : List ℕ) :=
  xs.flatMap fun x => ys.map fun y => (x*coeff m n c+y*c)%(m*n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fusion_covers {m n c : ℕ} {xs ys : List ℕ} (rel : goodCoeff m n c=true)
    (X : Covers m xs) (Y : Covers n ys) : Covers (m*n) (fusion m n c xs ys) := by
  obtain ⟨co,am,bm,an,bn⟩ := of_decide_eq_true rel
  intro t root
  have hx := X t ((dvd_mul_right m n).trans root)
  have hy := Y t ((dvd_mul_left n m).trans root)
  refine List.mem_flatMap.mpr ⟨t%m,hx,List.mem_map.mpr ⟨t%n,hy,?_⟩⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · have h := (((Nat.mod_modEq t m).mul am).add (bm.mul_left (t%n)))
    simpa using h
  · have h := ((an.mul_left (t%m)).add ((Nat.mod_modEq t n).mul bn))
    simpa using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
structure Coded where
  row : Entry
  first : ℕ
  last : ℕ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Coded.data (v : Coded) :=
  let z:=v.row
  fusion (z.a.p^3*z.b.p^3) (z.c.p^3) v.last
    (fusion (z.a.p^3) (z.b.p^3) v.first z.a.rs z.b.rs) z.c.rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Coded.accepts (v : Coded) : Bool :=
  let z:=v.row.triple
  z.a.ok && z.b.ok && z.c.ok && goodCoeff (z.a.p^3) (z.b.p^3) v.first &&
    goodCoeff (z.a.p^3*z.b.p^3) (z.c.p^3) v.last && decide (2*1325648472^2<z.d^3) &&
    !(v.data.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Coded.sound (v : Coded) (ok : v.accepts=true) : ExcludesDivisor v.row.triple.d := by
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,first⟩,last⟩,big⟩,rest⟩ := by
    simpa only [Coded.accepts,Bool.and_eq_true] using ok
  have bigp : 2*1325648472^2<v.row.triple.d^3 := of_decide_eq_true big
  have cover := fusion_covers last (fusion_covers first (v.row.a.cover a) (v.row.b.cover b)) (v.row.c.cover c)
  apply exclude_divisor (roots:=v.data) (bad:=v.row.triple.bad) (by omega) bigp
  · intro p hp
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
    exact f.property
  · simpa only [Entry.triple,Triple.d,mul_pow,Coded.data] using cover
  · have clear : ∀ t∈v.data, fastMaybe v.row.triple.d 1325648472 3088257489493360278725196965477359217 v.row.triple.bad t=false := by simpa using rest
    simpa using fun t ht => fast_clear _ (clear t ht)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three.Directions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def onLine (M t a c : ℕ) : Bool :=
  decide (a ≡ t*c [MOD M] ∨ a+t*c ≡ 0 [MOD M])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def harmless (M H cap : ℕ) (bad : List ℕ) (a c : ℕ) :=
  let x:=a/a.gcd c
  let y:=c/a.gcd c
  let z:=x^4+y^4
  if x≠y ∧ x≤H ∧ y≤H ∧ M∣z ∧ z<cap then hasSimple bad z else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem harmless_swap (M H cap : ℕ) (bad : List ℕ) (a c : ℕ) :
    harmless M H cap bad a c=harmless M H cap bad c a := by
  simp only [harmless,Nat.gcd_comm c a,Nat.add_comm ((c/(a.gcd c))^4) ((a/(a.gcd c))^4)]
  by_cases h : a/a.gcd c=c/a.gcd c <;> simp [h,ne_comm,and_left_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def usable (M H cap : ℕ) (bad : List ℕ) (v : ℕ×ℕ) :=
  decide (0<v.1 ∧ 0<v.2 ∧ H*(v.1+v.2)<M) && harmless M H cap bad v.1 v.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parallel (M t : ℕ) (v : ℕ×ℕ) := onLine M t v.1 v.2 || onLine M t v.2 v.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clash_Directions {M H cap x y t a c b k : ℕ} {bad : List ℕ} (pr : ∀ p∈bad,p.Prime)
    (ap : 0<a) (xp : 0<x) (xy : x<y) (yh : y≤H) (cop : x.Coprime y)
    (div : M∣x^4+y^4) (under : x^4+y^4<cap) (eq : x^4+y^4=b^3*k^2)
    (line : x ≡ t*y [MOD M]) (low : H*(a+c)<M)
    (check : onLine M t a c=true) (safe : harmless M H cap bad a c=true) : False := by
  obtain ⟨rx,ry⟩ := normalized ap xp cop (collinear ap (xp.trans xy) low (xy.le.trans yh) yh line check)
  have fact : x≠y ∧ x≤H ∧ y≤H ∧ M∣x^4+y^4 ∧ x^4+y^4<cap := ⟨xy.ne,xy.le.trans yh,yh,div,under⟩
  simp only [harmless,rx,ry,if_pos fact] at safe
  rw [eq,noSimple b k pr] at safe
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
  · exact clash_Directions pr ap xp xy yp cop div cap eq line low straight safe
  · exact clash_Directions pr cp xp xy yp cop div cap eq line (by rwa [Nat.add_comm]) swapped ((harmless_swap _ _ _ _ _ _).symm ▸ safe)
end PowerfulEuclid.Three.Directions

namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vec (z i:ℕ) : ℕ×ℕ := ((z >>> (64+112*i))%2^56,(z >>> (120+112*i))%2^56)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def den (u:RootData) := u.p^3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def guard (D:ℕ) (v:ℕ×ℕ) :=
  decide (0<v.1 ∧ 0<v.2 ∧ H*(v.1+v.2)<D^3 ∧ v.1.Coprime v.2) &&
  (H<v.1 || H<v.2 || N≤v.1^4+v.2^4 || v.1=v.2 ||
    ((v.1^4+v.2^4)/D^3).sqrt^2≠(v.1^4+v.2^4)/D^3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def directions (a d:RootData) (z:ℕ) :=
  let m:=den a
  let n:=den d
  let c:=m*(z%2^64)
  let vs:=(List.range 4).map (vec z)
  goodCoeff m n c && decide (a.p≠2 ∧ d.p≠2 ∧ m∣a.lift^4+1 ∧ n∣d.lift^4+1) &&
    vs.all (guard (a.p*d.p)) && (fusion m n c a.rs d.rs).all (fun t=>vs.any (parallel (m*n) t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem clash_ShortPairRows {D a c x y k t:ℕ} (test:guard D (a,c)=true)
    (xp:0<x) (yp:0<y) (xh:x≤H) (yh:y≤H) (co:x.Coprime y) (ne:x≠y)
    (eq:x^4+y^4=D^3*k^2) (cap:x^4+y^4<N) (line:x ≡ t*y [MOD D^3])
    (aligned:onLine (D^3) t a c=true) : False := by
  obtain ⟨g,good⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨ap,_,short,ac⟩:=of_decide_eq_true g
  obtain ⟨ax,cy⟩:=normalized ap xp co (collinear ap yp short xh yh line aligned)
  simp only [ac.gcd_eq_one,Nat.div_one] at ax cy
  subst a;subst c
  have pos : 0<D^3:=by omega
  have val : (x^4+y^4)/D^3=k^2:=by rw [eq,Nat.mul_div_cancel_left _ pos]
  simp [xh.not_gt,yh.not_gt,cap.not_ge,ne,val,Nat.sqrt_eq] at good

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directions_sound {a d:RootData} {z:ℕ} (ap:a.p.Prime) (dp:d.p.Prime)
    (pass:directions a d z=true) : Excludes (a.p*d.p) (a.p*d.p) := by
  simp only [directions,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨coeff,⟨an,dn,ar,dr⟩⟩,valid⟩,tested⟩:=pass
  have cover:=fusion_covers coeff (a.cover (decide_eq_true ⟨ap,an,ar⟩)) (d.cover (decide_eq_true ⟨dp,dn,dr⟩))
  intro b k x y bound dv xp xy yh co eq cap
  have bp : 0<b:=by
    by_contra! h
    rw [show b=0 by omega] at eq
    simp at eq
    omega
  have same : b=a.p*d.p:=le_antisymm bound (Nat.le_of_dvd bp dv)
  subst b
  have ppos:=Nat.mul_pos ap.pos dp.pos
  have div : (a.p*d.p)^3∣x^4+y^4:=eq ▸ dvd_mul_right _ _
  obtain ⟨t,lt,root,line⟩:=PowerfulLattice.fourth_root_slope (pow_pos ppos 3) co div
  rw [Nat.mul_pow] at lt root
  have member:=cover t root
  rw [Nat.mod_eq_of_lt (show t<den a*den d from lt)] at member
  obtain ⟨v,hv,par⟩:=List.any_eq_true.mp (List.all_eq_true.mp tested t member)
  have g:=List.all_eq_true.mp valid v hv
  rcases v with ⟨u,w⟩
  change (onLine (a.p^3*d.p^3) t u w || onLine (a.p^3*d.p^3) t w u) = true at par
  rw [←Nat.mul_pow] at par
  rcases Bool.or_eq_true_iff.mp par with s|s
  · exact clash_ShortPairRows g xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
  · have flip : guard (a.p*d.p) (w,u)=true:=by
      simpa only [guard,Nat.add_comm,and_assoc,and_left_comm,and_comm,Nat.coprime_comm,
        eq_comm,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm] using g
    exact clash_ShortPairRows flip xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
end PowerfulEuclid.PrimeFactorBound.ShortPairs

namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem zroot_NormalizedQuarticSlopes {n r:ℕ} (dv:n∣r^4+1) : (r:ZMod n)^4= -1:=by
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  linear_combination z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem deroot_NormalizedQuarticSlopes {n r:ℕ} (zero:(r:ZMod n)^4= -1) : n∣r^4+1:=by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast;linear_combination zero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sheets (a d:RootData) (c:ℕ) := fusion (den a) (den d) c [a.lift%(den a)] d.rs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem include_sheet_NormalizedQuarticSlopes {a d:RootData} {c v:ℕ} (coeff:goodCoeff (den a) (den d) c=true)
    (valid:d.ok=true) (root:den d∣v^4+1) (first:v ≡ a.lift [MOD den a]) :
    v%(den a*den d)∈sheets a d c:=by
  obtain ⟨co,am,bm,an,bn⟩:=of_decide_eq_true coeff
  obtain h:=d.cover valid v root
  unfold sheets fusion
  apply List.mem_flatMap.mpr
  refine ⟨a.lift%(den a),by simp,List.mem_map.mpr ⟨v%(den d),h,?_⟩⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · have l:=(((Nat.mod_modEq a.lift (den a)).trans first.symm).mul am).add (bm.mul_left (v%(den d)))
    simpa using l
  · have l:=((an.mul_left (a.lift%(den a))).add ((Nat.mod_modEq v (den d)).mul bn))
    simpa using l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def Orbit4 {n:ℕ} (t w:ZMod n) := w=t ∨ w= -t ∨ w=t^3 ∨ w= -(t^3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem orbit_root_NormalizedQuarticSlopes {n:ℕ} {t w:ZMod n} (root:t^4= -1) (h:Orbit4 t w) : w^4= -1:=by
  have cube : (t^3)^4= -1:=by rw [←pow_mul,show 3*4=4*3 by decide,pow_mul,root];norm_num
  rcases h with e|e|e|e
  · rw [e];exact root
  · rw [e];simpa only [Even.neg_pow (n:=4) (by decide : Even (4:ℕ))] using root
  · rw [e];exact cube
  · rw [e];simpa only [Even.neg_pow (n:=4) (by decide : Even (4:ℕ))] using cube

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_sheets {a d:RootData} {c t:ℕ} (ap:a.p.Prime) (an:a.p≠2) (ar:den a∣a.lift^4+1)
    (dp:d.p.Prime) (dv:d.ok=true) (coeff:goodCoeff (den a) (den d) c=true)
    (quartic:den a*den d∣t^4+1) : ∃ s∈sheets a d c,
    Orbit4 (t:ZMod (den a*den d)) s := by
  let M:=den a*den d
  have mp:0<M:=Nat.mul_pos (pow_pos ap.pos _) (pow_pos dp.pos _)
  let : NeZero M:=⟨mp.ne'⟩
  let project:ZMod M→+*ZMod (den a):=ZMod.castHom (dvd_mul_right _ _) _
  have rt:=zroot_NormalizedQuarticSlopes quartic
  have rtA:=zroot_NormalizedQuarticSlopes ((dvd_mul_right (den a) (den d)).trans quartic)
  have four:=PowerfulHensel.four_roots_prime_power ap an (by decide : 0<3) (zroot_NormalizedQuarticSlopes ar) rtA
  have find : ∃ z:ZMod M,Orbit4 (t:ZMod M) z ∧ project z=a.lift:=by
    rcases four with e|e|e|e
    · exact ⟨t,Or.inl rfl,by rw [map_natCast];exact e.symm⟩
    · exact ⟨-(t:ZMod M),Or.inr (Or.inl rfl),by rw [map_neg,map_natCast];exact e.symm⟩
    · exact ⟨(t:ZMod M)^3,Or.inr (Or.inr (Or.inl rfl)),by rw [map_pow,map_natCast];exact e.symm⟩
    · exact ⟨-((t:ZMod M)^3),Or.inr (Or.inr (Or.inr rfl)),by rw [map_neg,map_pow,map_natCast];exact e.symm⟩
  obtain ⟨z,orbit,pa⟩:=find
  have zc : (z.val:ZMod M)=z:=ZMod.natCast_zmod_val _
  have first : z.val ≡ a.lift [MOD den a]:=by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [←map_natCast project,zc] <;> assumption
  have all : M∣z.val^4+1:=by
    apply deroot_NormalizedQuarticSlopes;rw [zc];exact orbit_root_NormalizedQuarticSlopes rt orbit
  have pick:=include_sheet_NormalizedQuarticSlopes coeff dv ((dvd_mul_left (den d) (den a)).trans all) first
  change z.val%M∈_ at pick
  rw [Nat.mod_eq_of_lt z.val_lt] at pick
  refine ⟨z.val,pick,?_⟩
  change Orbit4 (t:ZMod M) (z.val:ZMod M)
  rwa [zc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem line_equiv_NormalizedQuarticSlopes {M s u v:ℕ} : onLine M s u v=true ↔
    (u:ZMod M)=s*v ∨ (u:ZMod M)= -(s*v):=by
  unfold onLine
  rw [decide_eq_true_eq]
  constructor
  · rintro (l|r)
    · left;simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr l
    · right
      have z:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr r
      push_cast at z;linear_combination z
  · rintro (l|r)
    · left;exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul] using l)
    · right;apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast;linear_combination r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_parallel {M t s u v:ℕ} (rt:M∣t^4+1) (orb:Orbit4 (t:ZMod M) s)
    (line:onLine M s u v=true) : parallel M t (u,v)=true:=by
  change (onLine M t u v || onLine M t v u)=true
  rw [Bool.or_eq_true,line_equiv_NormalizedQuarticSlopes,line_equiv_NormalizedQuarticSlopes]
  obtain al:=line_equiv_NormalizedQuarticSlopes.mp line
  have root:=zroot_NormalizedQuarticSlopes rt
  have rot (e:(u:ZMod M)=t^3*v ∨ (u:ZMod M)= -(t^3*v)) :
      (v:ZMod M)=t*u ∨ (v:ZMod M)= -(t*u):=by
    rcases e with e|e
    · right;rw [e];linear_combination (v:ZMod M)*root
    · left;rw [e];linear_combination (v:ZMod M)*root
  rcases orb with e|e|e|e
  · left;simpa only [e] using al
  · left;rw [e,neg_mul,neg_neg,or_comm] at al;exact al
  · right;apply rot;simpa only [e] using al
  · right;apply rot;rw [e,neg_mul,neg_neg,or_comm] at al;exact al


end PowerfulEuclid.PrimeFactorBound.ShortPairs

namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions PowerfulCRT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checkSheets (D:ℕ) : List ℕ → List (ℕ×ℕ) → Bool
  | [],_=>true
  | _::_,[]=>false
  | t::ts,v::vs=> guard D v && onLine (D^3) t v.1 v.2 && checkSheets D ts vs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sheet_witness {D:ℕ} {ts:List ℕ} {vs:List (ℕ×ℕ)} (ok:checkSheets D ts vs=true)
    {t:ℕ} (mem:t∈ts) : ∃ u w:ℕ,guard D (u,w)=true ∧ onLine (D^3) t u w=true:=by
  induction ts generalizing vs with
  | nil=>simp at mem
  | cons head tail ih=>
    cases vs with
    | nil=>simp [checkSheets] at ok
    | cons v vs=>
      obtain ⟨⟨g,l⟩,next⟩:=Bool.and_eq_true_iff.mp ok |> fun h=>And.intro (Bool.and_eq_true_iff.mp h.1) h.2
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨v.1,v.2,g,l⟩
      · exact ih next m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fourSheet (a d:RootData) (z:ℕ) :=
  let c:=den a*(z%2^64)
  goodCoeff (den a) (den d) c &&
    decide (a.p≠2 ∧ d.p≠2 ∧ den a∣a.lift^4+1 ∧ den d∣d.lift^4+1) &&
    checkSheets (a.p*d.p) (sheets a d c) [vec z 0,vec z 1,vec z 2,vec z 3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourSheet_sound {a d:RootData} {z:ℕ} (ap:a.p.Prime) (dp:d.p.Prime)
    (pass:fourSheet a d z=true) : Excludes (a.p*d.p) (a.p*d.p):=by
  simp only [fourSheet,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨coeff,an,dn,ar,dr⟩,checked⟩:=pass
  intro b k x y bound dv xp xy yh co eq cap
  have bp : 0<b:=by
    by_contra! h
    rw [show b=0 by omega] at eq
    simp at eq;omega
  have same : b=a.p*d.p:=le_antisymm bound (Nat.le_of_dvd bp dv)
  subst b
  have ppos :=Nat.mul_pos ap.pos dp.pos
  have div : (a.p*d.p)^3∣x^4+y^4:=eq ▸ dvd_mul_right _ _
  obtain ⟨t,_,root,line⟩:=PowerfulLattice.fourth_root_slope (pow_pos ppos 3) co div
  have rt : den a*den d∣t^4+1:=by simpa only [den,Nat.mul_pow] using root
  obtain ⟨s,mem,orb⟩:=orbit_sheets ap an ar dp (decide_eq_true ⟨dp,dn,dr⟩) coeff rt
  obtain ⟨u,w,g,along⟩:=sheet_witness checked mem
  have par :=orbit_parallel rt orb (by simpa only [den,Nat.mul_pow] using along : onLine (den a*den d) s u w=true)
  change (onLine (a.p^3*d.p^3) t u w || onLine (a.p^3*d.p^3) t w u)=true at par
  rw [←Nat.mul_pow] at par
  rcases Bool.or_eq_true_iff.mp par with s|s
  · exact PowerfulEuclid.PrimeFactorBound.ShortPairs.clash_ShortPairRows g xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s
  · have flip : guard (a.p*d.p) (w,u)=true:=by
      simpa only [guard,Nat.add_comm,and_assoc,and_left_comm,and_comm,Nat.coprime_comm,
        eq_comm,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm] using g
    exact PowerfulEuclid.PrimeFactorBound.ShortPairs.clash_ShortPairRows flip xp (xp.trans xy) (xy.le.trans yh) yh co xy.ne eq cap line s

end PowerfulEuclid.PrimeFactorBound.ShortPairs

namespace PowerfulEuclid.PrimeFactorBound.NativeSemi
open PowerfulEuclid.Three PowerfulEuclid.Three.Directions ShortPairs
/- Prefixes of Euclid's algorithm supply candidate vectors. Every returned
code is checked by the independent congruence and determinant test. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def findVector (M t:ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Option (ℕ×ℕ)
  | 0,_,_,_,_=>none
  | n+1,r0,r,v0,v=>
    if r=0 then none else
      if H*(r+v)<M then
        let g:=r.gcd v
        let x:=r/g
        let y:=v/g
        if x<2^56 ∧ y<2^56 ∧ onLine M t x y then some (x,y)
        else findVector M t n r (r0%r) v (v0+(r0/r)*v)
      else findVector M t n r (r0%r) v (v0+(r0/r)*v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def appendVectors (M:ℕ) : ℕ→List ℕ→Option ℕ
  | _,[]=>some 0
  | i,t::ts=>do
    let (x,y)←findVector M t 128 M t 0 1
    let rest←appendVectors M (i+1) ts
    return rest+((x+(y<<<56))<<<(64+112*i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def computeCode (a d:RootData) :=
  let m:=den a
  let n:=den d
  let inv:=((Nat.gcdA m n)%(n:ℤ)).toNat
  match appendVectors (m*n) 0 (sheets a d (m*inv)) with
  | none=>0
  | some z=>z+inv


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def check (a d:RootData) : Bool :=
  let b:=a.p*d.p
  if a.p<d.p ∧ 1520417≤b ∧ b%16=1 ∧ b≤1554494099 then
    fourSheet a d (computeCode a d) || pairCheck b a d
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scanPairs (as_ ds:List RootData) : Bool:=ds.all fun d=>as_.all fun a=>check a d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_pair {as_ ds:List RootData} (passed:scanPairs as_ ds=true)
    {a d:RootData} (ha:a∈as_) (hd:d∈ds) (ap:a.p.Prime) (dp:d.p.Prime) (lt:a.p<d.p)
    (floor:1520417≤a.p*d.p) (res:(a.p*d.p)%16=1) (cap:a.p*d.p≤1554494099) :
    Excludes (a.p*d.p) (a.p*d.p):=by
  have test:=List.all_eq_true.mp (List.all_eq_true.mp passed d hd) a ha
  simp only [check,if_pos (And.intro lt (And.intro floor (And.intro res cap))),Bool.or_eq_true] at test
  exact test.elim (fourSheet_sound ap dp) (pair_sound ap dp)
end PowerfulEuclid.PrimeFactorBound.NativeSemi

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def examine (a d : RootData) :=
  let b:=a.p*d.p
  if a.p<d.p ∧ 1520417≤b ∧ b%16=1 then pairCheck b a d else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tile (small high : List RootData) := small.all fun a=>high.all (examine a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile_sound {small high : List RootData} (checked : tile small high=true)
    {a d : RootData} (ma : a∈small) (md : d∈high) (ap : a.p.Prime) (dp : d.p.Prime)
    (lt : a.p<d.p) (large : 1520417≤a.p*d.p) (shape : (a.p*d.p)%16=1) :
    Excludes (a.p*d.p) (a.p*d.p) := by
  have yes:=List.all_eq_true.mp (List.all_eq_true.mp checked a ma) d md
  simp only [examine,if_pos (And.intro lt (And.intro large shape))] at yes
  exact pair_sound ap dp yes
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket37888w1024:List RootData:=[⟨37889,12524142216879⟩,⟨37897,43870029088906⟩,⟨37993,15140957342070⟩,⟨38113,1858742033481⟩,⟨38153,6963266283445⟩,⟨38177,13011133083674⟩,⟨38201,14011892546183⟩,⟨38273,17263906418828⟩,⟨38281,28750246215190⟩,⟨38321,12275209225113⟩,⟨38329,42557028246781⟩,⟨38377,3168437671813⟩,⟨38393,54420780053500⟩,⟨38449,16463936073825⟩,⟨38561,38201427671280⟩,⟨38569,42955319027221⟩,⟨38593,43260535591739⟩,⟨38609,14951563049392⟩,⟨38713,55869252625138⟩,⟨38729,28097833361151⟩,⟨38737,27652069276502⟩,⟨38833,18137271673560⟩,⟨38873,43493026364607⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket37888w1024:Array ℕ:=#[0,0,3,31,13,3,59,5,3,7,43,3,5,0,3,191,7,3,73,109,3,19,5,3,113,41,3,5,0,3,7,11,3,0,31,3,0,5,3,0,19,3,5,13,3,23,67,3,0,0,3,7,5,3,0,0,3,5,7,3,17,0,3,0,11,3,41,5,3,13,0,3,5,79,3,11,137,3,19,7,3,89,5,3,0,0,3,5,0,3,0,23,3,7,17,3,29,5,3,47,7,3,5,0,3,0,0,3,11,83,3,17,5,3,7,197,3,5,0,3,53,7,3,0,59,3,97,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket37888w1024 : ∀ i:Fin 128,let z:=8*(4736+i.val)+1;let w:=fs_SemiBucket37888w1024[i.val]!;z∈bucket37888w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose37888w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:37888≤z) (hi:z<38912) : ∃ A∈bucket37888w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4736,by omega⟩
  have eq : 8*(4736+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket37888w1024 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket0w2048:List RootData:=[⟨17,4514⟩,⟨41,22629⟩,⟨73,91625⟩,⟨89,270241⟩,⟨97,391944⟩,⟨113,823562⟩,⟨137,1992655⟩,⟨193,1048998⟩,⟨233,1620736⟩,⟨241,470221⟩,⟨257,2786458⟩,⟨281,1340430⟩,⟨313,17624592⟩,⟨337,35979553⟩,⟨353,12280447⟩,⟨401,37850836⟩,⟨409,61375292⟩,⟨433,37219735⟩,⟨449,64726166⟩,⟨457,30275086⟩,⟨521,7970573⟩,⟨569,117638182⟩,⟨577,41787885⟩,⟨593,165369709⟩,⟨601,35876153⟩,⟨617,192585305⟩,⟨641,148549504⟩,⟨673,143276925⟩,⟨761,111519358⟩,⟨769,178618110⟩,⟨809,208395403⟩,⟨857,311671858⟩,⟨881,19800256⟩,⟨929,447880861⟩,⟨937,54386358⟩,⟨953,408870199⟩,⟨977,561203894⟩,⟨1009,774624188⟩,⟨1033,239771465⟩,⟨1049,503631655⟩,⟨1097,32470589⟩,⟨1129,1082183320⟩,⟨1153,478878826⟩,⟨1193,112848780⟩,⟨1201,1515860508⟩,⟨1217,336311035⟩,⟨1249,1002032394⟩,⟨1289,1369761798⟩,⟨1297,1228855626⟩,⟨1321,1805661319⟩,⟨1361,455951446⟩,⟨1409,1502178651⟩,⟨1433,1962672283⟩,⟨1481,1536068849⟩,⟨1489,1056900737⟩,⟨1553,3099759374⟩,⟨1601,3032254383⟩,⟨1609,356257714⟩,⟨1657,424957773⟩,⟨1697,4611300817⟩,⟨1721,4296762418⟩,⟨1753,4672292126⟩,⟨1777,4614323569⟩,⟨1801,3457165905⟩,⟨1873,5589426984⟩,⟨1889,6111234156⟩,⟨1913,2948972681⟩,⟨1993,4117993364⟩,⟨2017,6112578572⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket0w2048:Array ℕ:=#[0,3,0,5,3,0,7,3,5,0,3,0,0,3,0,11,3,0,5,3,7,13,3,5,0,3,11,7,3,0,0,3,0,5,3,0,17,3,5,0,3,7,0,3,0,19,3,13,5,3,0,0,3,5,0,3,0,0,3,11,13,3,7,5,3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3,0,11,3,5,0,3,13,17,3,23,7,3,11,5,3,0,0,3,5,13,3,0,19,3,7,29,3,0,5,3,0,7,3,5,11,3,0,0,3,0,31,3,0,5,3,7,0,3,5,0,3,0,7,3,29,23,3,0,5,3,19,0,3,5,0,3,7,11,3,0,0,3,0,5,3,17,0,3,5,19,3,0,0,3,13,0,3,7,5,3,0,37,3,5,7,3,0,13,3,0,11,3,31,5,3,0,0,3,5,17,3,11,29,3,0,7,3,19,5,3,0,0,3,5,23,3,17,0,3,7,41,3,0,5,3,0,7,3,5,0,3,29,0,3,11,0,3,23,5,3,7,43,3,5,0,3,0,7,3,0,17,3,13,5,3,37,11,3,5,0,3,7,0,3,19,13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket0w2048 : ∀ i:Fin 256,let z:=8*(0+i.val)+1;let w:=fs_SemiBucket0w2048[i.val]!;z∈bucket0w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose0w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:0≤z) (hi:z<2048) : ∃ A∈bucket0w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-0,by omega⟩
  have eq : 8*(0+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket0w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket2048w2048:List RootData:=[⟨2081,4400142450⟩,⟨2089,4895259667⟩,⟨2113,5373482832⟩,⟨2129,8775063953⟩,⟨2137,5948775183⟩,⟨2153,6059999827⟩,⟨2161,381074727⟩,⟨2273,7627505635⟩,⟨2281,8431783856⟩,⟨2297,6947844832⟩,⟨2377,8977041799⟩,⟨2393,10226552446⟩,⟨2417,11400857277⟩,⟨2441,6912542287⟩,⟨2473,6855367183⟩,⟨2521,12545141535⟩,⟨2593,10593375407⟩,⟨2609,3800158763⟩,⟨2617,3771621008⟩,⟨2633,11849315345⟩,⟨2657,13441307987⟩,⟨2689,5111284121⟩,⟨2713,2601240738⟩,⟨2729,6062373478⟩,⟨2753,14878787002⟩,⟨2777,4479009191⟩,⟨2801,6457882539⟩,⟨2833,17013258988⟩,⟨2857,8625001090⟩,⟨2897,4464890484⟩,⟨2953,2195739525⟩,⟨2969,19755986728⟩,⟨3001,13705521274⟩,⟨3041,22455941969⟩,⟨3049,10392560232⟩,⟨3089,13434291849⟩,⟨3121,7010065331⟩,⟨3137,16640208188⟩,⟨3169,1669006484⟩,⟨3209,8955122065⟩,⟨3217,11698901012⟩,⟨3257,16684867651⟩,⟨3313,8560786309⟩,⟨3329,1208188061⟩,⟨3361,6958106859⟩,⟨3433,28485576789⟩,⟨3449,34400426974⟩,⟨3457,14240200568⟩,⟨3529,28552589788⟩,⟨3593,36682792427⟩,⟨3617,11090473660⟩,⟨3673,30150017832⟩,⟨3697,20608500730⟩,⟨3761,24386488325⟩,⟨3769,15672493656⟩,⟨3793,26582562469⟩,⟨3833,29303591659⟩,⟨3881,8277840815⟩,⟨3889,40397698595⟩,⟨3929,13017077890⟩,⟨4001,59951993338⟩,⟨4049,58112628044⟩,⟨4057,58377519609⟩,⟨4073,42937746361⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket2048w2048:Array ℕ:=#[3,11,5,3,0,0,3,5,0,3,0,0,3,0,0,3,7,5,3,31,47,3,5,7,3,13,37,3,0,0,3,0,5,3,11,17,3,5,13,3,23,0,3,0,7,3,0,5,3,0,31,3,5,0,3,19,11,3,7,0,3,43,5,3,13,7,3,5,0,3,0,0,3,0,19,3,0,5,3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,0,53,3,5,0,3,7,0,3,13,43,3,0,5,3,23,29,3,5,0,3,0,13,3,41,0,3,7,5,3,0,0,3,5,7,3,0,19,3,11,0,3,0,5,3,29,0,3,5,31,3,0,0,3,53,7,3,0,5,3,17,11,3,5,0,3,0,47,3,7,0,3,11,5,3,19,7,3,5,0,3,0,0,3,23,59,3,13,5,3,7,0,3,5,11,3,43,7,3,0,13,3,0,5,3,11,41,3,5,0,3,7,0,3,47,61,3,37,5,3,0,0,3,5,0,3,13,11,3,0,23,3,7,5,3,0,0,3,5,7,3,0,31,3,59,17,3,41,5,3,0,19,3,5,37,3,0,0,3,0,7,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket2048w2048 : ∀ i:Fin 256,let z:=8*(256+i.val)+1;let w:=fs_SemiBucket2048w2048[i.val]!;z∈bucket2048w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose2048w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:2048≤z) (hi:z<4096) : ∃ A∈bucket2048w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-256,by omega⟩
  have eq : 8*(256+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket2048w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket4096w2048:List RootData:=[⟨4129,8173847628⟩,⟨4153,15663043054⟩,⟨4177,15423941471⟩,⟨4201,16415098275⟩,⟨4217,30488626871⟩,⟨4241,27054002981⟩,⟨4273,27007271188⟩,⟨4289,34098860883⟩,⟨4297,7042792602⟩,⟨4337,4754155122⟩,⟨4409,9258061597⟩,⟨4441,46014962981⟩,⟨4457,29648458307⟩,⟨4481,36093871191⟩,⟨4513,71149794138⟩,⟨4561,68000381689⟩,⟨4649,2122228783⟩,⟨4657,16478757056⟩,⟨4673,86218222387⟩,⟨4721,89111351754⟩,⟨4729,100413825589⟩,⟨4793,20156226798⟩,⟨4801,10526599101⟩,⟨4817,33348605278⟩,⟨4889,64675914480⟩,⟨4937,85232491520⟩,⟨4969,111139029861⟩,⟨4993,6901691548⟩,⟨5009,121341237805⟩,⟨5081,1439352045⟩,⟨5113,77472330299⟩,⟨5153,5490723765⟩,⟨5209,104485485372⟩,⟨5233,120938186628⟩,⟨5273,58689256124⟩,⟨5281,137155328729⟩,⟨5297,49964544367⟩,⟨5393,10547931212⟩,⟨5417,113867540281⟩,⟨5441,112682169879⟩,⟨5449,104182177374⟩,⟨5521,19269607270⟩,⟨5569,14799657493⟩,⟨5641,133149093971⟩,⟨5657,73698999393⟩,⟨5689,156502627750⟩,⟨5737,114121051886⟩,⟨5801,55494248720⟩,⟨5849,149741292136⟩,⟨5857,21919236902⟩,⟨5881,102399918292⟩,⟨5897,102935648951⟩,⟨5953,144726164019⟩,⟨6073,77408552469⟩,⟨6089,100989150325⟩,⟨6113,29750626881⟩,⟨6121,219488854206⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket4096w2048:Array ℕ:=#[17,5,3,13,0,3,5,0,3,11,0,3,7,0,3,0,5,3,0,7,3,5,0,3,0,0,3,19,29,3,0,5,3,7,17,3,5,23,3,0,7,3,11,0,3,0,5,3,0,67,3,5,0,3,7,13,3,29,0,3,23,5,3,43,11,3,5,41,3,0,0,3,0,31,3,7,5,3,0,0,3,5,7,3,19,17,3,0,0,3,0,5,3,47,13,3,5,11,3,0,59,3,17,7,3,0,5,3,11,0,3,5,0,3,0,29,3,7,71,3,13,5,3,0,7,3,5,0,3,23,11,3,0,13,3,31,5,3,7,0,3,5,0,3,29,7,3,0,0,3,0,5,3,17,73,3,5,53,3,7,19,3,0,11,3,0,5,3,0,0,3,5,13,3,11,23,3,37,0,3,7,5,3,67,0,3,5,7,3,71,41,3,43,0,3,0,5,3,13,0,3,5,29,3,17,0,3,11,7,3,53,5,3,0,37,3,5,19,3,0,0,3,7,0,3,0,5,3,31,7,3,5,0,3,47,43,3,13,17,3,11,5,3,7,23,3,5,0,3,0,7,3,0,0,3,17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket4096w2048 : ∀ i:Fin 256,let z:=8*(512+i.val)+1;let w:=fs_SemiBucket4096w2048[i.val]!;z∈bucket4096w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose4096w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:4096≤z) (hi:z<6144) : ∃ A∈bucket4096w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-512,by omega⟩
  have eq : 8*(512+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket4096w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket6144w2048:List RootData:=[⟨6217,85153056985⟩,⟨6257,5841592575⟩,⟨6329,213153407087⟩,⟨6337,175162325628⟩,⟨6353,205175796032⟩,⟨6361,133510478872⟩,⟨6449,248705147526⟩,⟨6473,5771003241⟩,⟨6481,271695153368⟩,⟨6521,271804416108⟩,⟨6529,157299219744⟩,⟨6553,63456883695⟩,⟨6569,93208152653⟩,⟨6577,116742003219⟩,⟨6673,243176074272⟩,⟨6689,130125527801⟩,⟨6737,61210535187⟩,⟨6761,208153264805⟩,⟨6793,41476557705⟩,⟨6833,205113965196⟩,⟨6841,190985967709⟩,⟨6857,25510350213⟩,⟨6961,313903511128⟩,⟨6977,114654961844⟩,⟨7001,197040236061⟩,⟨7057,109071918459⟩,⟨7121,150452056594⟩,⟨7129,248185220415⟩,⟨7177,156801690284⟩,⟨7193,50191583865⟩,⟨7297,107445803507⟩,⟨7321,245608480659⟩,⟨7369,342975441861⟩,⟨7393,224967247904⟩,⟨7417,208316764245⟩,⟨7433,171973760739⟩,⟨7457,390941895859⟩,⟨7481,15953419873⟩,⟨7489,248368754048⟩,⟨7529,202128224275⟩,⟨7537,291271734689⟩,⟨7561,202333504820⟩,⟨7577,104440895752⟩,⟨7649,82109105026⟩,⟨7673,346330338914⟩,⟨7681,330757180067⟩,⟨7753,111726028859⟩,⟨7793,429843335438⟩,⟨7817,133135132924⟩,⟨7841,110766456168⟩,⟨7873,334487210030⟩,⟨7937,478722651832⟩,⟨7993,49839873574⟩,⟨8009,400403141358⟩,⟨8017,307326145980⟩,⟨8081,279498215048⟩,⟨8089,323975231182⟩,⟨8161,14023875170⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket6144w2048:Array ℕ:=#[5,3,61,31,3,5,11,3,7,0,3,23,79,3,0,5,3,11,19,3,5,59,3,0,0,3,0,0,3,7,5,3,37,13,3,5,7,3,0,11,3,0,0,3,73,5,3,0,0,3,5,0,3,0,0,3,19,7,3,13,5,3,29,61,3,5,0,3,0,37,3,7,11,3,0,5,3,0,7,3,5,0,3,11,17,3,0,0,3,0,5,3,7,83,3,5,31,3,13,7,3,17,0,3,0,5,3,0,43,3,5,13,3,7,0,3,11,73,3,47,5,3,0,0,3,5,23,3,67,0,3,0,19,3,7,5,3,13,11,3,5,7,3,37,0,3,71,0,3,11,5,3,17,0,3,5,0,3,31,0,3,0,7,3,0,5,3,0,0,3,5,11,3,0,0,3,7,0,3,0,5,3,11,7,3,5,17,3,0,13,3,0,0,3,43,5,3,7,59,3,5,0,3,17,7,3,0,29,3,0,5,3,0,47,3,5,0,3,7,53,3,41,89,3,0,5,3,19,13,3,5,0,3,0,0,3,29,11,3,7,5,3,0,0,3,5,7,3,11,79,3,31,0,3,13,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket6144w2048 : ∀ i:Fin 256,let z:=8*(768+i.val)+1;let w:=fs_SemiBucket6144w2048[i.val]!;z∈bucket6144w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose6144w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:6144≤z) (hi:z<8192) : ∃ A∈bucket6144w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-768,by omega⟩
  have eq : 8*(768+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket6144w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket8192w2048:List RootData:=[⟨8209,406067943118⟩,⟨8233,367621979731⟩,⟨8273,137189146163⟩,⟨8297,176204347054⟩,⟨8329,486896762465⟩,⟨8353,135100486274⟩,⟨8369,78336708875⟩,⟨8377,575236057718⟩,⟨8513,74231384828⟩,⟨8521,153448186703⟩,⟨8537,406030294290⟩,⟨8609,119281096065⟩,⟨8641,445736270252⟩,⟨8681,319272663296⟩,⟨8689,587592967356⟩,⟨8713,564628563794⟩,⟨8737,662045392546⟩,⟨8753,358122803520⟩,⟨8761,530944312943⟩,⟨8849,212527755724⟩,⟨8929,295626989542⟩,⟨8969,156012329433⟩,⟨9001,239964808408⟩,⟨9041,575752701908⟩,⟨9049,611585009646⟩,⟨9137,608392444991⟩,⟨9161,702329370939⟩,⟨9209,247538487576⟩,⟨9241,607286079291⟩,⟨9257,353130058861⟩,⟨9281,463409804227⟩,⟨9337,298648947785⟩,⟨9377,609824650737⟩,⟨9433,27256130599⟩,⟨9473,807282661048⟩,⟨9497,807601377724⟩,⟨9521,615657284804⟩,⟨9601,269973789506⟩,⟨9649,680649869161⟩,⟨9689,894552792575⟩,⟨9697,308583061921⟩,⟨9721,184187253400⟩,⟨9769,520059222827⟩,⟨9817,771354467126⟩,⟨9833,304336402154⟩,⟨9857,453333951630⟩,⟨9929,793028258231⟩,⟨10009,583122274519⟩,⟨10169,166244371977⟩,⟨10177,341577356866⟩,⟨10193,562255953618⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket8192w2048:Array ℕ:=#[3,59,0,3,5,0,3,73,23,3,0,7,3,0,5,3,53,0,3,5,0,3,0,0,3,7,31,3,19,5,3,23,7,3,5,37,3,13,29,3,0,0,3,0,5,3,7,11,3,5,13,3,0,7,3,89,0,3,11,5,3,0,0,3,5,0,3,7,0,3,0,0,3,67,5,3,13,23,3,5,11,3,0,17,3,19,83,3,7,5,3,11,0,3,5,7,3,0,47,3,17,0,3,71,5,3,0,0,3,5,43,3,61,11,3,13,7,3,0,5,3,0,53,3,5,29,3,0,13,3,7,0,3,0,5,3,0,7,3,5,67,3,19,0,3,47,11,3,0,5,3,7,97,3,5,0,3,11,7,3,0,19,3,0,5,3,0,13,3,5,41,3,7,61,3,53,0,3,59,5,3,31,0,3,5,17,3,0,0,3,11,0,3,7,5,3,43,0,3,5,7,3,17,0,3,0,13,3,0,5,3,41,11,3,5,23,3,0,19,3,37,7,3,11,5,3,73,0,3,5,79,3,13,89,3,7,17,3,23,5,3,29,7,3,5,11,3,0,0,3,0,101,3,17,5,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket8192w2048 : ∀ i:Fin 256,let z:=8*(1024+i.val)+1;let w:=fs_SemiBucket8192w2048[i.val]!;z∈bucket8192w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose8192w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:8192≤z) (hi:z<10240) : ∃ A∈bucket8192w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-1024,by omega⟩
  have eq : 8*(1024+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket8192w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket10240w2048:List RootData:=[⟨10273,517940011478⟩,⟨10289,300780182131⟩,⟨10313,536493810519⟩,⟨10321,833539251179⟩,⟨10337,288129442022⟩,⟨10369,366960416631⟩,⟨10433,437772878749⟩,⟨10457,304268563425⟩,⟨10513,140547607926⟩,⟨10529,896162503294⟩,⟨10601,1009344889742⟩,⟨10657,119480349382⟩,⟨10729,625458316131⟩,⟨10753,414474363427⟩,⟨10889,490662256208⟩,⟨10937,576440790564⟩,⟨10993,443088658824⟩,⟨11057,860343461513⟩,⟨11113,1329731155459⟩,⟨11161,277132672545⟩,⟨11177,836742740734⟩,⟨11257,1255650641972⟩,⟨11273,219163120046⟩,⟨11321,1093094234637⟩,⟨11329,352894428880⟩,⟨11353,499013768684⟩,⟨11369,227405204205⟩,⟨11393,926536823020⟩,⟨11489,918063739943⟩,⟨11497,368482759998⟩,⟨11593,358940254076⟩,⟨11617,489062762132⟩,⟨11633,1114175825845⟩,⟨11657,151825673815⟩,⟨11681,1079092688386⟩,⟨11689,521600992714⟩,⟨11777,1071421273227⟩,⟨11801,975446411812⟩,⟨11833,1625103649779⟩,⟨11897,949662489917⟩,⟨11953,549996061324⟩,⟨11969,264664779867⟩,⟨12041,320114731029⟩,⟨12049,539569394459⟩,⟨12073,1378948122284⟩,⟨12097,1696470584683⟩,⟨12113,63466825984⟩,⟨12161,1498983566266⟩,⟨12241,1056597330277⟩,⟨12281,1560486508947⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket10240w2048:Array ℕ:=#[7,37,3,5,0,3,0,7,3,0,0,3,0,5,3,13,0,3,5,19,3,7,11,3,0,53,3,0,5,3,47,17,3,5,0,3,0,41,3,61,59,3,7,5,3,0,103,3,5,7,3,23,0,3,13,11,3,19,5,3,71,0,3,5,0,3,11,13,3,43,7,3,29,5,3,37,19,3,5,83,3,0,17,3,7,67,3,0,5,3,97,7,3,5,0,3,101,23,3,11,61,3,0,5,3,7,13,3,5,0,3,31,7,3,19,0,3,0,5,3,23,11,3,5,47,3,7,0,3,0,29,3,11,5,3,0,0,3,5,0,3,0,31,3,0,13,3,7,5,3,17,107,3,5,7,3,0,0,3,29,41,3,83,5,3,11,23,3,5,0,3,13,0,3,0,7,3,0,5,3,0,0,3,5,13,3,37,11,3,7,19,3,0,5,3,0,7,3,5,0,3,17,71,3,31,109,3,0,5,3,7,79,3,5,0,3,0,7,3,67,11,3,61,5,3,0,0,3,5,0,3,7,0,3,0,17,3,53,5,3,0,43,3,5,89,3,29,19,3,13,0,3,7,5,3,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket10240w2048 : ∀ i:Fin 256,let z:=8*(1280+i.val)+1;let w:=fs_SemiBucket10240w2048[i.val]!;z∈bucket10240w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose10240w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:10240≤z) (hi:z<12288) : ∃ A∈bucket10240w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-1280,by omega⟩
  have eq : 8*(1280+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket10240w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket12288w2048:List RootData:=[⟨12289,1033022982822⟩,⟨12329,1592943671299⟩,⟨12377,792217039464⟩,⟨12401,885228838345⟩,⟨12409,5217785183⟩,⟨12433,1252311763975⟩,⟨12457,17667340137⟩,⟨12473,393657337117⟩,⟨12497,1176227323329⟩,⟨12553,1764435882254⟩,⟨12569,394174021889⟩,⟨12577,615555756314⟩,⟨12601,786514805193⟩,⟨12641,880119325281⟩,⟨12689,534987495106⟩,⟨12697,97918111024⟩,⟨12713,1615045601713⟩,⟨12721,1671525178584⟩,⟨12809,1561590672238⟩,⟨12841,1546094237298⟩,⟨12889,934413555595⟩,⟨12953,5899650414⟩,⟨13001,2119780604356⟩,⟨13009,1439760735490⟩,⟨13033,54975038256⟩,⟨13049,479995981017⟩,⟨13121,1185003181165⟩,⟨13177,1792979750853⟩,⟨13217,533114012074⟩,⟨13241,1170745844066⟩,⟨13249,65031686062⟩,⟨13297,534681438876⟩,⟨13313,22521031096⟩,⟨13337,94249316266⟩,⟨13417,2412344842178⟩,⟨13441,1278177281203⟩,⟨13457,2166929957825⟩,⟨13513,401161077561⟩,⟨13537,2192973922707⟩,⟨13553,2042370258362⟩,⟨13577,1039023744844⟩,⟨13633,1062336033996⟩,⟨13649,478041896438⟩,⟨13681,2461592716536⟩,⟨13697,1413860922649⟩,⟨13721,1290159556624⟩,⟨13729,935699288133⟩,⟨13841,2016195300936⟩,⟨13873,1760602759433⟩,⟨13913,1203441112243⟩,⟨13921,33719396479⟩,⟨14009,1374044578460⟩,⟨14033,2184252974957⟩,⟨14057,290609245716⟩,⟨14081,2485301096164⟩,⟨14153,1344031199506⟩,⟨14177,781834272571⟩,⟨14249,1367685869147⟩,⟨14281,1093869618163⟩,⟨14321,1372518035816⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket12288w2048:Array ℕ:=#[0,3,5,7,3,0,13,3,11,47,3,0,5,3,0,0,3,5,0,3,59,0,3,0,7,3,0,5,3,19,11,3,5,0,3,0,0,3,7,0,3,11,5,3,0,7,3,5,19,3,0,0,3,0,0,3,47,5,3,7,113,3,5,11,3,0,7,3,41,0,3,13,5,3,11,0,3,5,37,3,7,17,3,0,13,3,19,5,3,0,0,3,5,0,3,0,11,3,17,103,3,7,5,3,0,19,3,5,7,3,13,0,3,79,43,3,0,5,3,0,0,3,5,13,3,97,0,3,0,7,3,0,5,3,31,29,3,5,59,3,11,0,3,7,0,3,0,5,3,13,7,3,5,0,3,83,0,3,0,71,3,0,5,3,7,31,3,5,0,3,0,7,3,11,0,3,0,5,3,0,0,3,5,17,3,7,23,3,13,37,3,41,5,3,0,11,3,5,0,3,17,13,3,0,0,3,7,5,3,23,61,3,5,7,3,0,107,3,0,19,3,0,5,3,0,73,3,5,11,3,71,67,3,0,7,3,0,5,3,11,13,3,5,43,3,0,53,3,7,0,3,17,5,3,0,7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket12288w2048 : ∀ i:Fin 256,let z:=8*(1536+i.val)+1;let w:=fs_SemiBucket12288w2048[i.val]!;z∈bucket12288w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose12288w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:12288≤z) (hi:z<14336) : ∃ A∈bucket12288w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-1536,by omega⟩
  have eq : 8*(1536+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket12288w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket14336w2048:List RootData:=[⟨14369,1492837664257⟩,⟨14401,1557943064733⟩,⟨14449,673310353075⟩,⟨14489,2441766588366⟩,⟨14537,2738487916965⟩,⟨14561,2259001006306⟩,⟨14593,4533706545⟩,⟨14633,993182404832⟩,⟨14657,441059623883⟩,⟨14713,1814617520812⟩,⟨14737,1005947862551⟩,⟨14753,1345595821737⟩,⟨14897,2964651556611⟩,⟨14929,161533028200⟩,⟨14969,2440673673952⟩,⟨15017,738474570195⟩,⟨15073,2969414118429⟩,⟨15121,751306920421⟩,⟨15137,2309005158840⟩,⟨15161,1920922600123⟩,⟨15193,2269793729117⟩,⟨15217,500576010870⟩,⟨15233,2396353920890⟩,⟨15241,3243036224168⟩,⟨15289,2859303588389⟩,⟨15313,3200545822958⟩,⟨15329,529186298233⟩,⟨15361,2871895661603⟩,⟨15377,1504317861287⟩,⟨15401,2119704324430⟩,⟨15473,3181446318592⟩,⟨15497,2111016289138⟩,⟨15569,3380651092345⟩,⟨15601,3731407709577⟩,⟨15641,433811856570⟩,⟨15649,359820165436⟩,⟨15737,2736835628901⟩,⟨15761,912490246578⟩,⟨15809,2688620060029⟩,⟨15817,657363419762⟩,⟨15881,2138704187842⟩,⟨15889,3770730158808⟩,⟨15913,1362409670720⟩,⟨15937,1951948879189⟩,⟨16001,2298639038850⟩,⟨16033,1455892161343⟩,⟨16057,1881431960952⟩,⟨16073,3658487897518⟩,⟨16097,1057679912660⟩,⟨16193,1858395324141⟩,⟨16217,3427118649659⟩,⟨16249,778117884277⟩,⟨16273,42355736793⟩,⟨16361,4170237949615⟩,⟨16369,482756483969⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket14336w2048:Array ℕ:=#[3,5,31,3,0,11,3,37,0,3,13,5,3,7,0,3,5,41,3,0,7,3,23,13,3,0,5,3,0,17,3,5,0,3,7,47,3,0,11,3,0,5,3,53,37,3,5,0,3,11,0,3,0,29,3,7,5,3,19,59,3,5,7,3,31,83,3,107,23,3,0,5,3,43,0,3,5,19,3,0,17,3,11,7,3,0,5,3,13,101,3,5,0,3,79,31,3,7,0,3,0,5,3,0,7,3,5,0,3,67,0,3,0,0,3,11,5,3,7,0,3,5,0,3,0,7,3,13,0,3,0,5,3,0,19,3,5,11,3,7,13,3,0,113,3,0,5,3,11,53,3,5,103,3,0,37,3,31,0,3,7,5,3,0,0,3,5,7,3,29,11,3,19,79,3,0,5,3,0,13,3,5,17,3,0,0,3,71,7,3,101,5,3,0,0,3,5,0,3,17,0,3,7,11,3,13,5,3,0,7,3,5,0,3,11,0,3,0,13,3,0,5,3,7,127,3,5,29,3,19,7,3,0,17,3,0,5,3,109,0,3,5,0,3,7,43,3,11,19,3,17,5,3,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket14336w2048 : ∀ i:Fin 256,let z:=8*(1792+i.val)+1;let w:=fs_SemiBucket14336w2048[i.val]!;z∈bucket14336w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose14336w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:14336≤z) (hi:z<16384) : ∃ A∈bucket14336w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-1792,by omega⟩
  have eq : 8*(1792+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket14336w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket16384w2048:List RootData:=[⟨16417,218200412286⟩,⟨16433,360408136151⟩,⟨16481,1357220244262⟩,⟨16529,1887011447741⟩,⟨16553,2115964991323⟩,⟨16561,3365534864271⟩,⟨16633,588502426016⟩,⟨16649,3888180961592⟩,⟨16657,3793883541524⟩,⟨16673,2447648840523⟩,⟨16729,331956694424⟩,⟨16889,1194852921572⟩,⟨16921,4575092912563⟩,⟨16937,2825679704604⟩,⟨16993,1653197279461⟩,⟨17033,2793496083553⟩,⟨17041,4348219973629⟩,⟨17137,971384660326⟩,⟨17209,2664219825594⟩,⟨17257,4244598560668⟩,⟨17321,2235571099610⟩,⟨17377,1158747428626⟩,⟨17393,495973788296⟩,⟨17401,381967007090⟩,⟨17417,3380414371203⟩,⟨17449,2835523422027⟩,⟨17489,453406541773⟩,⟨17497,1098598343585⟩,⟨17569,3965648147344⟩,⟨17609,4592183586325⟩,⟨17657,138415239720⟩,⟨17681,4438368765417⟩,⟨17713,5054344366375⟩,⟨17729,1952086371607⟩,⟨17737,4194334510779⟩,⟨17761,16348320788⟩,⟨17881,2552754303451⟩,⟨17921,2539065833004⟩,⟨17929,4918449165444⟩,⟨17977,1522607710864⟩,⟨18041,2977824289059⟩,⟨18049,574394974374⟩,⟨18089,2052697178303⟩,⟨18097,4114720283929⟩,⟨18121,2443556801219⟩,⟨18169,569250306278⟩,⟨18217,5824672483802⟩,⟨18233,3598989485137⟩,⟨18257,4555016465780⟩,⟨18289,1435193375117⟩,⟨18313,2624827420074⟩,⟨18329,5420842055745⟩,⟨18353,1120126391606⟩,⟨18401,1569772625868⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket16384w2048:Array ℕ:=#[5,13,3,61,0,3,0,41,3,7,5,3,0,11,3,5,7,3,0,23,3,0,0,3,11,5,3,13,17,3,5,0,3,0,0,3,0,7,3,59,5,3,23,0,3,5,11,3,41,19,3,7,53,3,67,5,3,11,7,3,5,47,3,0,61,3,13,0,3,0,5,3,7,71,3,5,0,3,73,7,3,0,0,3,37,5,3,19,23,3,5,109,3,7,0,3,17,131,3,89,5,3,103,0,3,5,19,3,47,0,3,23,11,3,7,5,3,0,13,3,5,7,3,11,0,3,0,0,3,0,5,3,107,0,3,5,101,3,0,0,3,83,7,3,13,5,3,17,0,3,5,73,3,0,79,3,7,13,3,0,5,3,0,7,3,5,0,3,0,0,3,41,0,3,29,5,3,7,11,3,5,17,3,13,7,3,61,0,3,11,5,3,0,0,3,5,13,3,7,0,3,19,47,3,43,5,3,0,0,3,5,11,3,0,0,3,59,0,3,7,5,3,11,0,3,5,7,3,131,0,3,0,17,3,0,5,3,101,0,3,5,0,3,0,11,3,0,7,3,17,5,3,0,41,3,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket16384w2048 : ∀ i:Fin 256,let z:=8*(2048+i.val)+1;let w:=fs_SemiBucket16384w2048[i.val]!;z∈bucket16384w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose16384w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:16384≤z) (hi:z<18432) : ∃ A∈bucket16384w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-2048,by omega⟩
  have eq : 8*(2048+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket16384w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket18432w2048:List RootData:=[⟨18433,6255284024053⟩,⟨18457,1181141648216⟩,⟨18481,3290670962766⟩,⟨18521,4185101773135⟩,⟨18553,237214639698⟩,⟨18593,3101645678112⟩,⟨18617,4625480984166⟩,⟨18713,2147003136664⟩,⟨18793,4571382998798⟩,⟨18913,378987847603⟩,⟨19001,2070779319454⟩,⟨19009,2822893653008⟩,⟨19073,152783435500⟩,⟨19081,6092389498488⟩,⟨19121,4828674924949⟩,⟨19249,4646336474913⟩,⟨19273,7082803038392⟩,⟨19289,168886173952⟩,⟨19417,566473843882⟩,⟨19433,5228601245192⟩,⟨19441,1039970264912⟩,⟨19457,2162793439606⟩,⟨19489,4907530553702⟩,⟨19553,5741848212716⟩,⟨19577,2893634050452⟩,⟨19609,653775033418⟩,⟨19681,7502349603695⟩,⟨19697,6430019518451⟩,⟨19753,4487295169788⟩,⟨19777,4810129211833⟩,⟨19793,4460603463936⟩,⟨19801,3181398580387⟩,⟨19841,3947324238148⟩,⟨19889,930334346611⟩,⟨19913,2689685816010⟩,⟨19937,7844909037119⟩,⟨19961,5916523756726⟩,⟨19993,5488406171054⟩,⟨20089,517605267889⟩,⟨20113,4235962605786⟩,⟨20129,5206207374208⟩,⟨20161,249694645507⟩,⟨20177,3774704398093⟩,⟨20201,3403065634768⟩,⟨20233,4821036333230⟩,⟨20249,7379067306170⟩,⟨20297,698084577496⟩,⟨20353,7652289743833⟩,⟨20369,8312670122437⟩,⟨20393,3276116963996⟩,⟨20441,98029101022⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket18432w2048:Array ℕ:=#[0,3,19,0,3,7,0,3,53,5,3,0,7,3,5,0,3,31,13,3,0,11,3,0,5,3,7,17,3,5,71,3,11,7,3,0,97,3,41,5,3,73,137,3,5,0,3,7,31,3,37,83,3,109,5,3,79,13,3,5,0,3,23,29,3,11,67,3,7,5,3,0,0,3,5,7,3,43,17,3,0,0,3,13,5,3,0,11,3,5,107,3,29,127,3,17,7,3,11,5,3,71,0,3,5,0,3,0,23,3,7,139,3,61,5,3,19,7,3,5,11,3,13,0,3,0,0,3,0,5,3,7,0,3,5,13,3,59,7,3,0,31,3,0,5,3,17,0,3,5,29,3,7,11,3,103,0,3,0,5,3,13,109,3,5,0,3,53,0,3,0,0,3,7,5,3,0,23,3,5,7,3,0,101,3,0,11,3,0,5,3,0,19,3,5,0,3,11,37,3,13,7,3,31,5,3,43,0,3,5,0,3,0,13,3,7,0,3,0,5,3,0,7,3,5,0,3,0,47,3,11,17,3,0,5,3,7,29,3,5,0,3,0,7,3,0,23,3,17,5,3,0,11,3,5,59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket18432w2048 : ∀ i:Fin 256,let z:=8*(2304+i.val)+1;let w:=fs_SemiBucket18432w2048[i.val]!;z∈bucket18432w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose18432w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:18432≤z) (hi:z<20480) : ∃ A∈bucket18432w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-2304,by omega⟩
  have eq : 8*(2304+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket18432w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket20480w2048:List RootData:=[⟨20521,1812497277973⟩,⟨20593,5400416515912⟩,⟨20641,6087139052168⟩,⟨20681,2787627467095⟩,⟨20753,2694543092902⟩,⟨20809,1400706854405⟩,⟨20849,5993299770616⟩,⟨20857,2026417930784⟩,⟨20873,4964572477667⟩,⟨20897,7096944281523⟩,⟨20921,1363051096028⟩,⟨20929,9138154378760⟩,⟨21001,3444912748431⟩,⟨21017,6835117141930⟩,⟨21089,641718947741⟩,⟨21121,5612571910573⟩,⟨21169,7572034106815⟩,⟨21193,8953312690510⟩,⟨21313,1614233014540⟩,⟨21377,4620157470850⟩,⟨21401,5870471408908⟩,⟨21433,2245705425576⟩,⟨21481,9010661110554⟩,⟨21521,8389607380678⟩,⟨21529,908668083634⟩,⟨21569,3567356081742⟩,⟨21577,1282947481923⟩,⟨21601,4642073083058⟩,⟨21617,4161288404939⟩,⟨21649,1978913005609⟩,⟨21673,6528319642104⟩,⟨21713,8492521996771⟩,⟨21737,261415682580⟩,⟨21817,7536789161374⟩,⟨21841,3331735907194⟩,⟨21881,607393907375⟩,⟨21929,6679112470654⟩,⟨21937,761446178669⟩,⟨21961,10246278442402⟩,⟨21977,8107606506101⟩,⟨22073,3055055599411⟩,⟨22129,6828031797098⟩,⟨22153,5228821734619⟩,⟨22193,6029002991735⟩,⟨22273,9176995945903⟩,⟨22369,3715870978963⟩,⟨22409,2999056240487⟩,⟨22433,10488186098745⟩,⟨22441,2565394187090⟩,⟨22481,7192701844140⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket20480w2048:Array ℕ:=#[3,7,103,3,73,0,3,11,5,3,29,67,3,5,0,3,37,53,3,47,0,3,7,5,3,0,17,3,5,7,3,19,89,3,0,13,3,79,5,3,11,0,3,5,83,3,0,0,3,0,7,3,0,5,3,0,0,3,5,23,3,13,11,3,7,0,3,0,5,3,53,7,3,5,13,3,0,17,3,43,0,3,23,5,3,7,0,3,5,0,3,127,7,3,17,11,3,29,5,3,13,61,3,5,0,3,7,19,3,131,41,3,0,5,3,0,79,3,5,0,3,89,43,3,109,0,3,7,5,3,0,0,3,5,7,3,0,0,3,11,0,3,0,5,3,17,0,3,5,0,3,23,13,3,0,7,3,0,5,3,47,11,3,5,19,3,113,0,3,7,0,3,11,5,3,0,7,3,5,17,3,0,0,3,29,0,3,0,5,3,7,13,3,5,11,3,17,7,3,0,71,3,19,5,3,11,0,3,5,0,3,7,67,3,0,149,3,13,5,3,23,19,3,5,0,3,31,11,3,53,13,3,7,5,3,59,0,3,5,7,3,0,29,3,0,0,3,17,5,3,0,43,3,5,47,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket20480w2048 : ∀ i:Fin 256,let z:=8*(2560+i.val)+1;let w:=fs_SemiBucket20480w2048[i.val]!;z∈bucket20480w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose20480w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:20480≤z) (hi:z<22528) : ∃ A∈bucket20480w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-2560,by omega⟩
  have eq : 8*(2560+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket20480w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket22528w2048:List RootData:=[⟨22697,2134679808900⟩,⟨22721,6249991700712⟩,⟨22769,4445929631904⟩,⟨22777,4358525227482⟩,⟨22817,11306680676553⟩,⟨22921,5867941623590⟩,⟨22937,7510397893074⟩,⟨22961,3611669969358⟩,⟨22993,8225421482480⟩,⟨23017,6239724852352⟩,⟨23041,6867740646431⟩,⟨23057,4001665774510⟩,⟨23081,7731023438122⟩,⟨23201,2219197314354⟩,⟨23209,3691931408030⟩,⟨23297,11846187228266⟩,⟨23321,10169049469897⟩,⟨23369,7345021877925⟩,⟨23417,9139398933617⟩,⟨23473,8155454472980⟩,⟨23497,12339082147267⟩,⟨23537,2448684659640⟩,⟨23561,7546805991808⟩,⟨23593,12080194210813⟩,⟨23609,5175674181773⟩,⟨23633,5220379065234⟩,⟨23689,11427541769763⟩,⟨23753,8619679296029⟩,⟨23761,8302612491702⟩,⟨23801,6237851250268⟩,⟨23833,4742569475217⟩,⟨23857,5803981636298⟩,⟨23873,8095834939011⟩,⟨23929,7983079293917⟩,⟨23977,5602910130698⟩,⟨23993,2203065830494⟩,⟨24001,12273384317966⟩,⟨24049,4463200684688⟩,⟨24097,11520787841753⟩,⟨24113,12827722282153⟩,⟨24121,8789808900145⟩,⟨24137,964095589661⟩,⟨24169,8597829303485⟩,⟨24281,665696986330⟩,⟨24329,9977093763009⟩,⟨24337,10123398329462⟩,⟨24473,3818967837726⟩,⟨24481,239566427331⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket22528w2048:Array ℕ:=#[13,31,3,19,7,3,107,5,3,97,23,3,5,13,3,11,139,3,7,37,3,0,5,3,0,7,3,5,61,3,0,0,3,23,151,3,0,5,3,7,73,3,5,89,3,47,7,3,11,0,3,0,5,3,0,103,3,5,0,3,7,0,3,31,0,3,0,5,3,0,11,3,5,29,3,101,17,3,13,19,3,7,5,3,0,0,3,5,7,3,67,13,3,17,31,3,0,5,3,0,41,3,5,11,3,0,97,3,149,7,3,0,5,3,11,131,3,5,0,3,83,0,3,7,43,3,0,5,3,0,7,3,5,0,3,0,11,3,0,47,3,41,5,3,7,0,3,5,23,3,61,7,3,0,0,3,13,5,3,0,29,3,5,0,3,7,0,3,0,11,3,23,5,3,19,0,3,5,17,3,11,0,3,0,0,3,7,5,3,29,0,3,5,7,3,13,0,3,0,0,3,0,5,3,37,0,3,5,13,3,43,61,3,11,7,3,127,5,3,0,107,3,5,41,3,0,0,3,7,17,3,19,5,3,13,7,3,5,53,3,23,37,3,0,0,3,11,5,3,7,19,3,5,43,3,79]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket22528w2048 : ∀ i:Fin 256,let z:=8*(2816+i.val)+1;let w:=fs_SemiBucket22528w2048[i.val]!;z∈bucket22528w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose22528w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:22528≤z) (hi:z<24576) : ∃ A∈bucket22528w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-2816,by omega⟩
  have eq : 8*(2816+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket22528w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket24576w2048:List RootData:=[⟨24593,9673471822627⟩,⟨24697,7119337862122⟩,⟨24793,10148474293887⟩,⟨24809,5587068467107⟩,⟨24841,1642478898594⟩,⟨24889,10806318494401⟩,⟨24953,15352436167590⟩,⟨24977,8130588559165⟩,⟨25033,14892203029888⟩,⟨25057,989595990404⟩,⟨25073,5160292807522⟩,⟨25097,9142934764346⟩,⟨25121,7660267630023⟩,⟨25153,5666175911071⟩,⟨25169,1864173770100⟩,⟨25321,3554427164799⟩,⟨25409,153927213011⟩,⟨25457,15485645160996⟩,⟨25537,4847228229648⟩,⟨25561,4189555858768⟩,⟨25577,4338506153153⟩,⟨25601,2184119219868⟩,⟨25609,6016585389529⟩,⟨25633,8416697138647⟩,⟨25657,4041232342183⟩,⟨25673,971952535164⟩,⟨25793,7527950653669⟩,⟨25801,6856632699712⟩,⟨25841,41531928761⟩,⟨25849,5787974226035⟩,⟨25873,13916861929605⟩,⟨25889,10429196410111⟩,⟨25913,1857308065950⟩,⟨25969,1797192497452⟩,⟨26017,13564296623800⟩,⟨26041,12636959489522⟩,⟨26113,15014209315233⟩,⟨26153,874441934666⟩,⟨26161,8769997490731⟩,⟨26177,14765079098741⟩,⟨26209,13381044090103⟩,⟨26249,2788609059454⟩,⟨26297,8488373072024⟩,⟨26321,4742723649369⟩,⟨26393,16242911116255⟩,⟨26417,17871683306157⟩,⟨26449,16541444856873⟩,⟨26489,223780117394⟩,⟨26497,5523319196861⟩,⟨26513,16204610046604⟩,⟨26561,13125117596030⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket24576w2048:Array ℕ:=#[7,3,0,73,3,103,5,3,41,157,3,5,11,3,7,0,3,13,59,3,29,5,3,11,17,3,5,0,3,0,13,3,19,0,3,7,5,3,139,0,3,5,7,3,97,11,3,0,109,3,0,5,3,23,89,3,5,0,3,37,0,3,0,7,3,0,5,3,0,13,3,5,0,3,0,17,3,7,11,3,151,5,3,43,7,3,5,127,3,11,41,3,17,0,3,13,5,3,7,23,3,5,67,3,0,7,3,29,13,3,0,5,3,83,71,3,5,31,3,7,0,3,11,0,3,0,5,3,0,0,3,5,0,3,13,0,3,0,61,3,7,5,3,17,11,3,5,7,3,73,149,3,0,0,3,11,5,3,0,0,3,5,0,3,0,19,3,0,7,3,37,5,3,13,0,3,5,11,3,31,0,3,7,0,3,71,5,3,11,7,3,5,0,3,17,59,3,0,0,3,0,5,3,7,0,3,5,37,3,0,7,3,13,41,3,0,5,3,0,113,3,5,19,3,7,13,3,0,17,3,0,5,3,137,0,3,5,23,3,0,0,3,0,11,3,7,5,3,0,163,3,5,7,3,11,43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket24576w2048 : ∀ i:Fin 256,let z:=8*(3072+i.val)+1;let w:=fs_SemiBucket24576w2048[i.val]!;z∈bucket24576w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose24576w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:24576≤z) (hi:z<26624) : ∃ A∈bucket24576w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-3072,by omega⟩
  have eq : 8*(3072+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket24576w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket26624w2048:List RootData:=[⟨26633,4809173257290⟩,⟨26641,7518980314732⟩,⟨26681,5854696543767⟩,⟨26713,10595582599978⟩,⟨26729,1820313877078⟩,⟨26737,11090506883963⟩,⟨26777,17144373089464⟩,⟨26801,4250405483365⟩,⟨26833,8726938863716⟩,⟨26849,1628538020946⟩,⟨26881,10077572817010⟩,⟨26921,5257343934768⟩,⟨26953,18971119938205⟩,⟨26993,3790454358260⟩,⟨27017,1404513666174⟩,⟨27073,8365095994991⟩,⟨27241,16095515799758⟩,⟨27281,17238706850010⟩,⟨27329,8865766352413⟩,⟨27337,14504673687124⟩,⟨27361,15214584836587⟩,⟨27409,15625679656267⟩,⟨27449,16102801884675⟩,⟨27457,4993867558964⟩,⟨27481,17561036275544⟩,⟨27529,11081454210950⟩,⟨27617,6859178656021⟩,⟨27673,12707694717446⟩,⟨27689,17674876773625⟩,⟨27697,9158955395252⟩,⟨27737,13783229828429⟩,⟨27793,20839429944589⟩,⟨27809,4328926660967⟩,⟨27817,9567511577572⟩,⟨27953,5029877837567⟩,⟨27961,15360813084736⟩,⟨28001,15380130069204⟩,⟨28057,5545093296853⟩,⟨28081,18525613133928⟩,⟨28097,142193740774⟩,⟨28201,13488881191663⟩,⟨28289,6795848017044⟩,⟨28297,18864997379642⟩,⟨28393,5333616316439⟩,⟨28409,6198063099338⟩,⟨28433,17525258703911⟩,⟨28513,19397478597588⟩,⟨28537,16466383247083⟩,⟨28649,3438989089282⟩,⟨28657,1619816794932⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket26624w2048:Array ℕ:=#[3,0,0,3,19,5,3,0,13,3,5,0,3,0,0,3,31,7,3,0,5,3,0,17,3,5,0,3,0,107,3,7,0,3,13,5,3,0,7,3,5,0,3,149,53,3,0,13,3,0,5,3,7,11,3,5,0,3,103,7,3,19,37,3,11,5,3,157,101,3,5,71,3,7,17,3,113,0,3,97,5,3,0,29,3,5,11,3,0,0,3,17,0,3,7,5,3,11,0,3,5,7,3,0,0,3,83,0,3,31,5,3,13,0,3,5,59,3,19,11,3,41,7,3,0,5,3,131,43,3,5,0,3,0,0,3,7,19,3,0,5,3,17,7,3,5,0,3,0,0,3,13,11,3,89,5,3,7,167,3,5,103,3,11,7,3,0,0,3,101,5,3,0,37,3,5,17,3,7,0,3,67,0,3,0,5,3,61,23,3,5,47,3,17,19,3,11,0,3,7,5,3,31,13,3,5,7,3,0,0,3,23,127,3,43,5,3,79,11,3,5,0,3,0,157,3,0,7,3,11,5,3,19,31,3,5,0,3,47,0,3,7,13,3,17,5,3,37,7,3,5,11,3,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket26624w2048 : ∀ i:Fin 256,let z:=8*(3328+i.val)+1;let w:=fs_SemiBucket26624w2048[i.val]!;z∈bucket26624w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose26624w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:26624≤z) (hi:z<28672) : ∃ A∈bucket26624w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-3328,by omega⟩
  have eq : 8*(3328+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket26624w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket28672w2048:List RootData:=[⟨28697,21842937735487⟩,⟨28729,21260680454944⟩,⟨28753,1303751018673⟩,⟨28793,13806555490520⟩,⟨28817,13616063370208⟩,⟨28921,11402439020266⟩,⟨28961,13396474649195⟩,⟨29009,21798889352726⟩,⟨29017,11411620633100⟩,⟨29033,11683280128059⟩,⟨29129,15815004961740⟩,⟨29137,19579325911295⟩,⟨29153,10720619276196⟩,⟨29201,23614856135276⟩,⟨29209,16865025052481⟩,⟨29297,5265352076753⟩,⟨29401,5381617779365⟩,⟨29473,18077690611142⟩,⟨29537,22271019523785⟩,⟨29569,14509289665212⟩,⟨29633,19680102744683⟩,⟨29641,19021227482281⟩,⟨29753,16510745409662⟩,⟨29761,21020415533835⟩,⟨29833,15738957003047⟩,⟨29873,14607308401371⟩,⟨29881,14273093229577⟩,⟨29921,11202944198539⟩,⟨30089,18476407905488⟩,⟨30097,10664032433008⟩,⟨30113,25759799974917⟩,⟨30137,24564807098821⟩,⟨30161,18869703175941⟩,⟨30169,22718264477453⟩,⟨30241,22776219741450⟩,⟨30313,10755873830723⟩,⟨30449,26827514118689⟩,⟨30497,22314069693859⟩,⟨30529,12674556608416⟩,⟨30553,4492213971460⟩,⟨30577,3163835174609⟩,⟨30593,23245484788788⟩,⟨30649,16216892570866⟩,⟨30689,9159071286077⟩,⟨30697,14025008345003⟩,⟨30713,10994717764523⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket28672w2048:Array ℕ:=#[53,23,3,0,5,3,7,0,3,5,0,3,13,7,3,0,83,3,0,5,3,151,17,3,5,13,3,7,11,3,29,0,3,19,5,3,0,59,3,5,79,3,0,0,3,0,113,3,7,5,3,13,19,3,5,7,3,0,0,3,0,11,3,163,5,3,0,0,3,5,23,3,11,17,3,73,7,3,0,5,3,109,139,3,5,149,3,43,29,3,7,0,3,23,5,3,59,7,3,5,0,3,37,13,3,11,53,3,0,5,3,7,0,3,5,101,3,29,7,3,0,0,3,47,5,3,67,11,3,5,43,3,7,131,3,0,0,3,11,5,3,17,13,3,5,0,3,19,73,3,0,0,3,7,5,3,0,173,3,5,7,3,23,31,3,89,19,3,13,5,3,11,151,3,5,17,3,0,0,3,0,7,3,0,5,3,0,0,3,5,109,3,17,11,3,7,0,3,79,5,3,107,7,3,5,0,3,13,23,3,127,97,3,37,5,3,7,47,3,5,13,3,0,7,3,31,11,3,0,5,3,23,0,3,5,0,3,7,0,3,0,71,3,17,5,3,13,0,3,5,37,3,0,0,3,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket28672w2048 : ∀ i:Fin 256,let z:=8*(3584+i.val)+1;let w:=fs_SemiBucket28672w2048[i.val]!;z∈bucket28672w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose28672w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:28672≤z) (hi:z<30720) : ∃ A∈bucket28672w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-3584,by omega⟩
  have eq : 8*(3584+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket28672w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket30720w2048:List RootData:=[⟨30809,22625994373605⟩,⟨30817,28090512012566⟩,⟨30841,21985807952299⟩,⟨30881,16715085224409⟩,⟨30937,29453076217793⟩,⟨30977,22192628756951⟩,⟨31033,1760267375575⟩,⟨31081,25434923551200⟩,⟨31121,7576812298987⟩,⟨31153,8712823890287⟩,⟨31177,826621408568⟩,⟨31193,6255619790738⟩,⟨31249,8362969253754⟩,⟨31321,3488589807514⟩,⟨31337,4736595511294⟩,⟨31393,11457359963081⟩,⟨31481,26618024200520⟩,⟨31489,18924053478600⟩,⟨31513,10360206938105⟩,⟨31601,29292569857740⟩,⟨31649,3471823690612⟩,⟨31657,21239720579800⟩,⟨31721,2022906014469⟩,⟨31729,24554214534628⟩,⟨31769,7254119982546⟩,⟨31793,27757622962845⟩,⟨31817,31795629011490⟩,⟨31849,31409062940989⟩,⟨31873,346653072154⟩,⟨32009,14728424481247⟩,⟨32057,22905066232233⟩,⟨32089,27389505435453⟩,⟨32233,24572872719915⟩,⟨32257,28340407339078⟩,⟨32297,30452322758731⟩,⟨32321,45924160930⟩,⟨32353,10545394763197⟩,⟨32369,12118567672872⟩,⟨32377,19594786669558⟩,⟨32401,11712644256979⟩,⟨32441,31715263978038⟩,⟨32497,24592025851866⟩,⟨32537,29425307015225⟩,⟨32561,11732388378432⟩,⟨32569,24663977229285⟩,⟨32609,14993638684666⟩,⟨32633,12137316155230⟩,⟨32713,34317364726961⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket30720w2048:Array ℕ:=#[31,3,7,5,3,19,29,3,5,7,3,0,0,3,11,0,3,59,5,3,0,17,3,5,19,3,157,0,3,13,7,3,0,5,3,29,11,3,5,0,3,61,13,3,7,0,3,11,5,3,0,7,3,5,0,3,71,0,3,0,41,3,19,5,3,7,0,3,5,11,3,67,7,3,173,0,3,0,5,3,11,13,3,5,0,3,7,89,3,17,23,3,83,5,3,0,0,3,5,0,3,41,11,3,139,37,3,7,5,3,0,73,3,5,7,3,0,0,3,19,13,3,29,5,3,0,0,3,5,113,3,0,43,3,0,7,3,0,5,3,17,0,3,5,0,3,11,167,3,7,137,3,109,5,3,31,7,3,5,13,3,0,101,3,103,179,3,0,5,3,7,0,3,5,17,3,19,7,3,11,29,3,23,5,3,13,31,3,5,0,3,7,0,3,59,19,3,0,5,3,0,11,3,5,0,3,0,0,3,29,0,3,7,5,3,0,37,3,5,7,3,53,0,3,13,17,3,0,5,3,0,0,3,5,11,3,0,13,3,0,7,3,17,5,3,11,97,3,5,0,3,23,19,3,7,181]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket30720w2048 : ∀ i:Fin 256,let z:=8*(3840+i.val)+1;let w:=fs_SemiBucket30720w2048[i.val]!;z∈bucket30720w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose30720w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:30720≤z) (hi:z<32768) : ∃ A∈bucket30720w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-3840,by omega⟩
  have eq : 8*(3840+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket30720w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket32768w2048:List RootData:=[⟨32801,15281142763079⟩,⟨32833,24091934087317⟩,⟨32969,33717436942707⟩,⟨32993,21709405095094⟩,⟨33049,24082881465892⟩,⟨33073,28150436515927⟩,⟨33113,3366499739915⟩,⟨33161,27975910239931⟩,⟨33289,18960948082010⟩,⟨33329,22560605958970⟩,⟨33353,24067256964597⟩,⟨33377,33041355059779⟩,⟨33409,11218098570273⟩,⟨33457,17819995022886⟩,⟨33521,21812790275049⟩,⟨33529,18941367139218⟩,⟨33569,19248893919155⟩,⟨33577,26887093219287⟩,⟨33601,24545424802402⟩,⟨33617,36360435044439⟩,⟨33641,12506949731451⟩,⟨33713,10470767050112⟩,⟨33721,38137313129994⟩,⟨33769,32258792599802⟩,⟨33809,29431594893900⟩,⟨33857,14554818347937⟩,⟨33889,11663084458210⟩,⟨33937,15880407989427⟩,⟨33961,2720717541973⟩,⟨34033,27215021611805⟩,⟨34057,8715873827009⟩,⟨34129,24932179547167⟩,⟨34217,22868864740657⟩,⟨34273,28325115942479⟩,⟨34297,33450655469508⟩,⟨34313,16951932243990⟩,⟨34337,12977929721657⟩,⟨34361,14902951776003⟩,⟨34369,20842966914740⟩,⟨34457,37882113832057⟩,⟨34513,9950733066548⟩,⟨34537,30994331815637⟩,⟨34649,4406478807618⟩,⟨34673,1516160455199⟩,⟨34721,17088978576881⟩,⟨34729,14093624188109⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket32768w2048:Array ℕ:=#[3,73,5,3,0,7,3,5,0,3,107,11,3,71,131,3,67,5,3,7,13,3,5,31,3,0,7,3,0,61,3,137,5,3,19,0,3,5,0,3,7,23,3,0,11,3,13,5,3,0,41,3,5,19,3,11,59,3,167,13,3,7,5,3,23,0,3,5,7,3,0,17,3,0,73,3,0,5,3,127,0,3,5,67,3,13,0,3,11,7,3,19,5,3,0,0,3,5,13,3,0,0,3,7,0,3,0,5,3,0,7,3,5,151,3,59,31,3,0,0,3,11,5,3,7,0,3,5,47,3,0,7,3,23,43,3,0,5,3,17,0,3,5,11,3,7,0,3,19,0,3,61,5,3,11,71,3,5,0,3,79,0,3,13,173,3,7,5,3,149,0,3,5,7,3,47,11,3,31,23,3,0,5,3,97,29,3,5,0,3,17,0,3,0,7,3,0,5,3,0,0,3,5,163,3,19,127,3,7,11,3,0,5,3,29,7,3,5,0,3,11,0,3,109,17,3,71,5,3,7,53,3,5,59,3,0,7,3,0,79,3,13,5,3,0,0,3,5,23,3,7,83,3,11,13,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket32768w2048 : ∀ i:Fin 256,let z:=8*(4096+i.val)+1;let w:=fs_SemiBucket32768w2048[i.val]!;z∈bucket32768w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose32768w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:32768≤z) (hi:z<34816) : ∃ A∈bucket32768w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-4096,by omega⟩
  have eq : 8*(4096+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket32768w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket34816w2048:List RootData:=[⟨34841,9018266900879⟩,⟨34849,21520061965060⟩,⟨34897,546329111456⟩,⟨34913,32708464976⟩,⟨34961,15613212826519⟩,⟨35081,4581455384715⟩,⟨35089,10114196440018⟩,⟨35129,19140613947905⟩,⟨35153,25973227036019⟩,⟨35201,1498930741901⟩,⟨35257,38722384677934⟩,⟨35281,25185001863726⟩,⟨35353,32292148950722⟩,⟨35393,20131756994019⟩,⟨35401,20729538482792⟩,⟨35449,33260530485565⟩,⟨35521,21365829927465⟩,⟨35537,12718554730751⟩,⟨35569,19477653079847⟩,⟨35593,39683892212810⟩,⟨35617,44619333144104⟩,⟨35729,30925353052154⟩,⟨35753,40751687785092⟩,⟨35801,114656475683⟩,⟨35809,10007568658746⟩,⟨35897,28108889198732⟩,⟨35969,11704657681826⟩,⟨35977,40514229813713⟩,⟨35993,2730611454660⟩,⟨36017,23391335050211⟩,⟨36073,23608616824606⟩,⟨36097,13750684611542⟩,⟨36137,11196102789530⟩,⟨36161,6665130480567⟩,⟨36209,31681189514004⟩,⟨36217,2669234482235⟩,⟨36241,32917653829893⟩,⟨36313,6048800251019⟩,⟨36353,15994006934274⟩,⟨36433,45971814553048⟩,⟨36457,18283742044779⟩,⟨36473,46057611638821⟩,⟨36497,36353713711090⟩,⟨36529,30346236013467⟩,⟨36697,33465301856214⟩,⟨36713,9648441996540⟩,⟨36721,37092853191842⟩,⟨36761,32259909404574⟩,⟨36793,21667485412040⟩,⟨36809,31970395484835⟩,⟨36833,44480746248019⟩,⟨36857,39522498600102⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket34816w2048:Array ℕ:=#[37,5,3,0,0,3,5,43,3,139,0,3,0,47,3,7,5,3,0,11,3,5,7,3,13,19,3,53,67,3,11,5,3,0,0,3,5,13,3,0,41,3,0,7,3,29,5,3,0,137,3,5,11,3,101,0,3,7,0,3,47,5,3,11,7,3,5,0,3,113,17,3,0,0,3,107,5,3,7,0,3,5,19,3,23,7,3,17,0,3,0,5,3,43,0,3,5,0,3,7,0,3,13,29,3,181,5,3,31,89,3,5,71,3,0,13,3,0,11,3,7,5,3,0,0,3,5,7,3,11,23,3,29,53,3,0,5,3,17,19,3,5,157,3,0,0,3,0,7,3,0,5,3,23,13,3,5,0,3,151,0,3,7,41,3,0,5,3,0,7,3,5,17,3,0,0,3,19,0,3,13,5,3,7,11,3,5,0,3,17,7,3,0,13,3,11,5,3,89,23,3,5,0,3,7,0,3,0,191,3,0,5,3,59,0,3,5,11,3,13,79,3,23,17,3,7,5,3,11,67,3,5,7,3,19,0,3,0,0,3,17,5,3,0,83,3,5,0,3,0,11,3,0,7,3,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket34816w2048 : ∀ i:Fin 256,let z:=8*(4352+i.val)+1;let w:=fs_SemiBucket34816w2048[i.val]!;z∈bucket34816w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose34816w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:34816≤z) (hi:z<36864) : ∃ A∈bucket34816w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-4352,by omega⟩
  have eq : 8*(4352+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket34816w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket36864w2048:List RootData:=[⟨36913,35377127234045⟩,⟨36929,23036200189529⟩,⟨37049,19994012223962⟩,⟨37057,2410832808584⟩,⟨37097,22909259006520⟩,⟨37201,42514001455200⟩,⟨37217,40629581425857⟩,⟨37273,34616221457550⟩,⟨37313,38502455323949⟩,⟨37321,15158214352169⟩,⟨37337,19724763941943⟩,⟨37361,14659010088537⟩,⟨37369,15980177917729⟩,⟨37409,17680316683747⟩,⟨37441,27627580992135⟩,⟨37489,34706492001166⟩,⟨37529,32045795386065⟩,⟨37537,2773211189367⟩,⟨37561,22856133043050⟩,⟨37633,27165781803254⟩,⟨37649,21715847528288⟩,⟨37657,32317066338446⟩,⟨37889,12524142216879⟩,⟨37897,43870029088906⟩,⟨37993,15140957342070⟩,⟨38113,1858742033481⟩,⟨38153,6963266283445⟩,⟨38177,13011133083674⟩,⟨38201,14011892546183⟩,⟨38273,17263906418828⟩,⟨38281,28750246215190⟩,⟨38321,12275209225113⟩,⟨38329,42557028246781⟩,⟨38377,3168437671813⟩,⟨38393,54420780053500⟩,⟨38449,16463936073825⟩,⟨38561,38201427671280⟩,⟨38569,42955319027221⟩,⟨38593,43260535591739⟩,⟨38609,14951563049392⟩,⟨38713,55869252625138⟩,⟨38729,28097833361151⟩,⟨38737,27652069276502⟩,⟨38833,18137271673560⟩,⟨38873,43493026364607⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket36864w2048:Array ℕ:=#[5,3,13,37,3,5,0,3,0,43,3,7,23,3,103,5,3,163,7,3,5,29,3,0,0,3,131,11,3,0,5,3,7,107,3,5,53,3,11,7,3,13,0,3,0,5,3,167,193,3,5,0,3,7,13,3,0,0,3,0,5,3,0,0,3,5,61,3,0,17,3,11,0,3,7,5,3,37,0,3,5,7,3,0,0,3,17,0,3,53,5,3,19,11,3,5,0,3,0,0,3,101,7,3,11,5,3,67,29,3,5,19,3,179,37,3,7,103,3,13,5,3,79,7,3,5,11,3,0,0,3,31,13,3,59,5,3,7,43,3,5,0,3,191,7,3,73,109,3,19,5,3,113,41,3,5,0,3,7,11,3,0,31,3,0,5,3,0,19,3,5,13,3,23,67,3,0,0,3,7,5,3,0,0,3,5,7,3,17,0,3,0,11,3,41,5,3,13,0,3,5,79,3,11,137,3,19,7,3,89,5,3,0,0,3,5,0,3,0,23,3,7,17,3,29,5,3,47,7,3,5,0,3,0,0,3,11,83,3,17,5,3,7,197,3,5,0,3,53,7,3,0,59,3,97,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket36864w2048 : ∀ i:Fin 256,let z:=8*(4608+i.val)+1;let w:=fs_SemiBucket36864w2048[i.val]!;z∈bucket36864w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose36864w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:36864≤z) (hi:z<38912) : ∃ A∈bucket36864w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-4608,by omega⟩
  have eq : 8*(4608+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket36864w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket38912w1024:List RootData:=[⟨38921,4077736569532⟩,⟨38953,42295106735206⟩,⟨38977,52910893376359⟩,⟨38993,50219794041857⟩,⟨39041,22033164077795⟩,⟨39089,43348902942254⟩,⟨39097,14965974826720⟩,⟨39113,37804164388714⟩,⟨39161,45736677658576⟩,⟨39209,16379689845049⟩,⟨39217,48041199344742⟩,⟨39233,59825142990589⟩,⟨39241,6773863426982⟩,⟨39313,28952129100986⟩,⟨39409,54034634040990⟩,⟨39521,30927408865060⟩,⟨39569,20913063688451⟩,⟨39761,36388121551609⟩,⟨39769,403086346381⟩,⟨39841,37059771114138⟩,⟨39857,1092677171032⟩,⟨39929,24318676653239⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket38912w1024:Array ℕ:=#[3,0,11,3,5,0,3,7,0,3,0,43,3,11,5,3,0,17,3,5,41,3,0,0,3,0,19,3,7,5,3,0,13,3,5,7,3,0,0,3,0,0,3,37,5,3,11,101,3,5,0,3,67,139,3,23,7,3,13,5,3,31,0,3,5,47,3,103,11,3,7,13,3,127,5,3,0,7,3,5,37,3,0,19,3,17,199,3,173,5,3,7,31,3,5,97,3,13,7,3,151,11,3,79,5,3,0,0,3,5,13,3,7,29,3,61,0,3,0,5,3,19,113,3,5,167,3,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket38912w1024 : ∀ i:Fin 128,let z:=8*(4864+i.val)+1;let w:=fs_SemiBucket38912w1024[i.val]!;z∈bucket38912w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose38912w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:38912≤z) (hi:z<39936) : ∃ A∈bucket38912w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4864,by omega⟩
  have eq : 8*(4864+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket38912w1024 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket38912w2048:List RootData:=[⟨38921,4077736569532⟩,⟨38953,42295106735206⟩,⟨38977,52910893376359⟩,⟨38993,50219794041857⟩,⟨39041,22033164077795⟩,⟨39089,43348902942254⟩,⟨39097,14965974826720⟩,⟨39113,37804164388714⟩,⟨39161,45736677658576⟩,⟨39209,16379689845049⟩,⟨39217,48041199344742⟩,⟨39233,59825142990589⟩,⟨39241,6773863426982⟩,⟨39313,28952129100986⟩,⟨39409,54034634040990⟩,⟨39521,30927408865060⟩,⟨39569,20913063688451⟩,⟨39761,36388121551609⟩,⟨39769,403086346381⟩,⟨39841,37059771114138⟩,⟨39857,1092677171032⟩,⟨39929,24318676653239⟩,⟨39937,53073462673695⟩,⟨39953,52866806594308⟩,⟨40009,52068916849938⟩,⟨40129,20890632463396⟩,⟨40153,45331219000289⟩,⟨40169,56595754126563⟩,⟨40177,14609783750171⟩,⟨40193,33051758798697⟩,⟨40241,32362019186891⟩,⟨40289,35150608635413⟩,⟨40361,63358657015286⟩,⟨40433,48575751397956⟩,⟨40529,37495704792590⟩,⟨40577,5376897287406⟩,⟨40609,62762979717928⟩,⟨40697,30148123080193⟩,⟨40801,66902364209308⟩,⟨40841,27903842611055⟩,⟨40849,47038089652265⟩,⟨40897,46885997026960⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket38912w2048:Array ℕ:=#[3,0,11,3,5,0,3,7,0,3,0,43,3,11,5,3,0,17,3,5,41,3,0,0,3,0,19,3,7,5,3,0,13,3,5,7,3,0,0,3,0,0,3,37,5,3,11,101,3,5,0,3,67,139,3,23,7,3,13,5,3,31,0,3,5,47,3,103,11,3,7,13,3,127,5,3,0,7,3,5,37,3,0,19,3,17,199,3,173,5,3,7,31,3,5,97,3,13,7,3,151,11,3,79,5,3,0,0,3,5,13,3,7,29,3,61,0,3,0,5,3,19,113,3,5,167,3,0,0,3,0,89,3,7,5,3,13,0,3,5,7,3,29,41,3,11,149,3,101,5,3,53,0,3,5,0,3,0,0,3,0,7,3,131,5,3,0,11,3,5,17,3,0,59,3,7,61,3,11,5,3,0,7,3,5,31,3,17,13,3,0,37,3,23,5,3,7,19,3,5,11,3,0,7,3,107,47,3,0,5,3,11,0,3,5,179,3,7,109,3,89,17,3,0,5,3,43,13,3,5,83,3,59,11,3,19,0,3,7,5,3,0,0,3,5,7,3,31,0,3,163,151,3,13,5,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket38912w2048 : ∀ i:Fin 256,let z:=8*(4864+i.val)+1;let w:=fs_SemiBucket38912w2048[i.val]!;z∈bucket38912w2048.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose38912w2048 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:38912≤z) (hi:z<40960) : ∃ A∈bucket38912w2048,A.p=z:=by
  let i:Fin 256:=⟨z/8-4864,by omega⟩
  have eq : 8*(4864+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket38912w2048 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime

namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bucket39936w1024:List RootData:=[⟨39937,53073462673695⟩,⟨39953,52866806594308⟩,⟨40009,52068916849938⟩,⟨40129,20890632463396⟩,⟨40153,45331219000289⟩,⟨40169,56595754126563⟩,⟨40177,14609783750171⟩,⟨40193,33051758798697⟩,⟨40241,32362019186891⟩,⟨40289,35150608635413⟩,⟨40361,63358657015286⟩,⟨40433,48575751397956⟩,⟨40529,37495704792590⟩,⟨40577,5376897287406⟩,⟨40609,62762979717928⟩,⟨40697,30148123080193⟩,⟨40801,66902364209308⟩,⟨40841,27903842611055⟩,⟨40849,47038089652265⟩,⟨40897,46885997026960⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def fs_SemiBucket39936w1024:Array ℕ:=#[0,3,0,89,3,7,5,3,13,0,3,5,7,3,29,41,3,11,149,3,101,5,3,53,0,3,5,0,3,0,0,3,0,7,3,131,5,3,0,11,3,5,17,3,0,59,3,7,61,3,11,5,3,0,7,3,5,31,3,17,13,3,0,37,3,23,5,3,7,19,3,5,11,3,0,7,3,107,47,3,0,5,3,11,0,3,5,179,3,7,109,3,89,17,3,0,5,3,43,13,3,5,83,3,59,11,3,19,0,3,7,5,3,0,0,3,5,7,3,31,0,3,163,151,3,13,5,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_SemiBucket39936w1024 : ∀ i:Fin 128,let z:=8*(4992+i.val)+1;let w:=fs_SemiBucket39936w1024[i.val]!;z∈bucket39936w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose39936w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:39936≤z) (hi:z<40960) : ∃ A∈bucket39936w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4992,by omega⟩
  have eq : 8*(4992+i.val)+1=z:=by dsimp [i];omega
  have h:=table_SemiBucket39936w1024 i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
namespace PowerfulEuclid.PrimeFactorBound.NativeSemi
open PowerfulEuclid.Three PowerfulEuclid.PrimeFactorBound.SmallSemiprime
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked0x37888 : scanPairs bucket0w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked2048x37888 : scanPairs bucket2048w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked4096x37888 : scanPairs bucket4096w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked6144x37888 : scanPairs bucket6144w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked8192x37888 : scanPairs bucket8192w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked10240x37888 : scanPairs bucket10240w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked12288x37888 : scanPairs bucket12288w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked14336x37888 : scanPairs bucket14336w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked16384x37888 : scanPairs bucket16384w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked18432x37888 : scanPairs bucket18432w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked20480x37888 : scanPairs bucket20480w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked22528x37888 : scanPairs bucket22528w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked24576x37888 : scanPairs bucket24576w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked26624x37888 : scanPairs bucket26624w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked28672x37888 : scanPairs bucket28672w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked30720x37888 : scanPairs bucket30720w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked32768x37888 : scanPairs bucket32768w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked34816x37888 : scanPairs bucket34816w2048 bucket37888w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked36864x37888 : scanPairs bucket36864w2048 bucket37888w1024=true := by decide +kernel

private theorem run37888 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (aa:a≤39427) (dl:37888≤d) (du:d<38912) (shape:(a*d)%16=1) (big:1520417≤a*d) (cap:a*d≤1554494099) : Excludes (a*d) (a*d):=by
  have top : a<38912:=by
    omega
  obtain ⟨y,hy,rfl⟩:=choose37888w1024 dp dm dl du
  by_cases cut0:a<2048
  · obtain ⟨x,hx,rfl⟩:=choose0w2048 ap am (by omega) (by omega)
    exact checked_pair checked0x37888 hx hy ap dp lt big shape cap
  by_cases cut2048:a<4096
  · obtain ⟨x,hx,rfl⟩:=choose2048w2048 ap am (by omega) (by omega)
    exact checked_pair checked2048x37888 hx hy ap dp lt big shape cap
  by_cases cut4096:a<6144
  · obtain ⟨x,hx,rfl⟩:=choose4096w2048 ap am (by omega) (by omega)
    exact checked_pair checked4096x37888 hx hy ap dp lt big shape cap
  by_cases cut6144:a<8192
  · obtain ⟨x,hx,rfl⟩:=choose6144w2048 ap am (by omega) (by omega)
    exact checked_pair checked6144x37888 hx hy ap dp lt big shape cap
  by_cases cut8192:a<10240
  · obtain ⟨x,hx,rfl⟩:=choose8192w2048 ap am (by omega) (by omega)
    exact checked_pair checked8192x37888 hx hy ap dp lt big shape cap
  by_cases cut10240:a<12288
  · obtain ⟨x,hx,rfl⟩:=choose10240w2048 ap am (by omega) (by omega)
    exact checked_pair checked10240x37888 hx hy ap dp lt big shape cap
  by_cases cut12288:a<14336
  · obtain ⟨x,hx,rfl⟩:=choose12288w2048 ap am (by omega) (by omega)
    exact checked_pair checked12288x37888 hx hy ap dp lt big shape cap
  by_cases cut14336:a<16384
  · obtain ⟨x,hx,rfl⟩:=choose14336w2048 ap am (by omega) (by omega)
    exact checked_pair checked14336x37888 hx hy ap dp lt big shape cap
  by_cases cut16384:a<18432
  · obtain ⟨x,hx,rfl⟩:=choose16384w2048 ap am (by omega) (by omega)
    exact checked_pair checked16384x37888 hx hy ap dp lt big shape cap
  by_cases cut18432:a<20480
  · obtain ⟨x,hx,rfl⟩:=choose18432w2048 ap am (by omega) (by omega)
    exact checked_pair checked18432x37888 hx hy ap dp lt big shape cap
  by_cases cut20480:a<22528
  · obtain ⟨x,hx,rfl⟩:=choose20480w2048 ap am (by omega) (by omega)
    exact checked_pair checked20480x37888 hx hy ap dp lt big shape cap
  by_cases cut22528:a<24576
  · obtain ⟨x,hx,rfl⟩:=choose22528w2048 ap am (by omega) (by omega)
    exact checked_pair checked22528x37888 hx hy ap dp lt big shape cap
  by_cases cut24576:a<26624
  · obtain ⟨x,hx,rfl⟩:=choose24576w2048 ap am (by omega) (by omega)
    exact checked_pair checked24576x37888 hx hy ap dp lt big shape cap
  by_cases cut26624:a<28672
  · obtain ⟨x,hx,rfl⟩:=choose26624w2048 ap am (by omega) (by omega)
    exact checked_pair checked26624x37888 hx hy ap dp lt big shape cap
  by_cases cut28672:a<30720
  · obtain ⟨x,hx,rfl⟩:=choose28672w2048 ap am (by omega) (by omega)
    exact checked_pair checked28672x37888 hx hy ap dp lt big shape cap
  by_cases cut30720:a<32768
  · obtain ⟨x,hx,rfl⟩:=choose30720w2048 ap am (by omega) (by omega)
    exact checked_pair checked30720x37888 hx hy ap dp lt big shape cap
  by_cases cut32768:a<34816
  · obtain ⟨x,hx,rfl⟩:=choose32768w2048 ap am (by omega) (by omega)
    exact checked_pair checked32768x37888 hx hy ap dp lt big shape cap
  by_cases cut34816:a<36864
  · obtain ⟨x,hx,rfl⟩:=choose34816w2048 ap am (by omega) (by omega)
    exact checked_pair checked34816x37888 hx hy ap dp lt big shape cap
  obtain ⟨x,hx,rfl⟩:=choose36864w2048 ap am (by omega) (by omega)
  exact checked_pair checked36864x37888 hx hy ap dp lt big shape cap

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked0x38912 : scanPairs bucket0w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked2048x38912 : scanPairs bucket2048w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked4096x38912 : scanPairs bucket4096w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked6144x38912 : scanPairs bucket6144w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked8192x38912 : scanPairs bucket8192w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked10240x38912 : scanPairs bucket10240w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked12288x38912 : scanPairs bucket12288w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked14336x38912 : scanPairs bucket14336w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked16384x38912 : scanPairs bucket16384w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked18432x38912 : scanPairs bucket18432w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked20480x38912 : scanPairs bucket20480w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked22528x38912 : scanPairs bucket22528w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked24576x38912 : scanPairs bucket24576w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked26624x38912 : scanPairs bucket26624w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked28672x38912 : scanPairs bucket28672w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked30720x38912 : scanPairs bucket30720w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked32768x38912 : scanPairs bucket32768w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked34816x38912 : scanPairs bucket34816w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked36864x38912 : scanPairs bucket36864w2048 bucket38912w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked38912x38912 : scanPairs bucket38912w2048 bucket38912w1024=true := by decide +kernel

private theorem run38912 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (aa:a≤39427) (dl:38912≤d) (du:d<39936) (shape:(a*d)%16=1) (big:1520417≤a*d) (cap:a*d≤1554494099) : Excludes (a*d) (a*d):=by
  have top : a<40960:=by
    omega
  obtain ⟨y,hy,rfl⟩:=choose38912w1024 dp dm dl du
  by_cases cut0:a<2048
  · obtain ⟨x,hx,rfl⟩:=choose0w2048 ap am (by omega) (by omega)
    exact checked_pair checked0x38912 hx hy ap dp lt big shape cap
  by_cases cut2048:a<4096
  · obtain ⟨x,hx,rfl⟩:=choose2048w2048 ap am (by omega) (by omega)
    exact checked_pair checked2048x38912 hx hy ap dp lt big shape cap
  by_cases cut4096:a<6144
  · obtain ⟨x,hx,rfl⟩:=choose4096w2048 ap am (by omega) (by omega)
    exact checked_pair checked4096x38912 hx hy ap dp lt big shape cap
  by_cases cut6144:a<8192
  · obtain ⟨x,hx,rfl⟩:=choose6144w2048 ap am (by omega) (by omega)
    exact checked_pair checked6144x38912 hx hy ap dp lt big shape cap
  by_cases cut8192:a<10240
  · obtain ⟨x,hx,rfl⟩:=choose8192w2048 ap am (by omega) (by omega)
    exact checked_pair checked8192x38912 hx hy ap dp lt big shape cap
  by_cases cut10240:a<12288
  · obtain ⟨x,hx,rfl⟩:=choose10240w2048 ap am (by omega) (by omega)
    exact checked_pair checked10240x38912 hx hy ap dp lt big shape cap
  by_cases cut12288:a<14336
  · obtain ⟨x,hx,rfl⟩:=choose12288w2048 ap am (by omega) (by omega)
    exact checked_pair checked12288x38912 hx hy ap dp lt big shape cap
  by_cases cut14336:a<16384
  · obtain ⟨x,hx,rfl⟩:=choose14336w2048 ap am (by omega) (by omega)
    exact checked_pair checked14336x38912 hx hy ap dp lt big shape cap
  by_cases cut16384:a<18432
  · obtain ⟨x,hx,rfl⟩:=choose16384w2048 ap am (by omega) (by omega)
    exact checked_pair checked16384x38912 hx hy ap dp lt big shape cap
  by_cases cut18432:a<20480
  · obtain ⟨x,hx,rfl⟩:=choose18432w2048 ap am (by omega) (by omega)
    exact checked_pair checked18432x38912 hx hy ap dp lt big shape cap
  by_cases cut20480:a<22528
  · obtain ⟨x,hx,rfl⟩:=choose20480w2048 ap am (by omega) (by omega)
    exact checked_pair checked20480x38912 hx hy ap dp lt big shape cap
  by_cases cut22528:a<24576
  · obtain ⟨x,hx,rfl⟩:=choose22528w2048 ap am (by omega) (by omega)
    exact checked_pair checked22528x38912 hx hy ap dp lt big shape cap
  by_cases cut24576:a<26624
  · obtain ⟨x,hx,rfl⟩:=choose24576w2048 ap am (by omega) (by omega)
    exact checked_pair checked24576x38912 hx hy ap dp lt big shape cap
  by_cases cut26624:a<28672
  · obtain ⟨x,hx,rfl⟩:=choose26624w2048 ap am (by omega) (by omega)
    exact checked_pair checked26624x38912 hx hy ap dp lt big shape cap
  by_cases cut28672:a<30720
  · obtain ⟨x,hx,rfl⟩:=choose28672w2048 ap am (by omega) (by omega)
    exact checked_pair checked28672x38912 hx hy ap dp lt big shape cap
  by_cases cut30720:a<32768
  · obtain ⟨x,hx,rfl⟩:=choose30720w2048 ap am (by omega) (by omega)
    exact checked_pair checked30720x38912 hx hy ap dp lt big shape cap
  by_cases cut32768:a<34816
  · obtain ⟨x,hx,rfl⟩:=choose32768w2048 ap am (by omega) (by omega)
    exact checked_pair checked32768x38912 hx hy ap dp lt big shape cap
  by_cases cut34816:a<36864
  · obtain ⟨x,hx,rfl⟩:=choose34816w2048 ap am (by omega) (by omega)
    exact checked_pair checked34816x38912 hx hy ap dp lt big shape cap
  by_cases cut36864:a<38912
  · obtain ⟨x,hx,rfl⟩:=choose36864w2048 ap am (by omega) (by omega)
    exact checked_pair checked36864x38912 hx hy ap dp lt big shape cap
  obtain ⟨x,hx,rfl⟩:=choose38912w2048 ap am (by omega) (by omega)
  exact checked_pair checked38912x38912 hx hy ap dp lt big shape cap

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked0x39936 : scanPairs bucket0w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked2048x39936 : scanPairs bucket2048w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked4096x39936 : scanPairs bucket4096w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked6144x39936 : scanPairs bucket6144w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked8192x39936 : scanPairs bucket8192w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked10240x39936 : scanPairs bucket10240w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked12288x39936 : scanPairs bucket12288w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked14336x39936 : scanPairs bucket14336w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked16384x39936 : scanPairs bucket16384w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked18432x39936 : scanPairs bucket18432w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked20480x39936 : scanPairs bucket20480w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked22528x39936 : scanPairs bucket22528w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked24576x39936 : scanPairs bucket24576w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked26624x39936 : scanPairs bucket26624w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked28672x39936 : scanPairs bucket28672w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked30720x39936 : scanPairs bucket30720w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked32768x39936 : scanPairs bucket32768w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked34816x39936 : scanPairs bucket34816w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked36864x39936 : scanPairs bucket36864w2048 bucket39936w1024=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked38912x39936 : scanPairs bucket38912w2048 bucket39936w1024=true := by decide +kernel

private theorem run39936 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (aa:a≤39427) (dl:39936≤d) (du:d<40960) (shape:(a*d)%16=1) (big:1520417≤a*d) (cap:a*d≤1554494099) : Excludes (a*d) (a*d):=by
  have top : a<40960:=by
    omega
  obtain ⟨y,hy,rfl⟩:=choose39936w1024 dp dm dl du
  by_cases cut0:a<2048
  · obtain ⟨x,hx,rfl⟩:=choose0w2048 ap am (by omega) (by omega)
    exact checked_pair checked0x39936 hx hy ap dp lt big shape cap
  by_cases cut2048:a<4096
  · obtain ⟨x,hx,rfl⟩:=choose2048w2048 ap am (by omega) (by omega)
    exact checked_pair checked2048x39936 hx hy ap dp lt big shape cap
  by_cases cut4096:a<6144
  · obtain ⟨x,hx,rfl⟩:=choose4096w2048 ap am (by omega) (by omega)
    exact checked_pair checked4096x39936 hx hy ap dp lt big shape cap
  by_cases cut6144:a<8192
  · obtain ⟨x,hx,rfl⟩:=choose6144w2048 ap am (by omega) (by omega)
    exact checked_pair checked6144x39936 hx hy ap dp lt big shape cap
  by_cases cut8192:a<10240
  · obtain ⟨x,hx,rfl⟩:=choose8192w2048 ap am (by omega) (by omega)
    exact checked_pair checked8192x39936 hx hy ap dp lt big shape cap
  by_cases cut10240:a<12288
  · obtain ⟨x,hx,rfl⟩:=choose10240w2048 ap am (by omega) (by omega)
    exact checked_pair checked10240x39936 hx hy ap dp lt big shape cap
  by_cases cut12288:a<14336
  · obtain ⟨x,hx,rfl⟩:=choose12288w2048 ap am (by omega) (by omega)
    exact checked_pair checked12288x39936 hx hy ap dp lt big shape cap
  by_cases cut14336:a<16384
  · obtain ⟨x,hx,rfl⟩:=choose14336w2048 ap am (by omega) (by omega)
    exact checked_pair checked14336x39936 hx hy ap dp lt big shape cap
  by_cases cut16384:a<18432
  · obtain ⟨x,hx,rfl⟩:=choose16384w2048 ap am (by omega) (by omega)
    exact checked_pair checked16384x39936 hx hy ap dp lt big shape cap
  by_cases cut18432:a<20480
  · obtain ⟨x,hx,rfl⟩:=choose18432w2048 ap am (by omega) (by omega)
    exact checked_pair checked18432x39936 hx hy ap dp lt big shape cap
  by_cases cut20480:a<22528
  · obtain ⟨x,hx,rfl⟩:=choose20480w2048 ap am (by omega) (by omega)
    exact checked_pair checked20480x39936 hx hy ap dp lt big shape cap
  by_cases cut22528:a<24576
  · obtain ⟨x,hx,rfl⟩:=choose22528w2048 ap am (by omega) (by omega)
    exact checked_pair checked22528x39936 hx hy ap dp lt big shape cap
  by_cases cut24576:a<26624
  · obtain ⟨x,hx,rfl⟩:=choose24576w2048 ap am (by omega) (by omega)
    exact checked_pair checked24576x39936 hx hy ap dp lt big shape cap
  by_cases cut26624:a<28672
  · obtain ⟨x,hx,rfl⟩:=choose26624w2048 ap am (by omega) (by omega)
    exact checked_pair checked26624x39936 hx hy ap dp lt big shape cap
  by_cases cut28672:a<30720
  · obtain ⟨x,hx,rfl⟩:=choose28672w2048 ap am (by omega) (by omega)
    exact checked_pair checked28672x39936 hx hy ap dp lt big shape cap
  by_cases cut30720:a<32768
  · obtain ⟨x,hx,rfl⟩:=choose30720w2048 ap am (by omega) (by omega)
    exact checked_pair checked30720x39936 hx hy ap dp lt big shape cap
  by_cases cut32768:a<34816
  · obtain ⟨x,hx,rfl⟩:=choose32768w2048 ap am (by omega) (by omega)
    exact checked_pair checked32768x39936 hx hy ap dp lt big shape cap
  by_cases cut34816:a<36864
  · obtain ⟨x,hx,rfl⟩:=choose34816w2048 ap am (by omega) (by omega)
    exact checked_pair checked34816x39936 hx hy ap dp lt big shape cap
  by_cases cut36864:a<38912
  · obtain ⟨x,hx,rfl⟩:=choose36864w2048 ap am (by omega) (by omega)
    exact checked_pair checked36864x39936 hx hy ap dp lt big shape cap
  obtain ⟨x,hx,rfl⟩:=choose38912w2048 ap am (by omega) (by omega)
  exact checked_pair checked38912x39936 hx hy ap dp lt big shape cap
end PowerfulEuclid.PrimeFactorBound.NativeSemi
open PowerfulEuclid.PrimeFactorBound.NativeSemi
theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H4_R1.H1:=by
  intro a d k x y ap am dp dm lt aa dl du md big cap xp xy yp co eq limit
  by_cases high37888:d<38912
  · exact run37888 ap am dp dm lt aa (by omega) (by omega) md big cap (a*d) k x y le_rfl (dvd_refl _) xp xy yp co eq limit
  by_cases high38912:d<39936
  · exact run38912 ap am dp dm lt aa (by omega) (by omega) md big cap (a*d) k x y le_rfl (dvd_refl _) xp xy yp co eq limit
  exact run39936 ap am dp dm lt aa (by omega) (by omega) md big cap (a*d) k x y le_rfl (dvd_refl _) xp xy yp co eq limit

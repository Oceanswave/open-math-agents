import SmallCheck

namespace PowerfulEuclid

def hasSimple (bad : List ℕ) (z : ℕ) : Bool :=
  bad.any fun p => decide (p∣z ∧ ¬p^2∣z)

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

def maybePowerful (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  let f:=stop H ⟨D^3,t,1,0,1⟩
  let z:=f.a^4+f.u^4
  decide (f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z

def ExcludesDivisor (D : ℕ) : Prop :=
  ∀ b k x y : ℕ, D∣b → 0<x → x<y → y≤1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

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

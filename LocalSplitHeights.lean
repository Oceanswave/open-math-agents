import ArithmeticSplitEscape
import EuclideanBirthStep
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem coordinate_height {s:Box} (det:s.b*s.c=s.a*s.d+1) {p q:ℕ} (h:insideCell s p q):
    let t:=coordinates s p q
    min s.b s.d*(t.1+t.2)≤q ∧ t.1.gcd t.2=p.gcd q:=by
  let t:=coordinates s p q
  obtain ⟨P,Q⟩:=reconstruct det h
  change s.a*t.1+s.c*t.2=p at P
  change s.b*t.1+s.d*t.2=q at Q
  have hu:=Nat.mul_le_mul_right t.1 (min_le_left s.b s.d)
  have hv:=Nat.mul_le_mul_right t.2 (min_le_right s.b s.d)
  refine ⟨?_,Nat.dvd_antisymm ?_ ?_⟩
  · rw [Nat.mul_add]
    exact (Nat.add_le_add hu hv).trans Q.le
  · have A:=Nat.gcd_dvd_left t.1 t.2
    have B:=Nat.gcd_dvd_right t.1 t.2
    apply Nat.dvd_gcd
    · have dP:t.1.gcd t.2 ∣ s.a*t.1+s.c*t.2:=Nat.dvd_add (dvd_mul_of_dvd_right A _) (dvd_mul_of_dvd_right B _)
      rwa [P] at dP
    · have dQ:t.1.gcd t.2 ∣ s.b*t.1+s.d*t.2:=Nat.dvd_add (dvd_mul_of_dvd_right A _) (dvd_mul_of_dvd_right B _)
      rwa [Q] at dQ
  · have A:=Nat.gcd_dvd_left p q
    have B:=Nat.gcd_dvd_right p q
    change p.gcd q ∣ (s.c*q-p*s.d).gcd (s.b*p-s.a*q)
    exact Nat.dvd_gcd (Nat.dvd_sub (dvd_mul_of_dvd_right B _) (dvd_mul_of_dvd_left A _))
      (Nat.dvd_sub (dvd_mul_of_dvd_right A _) (dvd_mul_of_dvd_right B _))

theorem middle_height {n i:ℕ} (fit:i<2^n) (h:insideCell (mesh n i) (2*i+1) (2^(n+1))):
    let s:=mesh n i;let t:=coordinates s (2*i+1) (2^(n+1))
    min s.b s.d*(t.1+t.2)≤2^(n+1) ∧ t.1.Coprime t.2:=by
  obtain ⟨a,b⟩:=coordinate_height (show (mesh n i).b*(mesh n i).c=(mesh n i).a*(mesh n i).d+1 from oriented n i fit) h
  refine ⟨a,?_⟩
  change _ = 1
  rw [b]
  exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : (2*i+1)%2=1))).pow_right _

theorem depth_fits {s:Box} (det:s.b*s.c=s.a*s.d+1) {p q:ℕ} (h:insideCell s p q):
    let t:=coordinates s p q
    min s.b s.d*(Orbit.question t.2 (t.1+t.2)).2≤q:=by
  let t:=coordinates s p q
  have short : (Orbit.question t.2 (t.1+t.2)).2≤t.1+t.2:=by
    have all_ (p q:ℕ):(Orbit.question p q).2≤q:=by
      induction q using Nat.strong_induction_on generalizing p with
      | h q ih=>
        rw [Orbit.question]
        split
        · exact Nat.zero_le _
        · split
          · exact Nat.zero_le _
          · split
            · have h:=ih (q-p) (by omega) p;dsimp only;omega
            · have h:=ih p (by omega) (2*p-q);dsimp only;omega
    exact all_ _ _
  exact (Nat.mul_le_mul_left _ short).trans (coordinate_height det h).1
#print axioms coordinate_height
#print axioms middle_height
#print axioms depth_fits
end MinkowskiSeparation.MixedGrowth.LocalSplit


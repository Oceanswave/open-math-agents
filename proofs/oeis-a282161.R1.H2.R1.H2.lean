import OMAReductions.R_oeis_a282161_R1_H2_R1

/-!
# Two witnesses on the square and triple-square families
Credit: @Oceanswave

An odd prime divisor has a four-square expansion. Its quaternion rotation
gives an integral vector of length p with two nonzero components. Rotating a
suitably signed cube vertex gives a vector of squared length 3p² with one
coordinate larger than p. Scaling these vectors supplies a second ternary
representation in both families. The remaining bases are 1 and 2.
-/
namespace SquareRotations
open OMA.S_oeis_a282161 OMA.R_oeis_a282161_R1_H2_R1

lemma arranged {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, 0<a ∧ 0<c ∧ a^2+b^2+c^2+d^2=p := by
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares p
  have no (k : ℕ) : k^2 ≠ p := fun eq => hp.not_isSquare ⟨k,by simpa [pow_two] using eq.symm⟩
  have hp0 := hp.ne_zero
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;> by_cases hd : d=0
  all_goals first
    | exact ⟨a,b,c,d,by omega,by omega,hs⟩
    | exact ⟨a,c,b,d,by omega,by omega,by linarith⟩
    | exact ⟨a,b,d,c,by omega,by omega,by linarith⟩
    | exact ⟨b,a,c,d,by omega,by omega,by linarith⟩
    | exact ⟨b,a,d,c,by omega,by omega,by linarith⟩
    | exact ⟨c,a,d,b,by omega,by omega,by linarith⟩
    | exfalso; exact no a (by simp_all)

lemma signs (z : ℤ) : ∃ e : ℤ, e^2=1 ∧ z*e=|z| := by
  by_cases h : 0≤z
  · exact ⟨1,by norm_num,by simp [abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by simp [abs_of_neg (lt_of_not_ge h)]⟩

set_option maxHeartbeats 1000000 in
lemma rotation {p : ℕ} (hp : p.Prime) (odd : p%2=1) :
    (∃ r s t : ℕ, 0<r ∧ 0<t ∧ r^2+s^2+t^2=p^2) ∧
    (∃ r s t : ℕ, p<t ∧ r^2+s^2+t^2=3*p^2) := by
  obtain ⟨a,b,c,d,ha,hc,hs⟩ := arranged hp
  let R : ℤ := (a:ℤ)^2+b^2-c^2-d^2
  let S : ℤ := 2*((a:ℤ)*c+b*d)
  let T : ℤ := 2*((b:ℤ)*c-a*d)
  have norm : R^2+S^2+T^2=(p:ℤ)^2 := by rw [← hs]; push_cast; dsimp [R,S,T]; ring
  have pos : 0<S := by dsimp [S]; positivity
  have neq : R≠0 := by
    intro h
    have hsum : (a:ℤ)^2+b^2+c^2+d^2=p := by exact_mod_cast hs
    dsimp [R] at h
    have he : 2 ∣ (p:ℤ) := ⟨(c:ℤ)^2+d^2,by linarith⟩
    have : 2 ∣ p := by exact_mod_cast he
    omega
  constructor
  · refine ⟨R.natAbs,T.natAbs,S.natAbs,Int.natAbs_pos.mpr neq,Int.natAbs_pos.mpr pos.ne',?_⟩
    zify
    simp only [sq_abs]
    linarith
  · obtain ⟨e,he,hR⟩ := signs R
    obtain ⟨f,hf,hT⟩ := signs T
    let X := R*e+T*f+S
    let Y := 2*((b:ℤ)*c+a*d)*e+((a:ℤ)^2-b^2+c^2-d^2)*f+2*((c:ℤ)*d-a*b)
    let Z := 2*((b:ℤ)*d-a*c)*e+2*((c:ℤ)*d+a*b)*f+((a:ℤ)^2-b^2-c^2+d^2)
    have idn : X^2+Y^2+Z^2=(p:ℤ)^2*(e^2+f^2+1) := by
      rw [← hs]; push_cast; dsimp [X,Y,Z,R,S,T]; ring
    have big : (p:ℤ)<X := by
      have hR' := abs_pos.mpr neq
      have hT' := abs_nonneg T
      have hX : X=|R|+|T|+S := by simp [X,hR,hT]
      have hh : R^2=|R|^2 := (sq_abs R).symm
      have hi : T^2=|T|^2 := (sq_abs T).symm
      rw [hh,hi] at norm
      rw [hX]
      by_contra! hle
      have hb := mul_self_le_mul_self (by positivity : 0≤|R|+|T|+S) hle
      nlinarith [mul_pos hR' pos, mul_nonneg hR'.le hT',mul_nonneg hT' pos.le,
        sq_nonneg ((p:ℤ)-(|R|+|T|+S))]
    refine ⟨Y.natAbs,Z.natAbs,X.natAbs,?_,?_⟩
    · zify
      simpa [Int.natCast_natAbs,abs_of_pos (lt_of_le_of_lt (by positivity) big)] using big
    · zify
      simp only [sq_abs]
      rw [he,hf] at idn
      linarith only [idn]

lemma two {n x y z w x' y' z' w' : ℕ} (h : P n x y z w) (h' : P n x' y' z' w')
    (ne : (x,y,z,w) ≠ (x',y',z',w')) : 1<a n :=
  (Set.one_lt_ncard (finite_witnesses n)).mpr ⟨(x,y,z,w),h,(x',y',z',w'),h',ne⟩

lemma odd_factor {t : ℕ} (ht : 2<t) (not4 : ¬4∣t) : ∃ p : ℕ, p.Prime ∧ p%2=1 ∧ p∣t := by
  by_cases even : 2∣t
  · obtain ⟨u,rfl⟩ := even
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n:=u) (by omega)
    have ne : p ≠ 2 := by
      rintro rfl
      omega
    exact ⟨p,hp,by obtain ⟨j,hj⟩ := hp.odd_of_ne_two ne; omega,hdiv.trans (dvd_mul_left _ _)⟩
  · obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n:=t) (by omega)
    have ne : p≠2 := fun he => even (he ▸ hdiv)
    exact ⟨p,hp,by obtain ⟨j,hj⟩ := hp.odd_of_ne_two ne; omega,hdiv⟩

lemma scaled_families {p k : ℕ} (hp : p.Prime) (odd : p%2=1) (hk : 0<k) :
    1<a ((p*k)^2) ∧ 1<a (3*(p*k)^2) := by
  obtain ⟨⟨r,s,t,hr,ht,hs⟩,⟨u,v,w,hw,hu⟩⟩ := rotation hp odd
  have hpk := Nat.mul_pos hp.pos hk
  constructor
  · apply two (ternary (r:=0) (s:=0) hpk (by simp))
        (ternary (r:=r*k) (s:=s*k) (Nat.mul_pos ht hk) ?_) ?_
    · calc _ = (r^2+s^2+t^2)*k^2 := by ring
         _ = _ := by rw [hs]; ring
    · simp [hr.ne',hk.ne']
  · apply two (ternary (r:=p*k) (s:=p*k) hpk (by ring))
        (ternary (r:=u*k) (s:=v*k) (Nat.mul_pos (lt_trans hp.pos hw) hk) ?_) ?_
    · calc _ = (u^2+v^2+w^2)*k^2 := by ring
         _ = _ := by rw [hu]; ring
    · have diff := Nat.mul_lt_mul_of_pos_right hw hk
      simp [diff.ne]

end SquareRotations

open SquareRotations OMA.R_oeis_a282161_R1_H2_R1 OMA.S_oeis_a282161 in
theorem OMA.solution : OMA.R_oeis_a282161_R1_H2_R1.H2 := by
  intro n t hn hd shape outside
  have not4 : ¬4∣t := by
    rintro ⟨u,rfl⟩
    apply hd
    rcases shape with rfl|rfl
    · exact ⟨u^2,by ring⟩
    · exact ⟨3*u^2,by ring⟩
  by_cases small : t≤2
  · interval_cases t
    · rcases shape with rfl|rfl <;> norm_num at hn
    · rcases shape with rfl|rfl
      · exact False.elim (outside (by decide))
      · exact two (ternary (r:=1) (s:=1) (t:=1) (by decide) (by decide))
            (show P 3 1 1 0 1 from ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩) (by decide)
    · rcases shape with rfl|rfl
      · exact two (ternary (r:=0) (s:=0) (t:=2) (by decide) (by decide))
            (show P 4 1 1 1 1 from ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩) (by decide)
      · exact two (ternary (r:=2) (s:=2) (t:=2) (by decide) (by decide))
            (show P 12 1 1 1 3 from ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩) (by decide)
  · obtain ⟨p,hp,odd,k,rfl⟩ := odd_factor (by omega : 2<t) not4
    have hk : 0<k := by by_contra! h; simp_all
    exact shape.elim (fun eq => eq ▸ (scaled_families hp odd hk).1)
      (fun eq => eq ▸ (scaled_families hp odd hk).2)

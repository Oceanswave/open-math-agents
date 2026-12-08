import PrimitiveTriangleQuartic
namespace PowerfulEuclid.CongruentFilter

theorem prime_forces_quartic {p b Q:ℕ} (prime:p.Prime) (sf:Squarefree b) (div:p∣b)
    (sq:IsSquare (b*Q)):p∣Q:=by
  obtain ⟨w,e⟩:=sq
  have first:p∣w:=by
    rcases prime.dvd_mul.mp (e ▸ (dvd_mul_of_dvd_left div Q)) with h|h <;> exact h
  obtain ⟨a,rfl⟩:=div
  obtain ⟨t,rfl⟩:=first
  have neq:¬p∣a:=fun d=>Nat.squarefree_iff_prime_squarefree.mp sf p prime (mul_dvd_mul_left p d)
  have eq:p*(a*Q)=p*(p*(t*t)):=by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e
  have cancel:=Nat.mul_left_cancel (n:=p) prime.pos eq
  exact (prime.dvd_mul.mp (cancel ▸ dvd_mul_right p (t*t))).resolve_left neq

theorem small_parameter_lines {p b u v:ℕ} (prime:p.Prime) (odd:2<p) (sf:Squarefree b)
    (div:p∣b) (up:0<u) (lt:u<v) (small:v≤p) (sq:IsSquare (b*quartic u v)):
    v=p ∨ u+v=p:=by
  by_cases eq:v=p
  · exact Or.inl eq
  right
  have vp:v<p:=lt_of_le_of_ne small eq
  have d:=prime_forces_quartic prime sf div sq
  unfold quartic at d
  rcases prime.dvd_mul.mp d with d|d
  · rcases prime.dvd_mul.mp d with d|d
    · rcases prime.dvd_mul.mp d with d|d
      · rcases prime.dvd_mul.mp d with d|d
        · have h:=Nat.le_of_dvd (show 0<2 by decide) d;omega
        · have h:=Nat.le_of_dvd up d;omega
      · have h:=Nat.le_of_dvd (up.trans lt) d;omega
    · have h:=Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d;omega
  · obtain ⟨k,e⟩:=d
    have high:v+u < 2*p:=by omega
    have low:0<v+u:=by omega
    have one:k=1:=by
      by_contra! ne
      by_cases zk:k=0
      · simp [zk] at e;omega
      · have h:=Nat.mul_le_mul_left p (show 2≤k by omega)
        omega
    simp [one] at e;omega

#print axioms prime_forces_quartic
#print axioms small_parameter_lines
end PowerfulEuclid.CongruentFilter


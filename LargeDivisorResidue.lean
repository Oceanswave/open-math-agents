import CofactorBound15105
namespace PowerfulEuclid
theorem large_divisor_sixteen {b p : ℕ} (pp : p.Prime) (dv : p∣b)
    (allowed : ∀ r∈b.primeFactors,r%8=1) (mod : b%16=1) (size : b<41*p) :
    p%16=1 := by
  obtain ⟨q,eq⟩:=dv
  have pq : 0<b:=by omega
  have qr : q<41:=by
    rw [eq,mul_comm] at size
    exact Nat.lt_of_mul_lt_mul_right size
  have qpos : 0<q:=by
    by_contra! bad
    have z : q=0:=by omega
    simp [z] at eq
    omega
  have qs (r : ℕ) (rprime : r.Prime) (rd : r∣q) : r%8=1:=
    allowed r (Nat.mem_primeFactors.mpr ⟨rprime,rd.trans (eq ▸ dvd_mul_left q p),by omega⟩)
  have options : q=1 ∨ q=17:=by
    have table : ∀ i : Fin 41, 0 < i.val → (∀ r : Fin 41,r.val.Prime → r.val∣i.val → r.val%8=1) → i.val=1 ∨ i.val=17:=by decide +kernel
    exact table ⟨q,qr⟩ qpos (fun r hp hd=>qs _ hp hd)
  rcases options with h|h <;> subst q <;> rw [eq] at mod <;> omega
#print axioms large_divisor_sixteen
end PowerfulEuclid


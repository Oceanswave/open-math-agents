import JumpCertificate
namespace MinkowskiMidpoints.Batch.Compact
def digit (s : ℕ) (v : Residual) := (((-v.d).toNat <<< s)/v.t.toNat)
def decode (a b c : ℕ) : JMat := ⟨a,b,c,((1+b*c)/a : ℕ)⟩
def advance (s : ℕ) (m : JMat) (v : Residual) := m.act s (digit s v) v
abbrev v36 := start
theorem p36 : rowsR 36=[v36] := first
theorem all36 : ∀ q : ℕ,36 ≤ q → q ≤ 36 → (rowsR q).length=1 := by
  intro q lo hi
  obtain rfl := le_antisymm hi lo
  simp [p36]

private theorem mat_eq {x y : JMat} (p : x.a=y.a ∧ x.b=y.b ∧ x.c=y.c ∧ x.d=y.d) : x=y := by
  cases x;cases y;simp_all

theorem next (n s : ℕ) (v : Residual) (m : JMat) (start : rowsR n=[v])
    (valid : safe s (digit s v) v=true)
    (fields : (quick 18 s (digit s v)).a=m.a ∧ (quick 18 s (digit s v)).b=m.b ∧
      (quick 18 s (digit s v)).c=m.c ∧ (quick 18 s (digit s v)).d=m.d) :
    rowsR (n+s)=[advance s m v] := by
  obtain ⟨positive,short,box⟩ := of_decide_eq_true valid
  have h := fast_jump n s (digit s v) v positive short start box
  rw [←quick_eq 18,mat_eq fields] at h
  exact h

theorem extend (n s : ℕ) (v : Residual) (prior : ∀ q,36 ≤ q → q ≤ n → (rowsR q).length=1)
    (one : rowsR n=[v]) (valid : safe s (digit s v) v=true) :
    ∀ q,36 ≤ q → q ≤ n+s → (rowsR q).length=1 := by
  obtain ⟨_,short,box⟩ := of_decide_eq_true valid
  intro q start stop
  by_cases small : q ≤ n
  · exact prior q start small
  · have h := singleton_interval n s (digit s v) v short one box (q-n) (by omega)
    simpa only [Nat.add_sub_of_le (by omega : n ≤ q)] using h
end MinkowskiMidpoints.Batch.Compact


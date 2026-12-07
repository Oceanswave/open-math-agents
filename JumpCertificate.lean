import BalancedJump
namespace MinkowskiMidpoints.Batch

def quick : ℕ → ℕ → ℕ → JMat
  | 0, s, j => (pathOf s j).mat
  | d+1, s, j =>
    if s ≤ 8 then (pathOf s j).mat else
    let t:=s/2
    (quick d (s-t) (j >>> t)).comp (quick d t (j &&& ((1 <<< t)-1)))

theorem quick_eq (d s j : ℕ) : quick d s j=(pathOf s j).mat := by
  induction d generalizing s j with
  | zero => rfl
  | succ d ih =>
    rw [quick]
    split
    next => rfl
    next large =>
      dsimp only
      simp only [ih]
      conv_rhs => rw [pathOf,dif_neg (by omega : ¬s ≤ 1)]
      simp only [JPath.mat,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]

def safe (s j : ℕ) (v : Residual) : Bool :=
  decide (0 < s ∧ j < 2^s ∧ 0<v.t ∧ 0<v.u ∧
    (j:ℤ)*v.t < 2^s*(-v.d) ∧ 2^s*(-v.d) < (j+1:ℤ)*v.t ∧
    (j:ℤ)*v.u < 2^s*(-v.e) ∧ 2^s*(-v.e) < (j+1:ℤ)*v.u)

abbrev Item := ℕ×ℕ
def verify (v : Residual) : List Item → Bool
  | [] => true
  | (s,j)::rest => safe s j v && verify ((quick 18 s j).act s j v) rest

theorem certified {v : Residual} (items : List Item) {n : ℕ} (one : rowsR n=[v]) (pass : verify v items=true) :
    ∀ q : ℕ, n ≤ q → q ≤ n+(items.map Prod.fst).sum → (rowsR q).length=1 := by
  induction items generalizing n v with
  | nil =>
    intro q lo hi
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at hi
    obtain rfl := le_antisymm hi lo
    simp [one]
  | cons e rest ih =>
    obtain ⟨s,j⟩ := e
    change (safe s j v && verify ((quick 18 s j).act s j v) rest)=true at pass
    obtain ⟨good,tail⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨nonempty,short,box⟩ := of_decide_eq_true good
    change inside s j v at box
    intro q lo hi
    by_cases before : q ≤ n+s
    · have a := singleton_interval n s j v short one box (q-n) (by omega)
      simpa only [Nat.add_sub_of_le lo] using a
    · have next := fast_jump n s j v nonempty short one box
      rw [←quick_eq 18] at next
      apply ih next tail q (by omega)
      simp only [List.map_cons,List.sum_cons] at hi
      omega

def start : Residual := ⟨0xd9d3c3,0x112830d,-0x64a7b6,-0x8132ea⟩
theorem first : rowsR 36=[start] := by decide +kernel
end MinkowskiMidpoints.Batch


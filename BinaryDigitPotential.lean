import SignedHeightBound
import Mathlib.Data.Finset.Lattice.Fold
namespace MinkowskiSeparation.DigitBalance
def form (j:ℕ) (b d:ℚ):ℚ:=(7/8:ℚ)^j*((j+1)*b+d)
def potential (b d:ℚ):ℚ:=Finset.univ.sup' Finset.univ_nonempty (fun j:Fin 8=>form j b d)

private theorem form_le (b d:ℚ) (j:Fin 8):form j b d ≤ potential b d:=
  Finset.le_sup' (fun j:Fin 8=>form j b d) (Finset.mem_univ j)

theorem sum_le (b d:ℚ):b+d ≤ potential b d:=by
  simpa [form] using form_le b d (0:Fin 8)

private theorem cost (j:Fin 8): (7/8:ℚ)^(j:ℕ)*((j:ℕ)+2) ≤ 18/5:=by
  fin_cases j <;> decide +kernel

theorem initial : potential 1 1 ≤ 4:=by
  apply Finset.sup'_le
  intro j _
  have h:=cost j
  have eq:form j 1 1=(7/8:ℚ)^(j:ℕ)*((j:ℕ)+2):=by unfold form;push_cast;ring
  rw [eq];linarith

theorem zero_step {b d:ℚ} (bp:0 ≤ b) (dp:0 ≤ d):potential b (b+d) ≤ (8/7:ℚ)*potential b d:=by
  apply Finset.sup'_le
  intro j _
  have eq:form j b (b+d)=(8/7:ℚ)*form ((j:ℕ)+1) b d:=by
    unfold form;push_cast;rw [pow_succ];ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases less:(j:ℕ)+1 < 8
  · exact form_le b d ⟨_,less⟩
  · have eq:(j:ℕ)=7:=by have:=j.isLt;omega
    rw [eq]
    apply le_trans _ (form_le b d (7:Fin 8))
    norm_num [form]
    linarith only [bp,dp]

theorem one_step {b d:ℚ} (bp:0 ≤ b) (dp:0 ≤ d):potential (b+d) d ≤ (18/5:ℚ)*potential b d:=by
  apply Finset.sup'_le
  intro j _
  have factor: ((j:ℕ)+1:ℚ)*(b+d)+d ≤ ((j:ℕ)+2:ℚ)*(b+d):=by linarith only [bp]
  calc
    form j (b+d) d ≤ ((7/8:ℚ)^(j:ℕ)*((j:ℕ)+2))*(b+d):=by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left factor (by positivity)
    _ ≤ (18/5:ℚ)*(b+d):=mul_le_mul_of_nonneg_right (cost j) (add_nonneg bp dp)
    _ ≤ (18/5:ℚ)*potential b d:=mul_le_mul_of_nonneg_left (sum_le b d) (by norm_num)

-- Count a fixed bit among the first n digits of the zero-padded word i.
def countBit (bit:Bool):ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,i=>countBit bit n (i/2)+(if (i%2=1) = (bit=true) then 1 else 0)

theorem count_le (bit:Bool) (n i:ℕ):countBit bit n i ≤ n:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>simp only [countBit];have h:=ih (i/2);split <;> omega

set_option maxHeartbeats 1300000 in
theorem word_growth (bit:Bool) (n i:ℕ) (hi:i < 2^n):
    let b:ℚ:=(mesh n i).b
    let d:ℚ:=(mesh n i).d
    let k:=countBit bit n i
    potential (if bit then b else d) (if bit then d else b) ≤
      4*(8/7:ℚ)^(n-k)*(18/5:ℚ)^k:=by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using hi
    subst i;cases bit <;> simpa [countBit,mesh,MinkowskiLocalSlopes.Mesh.vertex] using initial
  | succ n ih=>
    let j:=i/2
    have jb:j < 2^n:=by dsimp [j];rw [pow_succ] at hi;omega
    let b:ℚ:=(mesh n j).b
    let d:ℚ:=(mesh n j).d
    let k:=countBit bit n j
    have prev:=ih j jb
    have bp:0 ≤ b:=by dsimp [b];positivity
    have dp:0 ≤ d:=by dsimp [d];positivity
    have kb:=count_le bit n j
    have no:n+1-k=(n-k)+1:=by dsimp [k];omega
    have yes:n+1-(k+1)=n-k:=by omega
    have update (a p v:ℚ) (A:0 ≤ a) (H:p ≤ 4*(8/7:ℚ)^(n-k)*(18/5:ℚ)^k) (h:v ≤ a*p):
        v ≤ a*(4*(8/7:ℚ)^(n-k)*(18/5:ℚ)^k):=h.trans (mul_le_mul_of_nonneg_left H A)
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have form:mesh (n+1) i=(mesh n j).left:=by rw [show i=2*j by dsimp [j];omega];exact mesh_left .. 
      cases bit
      · have cnt:countBit false (n+1) i=k+1:=by simp [countBit,even,k,j]
        dsimp only;rw [form,cnt,yes,pow_succ]
        simp only [Box.left,Nat.cast_add]
        change potential (b+d) b ≤ _
        have val:=update (18/5) _ _ (by norm_num) prev (one_step dp bp)
        simpa only [b,d,Bool.false_eq_true, Bool.true_eq, if_false, if_true, add_comm,mul_assoc,mul_comm,mul_left_comm] using val
      · have cnt:countBit true (n+1) i=k:=by simp [countBit,even,k,j]
        dsimp only;rw [form,cnt,no,pow_succ]
        simp only [Box.left,Nat.cast_add]
        change potential b (b+d) ≤ _
        have val:=update (8/7) _ _ (by norm_num) prev (zero_step bp dp)
        simpa only [b,d,Bool.false_eq_true, Bool.true_eq, if_false, if_true, add_comm,mul_assoc,mul_comm,mul_left_comm] using val
    · have form:mesh (n+1) i=(mesh n j).right:=by rw [show i=2*j+1 by dsimp [j];omega];exact mesh_right .. 
      cases bit
      · have cnt:countBit false (n+1) i=k:=by simp [countBit,odd,k,j]
        dsimp only;rw [form,cnt,no,pow_succ]
        simp only [Box.right,Nat.cast_add]
        change potential d (b+d) ≤ _
        have val:=update (8/7) _ _ (by norm_num) prev (zero_step dp bp)
        simpa only [b,d,Bool.false_eq_true, Bool.true_eq, if_false, if_true, add_comm,mul_assoc,mul_comm,mul_left_comm] using val
      · have cnt:countBit true (n+1) i=k+1:=by simp [countBit,odd,k,j]
        dsimp only;rw [form,cnt,yes,pow_succ]
        simp only [Box.right,Nat.cast_add]
        change potential (b+d) d ≤ _
        have val:=update (18/5) _ _ (by norm_num) prev (one_step bp dp)
        simpa only [b,d,Bool.false_eq_true, Bool.true_eq, if_false, if_true, add_comm,mul_assoc,mul_comm,mul_left_comm] using val
#print axioms word_growth
end MinkowskiSeparation.DigitBalance


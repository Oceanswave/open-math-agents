import RationalLogarithmicGap
import FibonacciNumeratorBudget
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

private theorem exists_fib_depth (q:ℕ):∃d:ℕ,q≤Nat.fib (d+2):=
  ⟨q+5,(show q≤q+5+2 by omega).trans (Nat.le_fib_self (by omega))⟩

def firstFibDepth (q:ℕ):ℕ:=Nat.find (exists_fib_depth q)
def massBits (q:ℕ):ℕ:=2*(Nat.log 2 q+1)-firstFibDepth q
def ageFromBits (L:ℕ):ℕ:=L+2*(Nat.log 2 (L+4)+1)+4
def fibonacciAge (q:ℕ):ℕ:=ageFromBits (massBits q)

theorem first_depth_le (n i:ℕ):firstFibDepth (den n i)≤n:=
  Nat.find_min' (exists_fib_depth _) (Orbit.fib_mesh n i).1

theorem logarithmic_mass_bound {q:ℕ} (big:6≤Nat.log 2 q):
    5*massBits q ≤ 3*(Nat.log 2 q)+9:=by
  let l:=Nat.log 2 q
  have qp:q≠0:=by rintro rfl;norm_num at big
  have low:2^l≤q:=Nat.pow_log_le_self 2 qp
  have need:l+2*l/5<firstFibDepth q:=by
    by_contra! early
    have f:=Nat.fib_mono (Nat.add_le_add_right early 2)
    have hit:q≤Nat.fib (firstFibDepth q+2):=Nat.find_spec (exists_fib_depth q)
    exact (not_lt_of_ge low) (hit.trans_lt (f.trans_lt (MinkowskiSeparation.Stern.two_fifths_grid l big)))
  change 5*(2*(l+1)-firstFibDepth q)≤3*l+9
  omega

theorem age_allowance (L:ℕ):2^L*(ageFromBits L+1)*(ageFromBits L+2) ≤ 2^ageFromBits L:=by
  let H:=Nat.log 2 (L+4)+1
  have D:L+4<2^H:=Nat.lt_pow_succ_log_self (by decide : 1<2) (L+4)
  have h:H≤L+5:=Nat.succ_le_succ (Nat.log_le_self 2 (L+4))
  have t:ageFromBits L+2≤4*2^H:=by change L+2*H+4+2≤_;omega
  have u:ageFromBits L+1≤4*2^H:=by omega
  calc
    _ ≤ 2^L*(4*2^H)*(4*2^H):=Nat.mul_le_mul (Nat.mul_le_mul_left _ u) t
    _ = 2^ageFromBits L:=by change _=2^(L+2*H+4);rw [two_mul H,pow_add,pow_add,pow_add];ring

theorem fibonacci_allowance {q n:ℕ} (bound:firstFibDepth q≤n):
    q^2*(fibonacciAge q+1)*(fibonacciAge q+2)≤2^(n+fibonacciAge q):=by
  let L:=Nat.log 2 q+1
  let e:=massBits q
  let t:=fibonacciAge q
  have Q:q≤2^L:=(Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
  have E:2*L≤n+e:=by dsimp[L,e,massBits];omega
  have size:q^2≤2^(n+e):=calc
    _ ≤ (2^L)^2:=Nat.pow_le_pow_left Q _
    _ = 2^(2*L):=by rw [←pow_mul,Nat.mul_comm L]
    _ ≤ _:=Nat.pow_le_pow_right (by decide) E
  have allow:2^e*(t+1)*(t+2)≤2^t:=age_allowance _
  rw [pow_add]
  calc
    _ ≤ 2^(n+e)*(t+1)*(t+2):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)
    _ = 2^n*(2^e*(t+1)*(t+2)):=by rw [pow_add];ring
    _ ≤ _:=Nat.mul_le_mul_left _ allow

theorem fibonacci_rational_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (pos:0<p) (proper:p<q) (cop:p.Coprime q) (win:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (close:((fibonacciAge q:ℝ)+2)*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<1):hasNine f:=by
  obtain ⟨n,j,fit,birth,denom⟩:=reduced_birth pos proper cop
  obtain ⟨b,rfl,inside⟩:=inner_of_point fit (birth ▸ win)
  have limit:anchor j<2^level b:=inner_fit inside
  have image: f (point (level b) (anchor j))=((anchor j:ℕ):ℝ)/2^level b:=(mesh_value hf limit.le).2
  have D:qden b j=q:=denom
  have loc:point (level b) (anchor j)=(p:ℝ)/q:=birth
  let t:=fibonacciAge q
  have depth:firstFibDepth q≤level b:=D ▸ first_depth_le _ _
  have allow:(q:ℝ)^2*((t:ℝ)+1)*(t+2)≤2^level b*2^t:=by
    have h:=fibonacci_allowance depth
    rw [pow_add] at h
    exact_mod_cast h
  have slack:mass b j*((t:ℝ)+1)*(t+2)≤2^t:=by
    unfold mass;rw [D]
    rw [show (q:ℝ)^2/2^level b*(t+1)*(t+2)=q^2*(t+1)*(t+2)/2^level b by ring]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [allow])
  have small:((t:ℝ)+2)*(qden b j:ℝ)^2*|disp (level b) (anchor j)|<1:=by
    rwa [disp,D,←image,loc]
  obtain ⟨s,hit⟩:=reversal_at_age inside slack small
  exact nine_of_reversed_row hf (integer_row_adjacent.mpr ⟨_,_,hit⟩)

#print axioms logarithmic_mass_bound
#print axioms fibonacci_allowance
#print axioms fibonacci_rational_witness
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

